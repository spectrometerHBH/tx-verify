-- SPDX-License-Identifier: Apache-2.0
module

import Mathlib.Tactic.IntervalCases
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceScanEpi
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceLoader
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceSoftScan
import Kernels.TmlFa4Fwd.Proof.Ref.LoaderV5
import Kernels.TmlFa4Fwd.Proof.Ref.LocalWords
import Kernels.TmlFa4Fwd.Proof.Math.Mask
import Lemmas.V5.Domain.LocalMem

public section

/-! # The loader warps' collective schedule (`Ref/FactsRows.lean`)

The closed-form collective schedule of the loader warps (14 and 15) for `Ref/TraceSched.lean`:
the startup's three shuffles, the scheduler's first pass (`passColl … false`), and, if the first
pass picks a tile (`picks`), the K/V packets' page-row shuffles (`Loader.Site.xl`/`xh`: 32 per
packet, `ldPk` packets) and the second pass (`passColl … true`).

* `ldB p L g`: the tile's K/V blocks as the loader computes them (`Loader.setup`'s `r28`) at the
  first pass's reference choice of the lane's CTA (`vRef`); `ldPk`: the packets (two per block,
  one block when `ldB < 2`);
* `xlOp X g n`: the operand of the lane's collective of ordinal `n` (the page-row shuffles pass a
  lane's page-row address, a data word; the schedule records the operand the lane made, by
  choice, so `RoleLedger.shfl`'s operand clause holds by definition for them);
* `ldColl` / `ldTotal`, `ldColl_warp`, `ldColl_start`, `three_le_ldTotal` (for
  `TraceScan.schedOf`), and `barRow` (the loaders make no CTA-barrier event after the startup). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceScanLd
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.TraceScan PTX.Kernels.TmlFa4Fwd.Proof.TraceSched

noncomputable section

/-! ## The closed forms -/

section Defs
variable (p : Params) (L : Launch)

/-- The first pass's reference choice of CTA `c`: its round, ballot and chosen request. -/
abbrev endR1 (c : Nat) : Nat := endR p c false
abbrev bal1 (c : Nat) : BitVec 64 := balv p c false (endR1 p c)
abbrev chosen1 (c : Nat) : BitVec 64 := chosenV p c false (endR1 p c) (bal1 p c)

/-- The loader's scheduler words at the chosen request (the fields its tile setup reads). -/
@[expose] def schedRef (c : Nat) : Loader.SchedD :=
  { tot := T p false (endR1 p c), gx := gxv p c false (endR1 p c),
    cur := curv p c false (endR1 p c), bal := bal1 p c, pv := pvv p false (endR1 p c) (bal1 p c),
    nt := ntv p false (endR1 p c) (bal1 p c), c0 := qv p (chosen1 p c),
    c1 := qv p (addi (chosen1 p c) 1) }

/-- The loader's words at the chosen tile: the scheduler words, the used-K length and the
tile's coordinates. -/
@[expose] def vRef (g : Nat) : Loader.V :=
  { sc := schedRef p (g / L.block), ukw := Mma.ukv p (chosen1 p (g / L.block)),
    co := Loader.coords p L g (schedRef p (g / L.block)) }

/-- The tile's K/V blocks as the loader computes them (a signed 32-bit word). -/
@[expose] def ldB (g : Nat) : BitVec 64 := (Loader.setup p L g (vRef p L g)).r28

/-- The tile's K/V packets: two per block, one block when the loader's count is below two. -/
@[expose] def ldPk (g : Nat) : Nat :=
  if toSigned 32 (ldB p L g) < 2 then 2 else 2 * (toSigned 32 (ldB p L g)).toNat

end Defs

open Classical in
/-- The operand of thread `g`'s collective of ordinal `n`, if it is a shuffle (`0` otherwise). -/
@[expose] def xlOp (X : Execution) (g n : Nat) : Value :=
  if h : ∃ i pc md a b c r o, X.get (g, i) = some ⟨pc, .shfl md a b c r o⟩ ∧ colls X g i = n
  then (match X.get (g, h.choose) with
    | some ⟨_, .shfl _ a _ _ _ _⟩ => a
    | _ => .bits 32 0)
  else .bits 32 0

section Defs
variable (p : Params) (L : Launch)

/-- **The loader warps' collective schedule.** -/
@[expose] def ldColl (X : Execution) (g n : Nat) : Coll :=
  let c := g / L.block
  let n1 := 3 + passLen p c false
  if n < 3 then .shfl (Thread.vOf L g n)
  else if n < n1 then passColl p c false (laneOf L g) (n - 3)
  else if n - n1 < 32 * ldPk p L g then .shfl (xlOp X g n)
  else passColl p c true (laneOf L g) (n - n1 - 32 * ldPk p L g)

/-- The loader warps' collectives before they exit. -/
@[expose] def ldTotal (g : Nat) : Nat :=
  3 + passLen p (g / L.block) false +
    if picks p (g / L.block) then 32 * ldPk p L g + passLen p (g / L.block) true else 0

end Defs

variable {p : Params} {L : Launch} {g : Nat}

theorem ldB_cta {g h : Nat} (hc : g / L.block = h / L.block) : ldB p L g = ldB p L h := by
  unfold ldB vRef Loader.setup Loader.coords Loader.ctaW
  simp only [hc]

theorem ldPk_cta {g h : Nat} (hc : g / L.block = h / L.block) : ldPk p L g = ldPk p L h := by
  unfold ldPk; rw [ldB_cta hc]

/-- **The loader schedule is uniform on a warp.** -/
theorem ldColl_warp {X : Execution} {g h : Nat} (hw : SameWarp L g h) :
    ldTotal p L g = ldTotal p L h ∧
      ∀ n, (ldColl p L X g n).isShfl = (ldColl p L X h n).isShfl := by
  have hc : g / L.block = h / L.block := hw.1.2.2
  have hk := ldPk_cta (p := p) hc
  refine ⟨by simp only [ldTotal, hc, hk], fun n => ?_⟩
  unfold ldColl
  simp only [hc, hk]
  split_ifs
  all_goals first
    | simp only [Coll.isShfl]; done
    | exact passColl_isShfl _ _ _ _

/-- The loader warps' first three collectives are the startup's shuffles. -/
theorem ldColl_start {X : Execution} {j : Nat} (hj : j < 3) :
    ldColl p L X g j = .shfl (Thread.vOf L g j) := by
  simp [ldColl, hj]

theorem three_le_ldTotal : 3 ≤ ldTotal p L g := by unfold ldTotal; omega

/-! ## Barriers -/

/-- **The loader warps make no CTA-barrier event at their role's states.** -/
theorem barRow {m : Mem0} {X : Execution} {S : CollSched L} (hp : Pre p L m)
    (hX : Consistent L kernel Assumptions.all m X) (B : Nat → Nat → Nat → Kind) (b : Bool) :
    Facts.BarRow p L X S B (.loader b) := by
  intro g k e hg hq _ he hb
  exfalso
  obtain ⟨pc, kd⟩ := e
  cases kd <;> simp [Iface.isBarEv] at hb
  exact TraceLoader.not_kind hp hX hq he rfl (by simp [TraceLoader.QuietK]) (by intros; simp)
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)


/-! ## Body facts (interface between the loader's ledger and its polls) -/

/-- The period of a K/V-loop site of the loader. -/
@[expose] def perOf : Loader.Site → Option Loader.Per
  | .pgLd per _ | .pgSt per _ | .rwSt per _ | .slot per _ | .ptP per _ _ | .ptR per _ _
  | .ptS per _ _ | .lw per _ _ | .xl per _ _ | .xh per _ _ | .cp per _ _ _ | .commit per _
  | .arrive per _ => some per
  | _ => none

/-- The K/V packets made before half `v` of round `rnd` of period `per`. -/
@[expose] def donePk (per : Loader.Per) (v : Bool) (rnd : Nat) : Nat :=
  (if per = .prime then 0 else 2 + 2 * rnd) + if v then 1 else 0

/-- The round counter's range in each period: zero in the prime block, below the warm-round
count in the warm rounds, from it to the last round in the steady rounds. -/
@[expose] def RndOk (d : Loader.D) : Prop :=
  match perOf d.site with
  | some .prime => (r32 d.v.rnd).toNat = 0
  | some .warm => (r32 d.v.rnd).toNat < (r32 (Loader.warmRounds d.v)).toNat
  | some .steady => (r32 (Loader.warmRounds d.v)).toNat ≤ (r32 d.v.rnd).toNat ∧
      (r32 d.v.rnd).toNat < (r32 d.v.su.r31).toNat
  | none => True


/-- **The loader's body facts** at its K/V-loop states (given the scheduled collective values):
the tile setup and chosen request are the reference ones, the round counter is in range, and at
a slot wait the lane has made the startup's and the first pass's collectives and 32 page-row
shuffles per earlier packet. -/
@[expose] def BodyAt (p : Params) (L : Launch) (X : Execution) (S : CollSched L) (g : Nat)
    (b : Bool) : Prop :=
  ∀ k (d : Loader.D), k < (X.tr g).length →
    Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.loader b, d⟩)) →
    RecvBefore L X S g k → perOf d.site ≠ none →
    d.v.su = Loader.setup p L g (vRef p L g) ∧ Loader.chosen d.v.sc = chosen1 p (g / L.block) ∧
      RndOk d ∧ ∀ per v, d.site = .slot per v →
        colls X g k = 3 + passLen p (g / L.block) false + 32 * donePk per v (r32 d.v.rnd).toNat

end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceScanLd

/-! # The loader warps' reads return 32-bit words

The loader's give-up obligations at its reads (`TraceSched.KeepsAtR`): a read of the lane's
`.local` stack (`ptP`, `ptR`, `lw`) returns a 32-bit word, since every byte it reads was stored
earlier by the lane (the page-table loop's stores `pgSt`/`rwSt`, the packet's address stores
`ptS`), and every store of a loader lane stores a 32- or 64-bit word. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceScanLd.Rd
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.Arith32

noncomputable section

/-! ## Rebuilding bytes of words -/

/-- A byte of a stored 32- or 64-bit word. -/
@[expose] def WordByte (y : Byte) : Prop := ∃ w x i, (w = 32 ∨ w = 64) ∧ y = (.bits w x, i)

theorem intByte_of {b : Option Byte} (h : ∀ y, b = some y → WordByte y) (hn : b ≠ none) :
    intByte b = true := by
  rcases b with _ | y
  · exact absurd rfl hn
  · obtain ⟨w, x, i, -, rfl⟩ := h y rfl
    rfl

/-- **Four bytes of stored words rebuild to a 32-bit word** (or fail). -/
theorem rebuild4_word {bs : List (Option Byte)} (hl : bs.length = 4)
    (hb : ∀ b ∈ bs, ∀ y, b = some y → WordByte y) {v : Value} (h : rebuild 3 bs = .ok v) :
    ∃ x, v = .bits 32 x := by
  have hhalves : rebuild.halves 2 bs = .ok v → ∃ x, v = .bits 32 x := by
    intro hh
    unfold rebuild.halves at hh
    by_cases hn : none ∈ bs
    · simp [hn] at hh
    · have hall : bs.all intByte = true := by
        rw [List.all_eq_true]
        intro b hbm
        exact intByte_of (hb b hbm) (fun h0 => hn (h0 ▸ hbm))
      simp only [hn, ↓reduceIte, hall, true_or] at hh
      unfold rebuildBits at hh
      split at hh
      · rename_i r hr
        simp only [hl] at hr
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
        obtain ⟨x, -, hr⟩ := hr
        simp at hr
        simp only [pure, Except.pure, Except.ok.injEq] at hh
        subst hh
        rw [← hr]
        exact ⟨_, rfl⟩
      · cases hh
  unfold rebuild at h
  split at h
  · rename_i v0 rest
    split at h
    · rename_i hc
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      obtain ⟨w, x, i, hw, hy⟩ := hb _ (by simp) (v0, 0) rfl
      simp only [Prod.mk.injEq] at hy
      obtain ⟨rfl, -⟩ := hy
      rw [hl] at hc
      rcases hw with rfl | rfl
      · exact ⟨x, rfl⟩
      · simp [Value.bytes] at hc
    · exact hhalves h
  · exact hhalves h

/-! ## The loader's stores store words -/

theorem toBytes_word {w : Nat} {x : BitVec 64} (hw : w = 32 ∨ w = 64) :
    ∀ y ∈ (Value.bits w x).toBytes, WordByte y := by
  intro y hy
  simp only [Value.toBytes, List.mem_map, List.mem_range] at hy
  obtain ⟨i, -, rfl⟩ := hy
  exact ⟨w, x, i, hw, rfl⟩

theorem storeValue_word {w : Nat} {x : BitVec 64} {v : Value} (hw : w = 32 ∨ w = 64)
    (h : storeValue w (.bits w x) = .ok v) : ∀ y ∈ v.toBytes, WordByte y := by
  rw [storeValue_of_bytes (by simp [Value.bytes])] at h
  cases h
  exact toBytes_word hw

variable {p : Params} {L : Launch} {g w : Nat}

/-- **A loader event that writes stores a word.** -/
theorem ev_wr_word {d : Loader.D} {e : Event} (hE : Loader.Ev p L g w d e) {a : Acc}
    {bs : List Byte} (hk : e.kind = .wr a bs) : ∀ y ∈ bs, WordByte y := by
  rcases d with ⟨s, v, kk⟩
  cases s
  case pgSt per it =>
    simp only [Loader.Ev] at hE
    rcases hE with ⟨v', hv, he⟩ | ⟨f, he⟩ <;> rw [hk] at he <;> cases he
    exact storeValue_word (.inl rfl) hv
  case rwSt per it =>
    simp only [Loader.Ev] at hE
    rcases hE with ⟨v', hv, he⟩ | ⟨f, he⟩ <;> rw [hk] at he <;> cases he
    exact storeValue_word (.inl rfl) hv
  case ptS per half it =>
    simp only [Loader.Ev] at hE
    rcases hE with ⟨v', hv, he⟩ | ⟨f, he⟩ <;> rw [hk] at he <;> cases he
    exact storeValue_word (.inr rfl) hv
  case word sk => cases sk <;> simp [Loader.Ev, hk] at hE
  all_goals simp [Loader.Ev, hk] at hE

/-- A loader event is no read-modify-write. -/
theorem ev_no_rmw {d : Loader.D} {e : Event} (hE : Loader.Ev p L g w d e) {a : Acc}
    {o : List (Option Byte)} {n : Option (List Byte)} : e.kind ≠ .rmw a o n := by
  intro hk
  rcases d with ⟨s, v, kk⟩
  cases s
  case word sk => cases sk <;> simp [Loader.Ev, hk] at hE
  all_goals simp [Loader.Ev, hk] at hE

variable {m : Mem0} {X : Execution}

/-- **Every write of a loader lane before an event stores words**: its startup writes nothing,
its loader states store 32- or 64-bit words. -/
theorem prior_word (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {k : Nat}
    {b : Bool} {d : Loader.D}
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.loader b, d⟩)))
    (hk : k < (X.tr g).length) {j : Nat} (hj : j < k) {dst : Acc} {bytes : List Byte}
    (hw : X.MemWrites (.thread (g, j)) dst bytes) : ∀ y ∈ bytes, WordByte y := by
  obtain ⟨k0, -, s, e0, h1, -, -, h4⟩ := Thread.inr_entry (R := Thread.roleCtl p L) hσ
  have hcase : ∀ {ev : Event}, X.get (g, j) = some ev →
      (∀ a bs, ev.kind = .wr a bs → ∀ y ∈ bs, WordByte y) ∧
        ∀ a o n, ev.kind ≠ .rmw a o n := by
    intro ev hev
    have hub := Thread.not_last hX hev (by omega)
    have hg := Frame.lt_of_get hX hev
    by_cases hjk : j ≤ k0
    · obtain ⟨s', hs'⟩ := Thread.inl_le h1 hjk
      have hK := TraceStart.start_kind hp hX hg hev hub ⟨s', hs'⟩
      refine ⟨fun a bs hk' => ?_, fun a o n hk' => ?_⟩ <;>
        rcases hK with ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;>
        rw [hk'] at h <;> cases h
    · obtain ⟨d', hd'⟩ := h4 j (by omega) (by omega)
      obtain ⟨t, ins, o', hat, hinv, hc, hf⟩ := Thread.fires hp hX hev hub hd'
      have hE := Loader.shape hp hinv hat hc hf
      exact ⟨fun a bs hk' => ev_wr_word hE hk', fun a o n => ev_no_rmw hE⟩
  rcases hw with ⟨pc, hwe⟩ | ⟨old, pc, hwe⟩
  · exact (hcase hwe).1 _ _ rfl
  · exact absurd rfl ((hcase hwe).2 _ _ _)

/-- Thread `g` stored to byte `l` before its event `k`. -/
@[expose] def Wrote (X : Execution) (g k : Nat) (l : Loc) : Prop :=
  ∃ j < k, ∃ dst written, X.Writes (g, j) dst written ∧ dst.Covers l

theorem Wrote.mono {g k k' : Nat} {l : Loc} (h : Wrote X g k l) (hk : k ≤ k') :
    Wrote X g k' l := by
  obtain ⟨j, hj, h⟩ := h
  exact ⟨j, by omega, h⟩

/-- **A loader lane's 4-byte `.local` read of bytes it stored rebuilds to a 32-bit word.** -/
theorem local_word (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {k : Nat}
    {b : Bool} {d : Loader.D}
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.loader b, d⟩)))
    (hk : k < (X.tr g).length) {pc : Nat} {a : Acc} {bs : List (Option Byte)}
    (he : X.get (g, k) = some ⟨pc, .rd a bs⟩) (hl : a.loc.space = .local) (hc : a.loc.cta = g)
    (hs : a.size = 4) (hcov : ∀ i < 4, Wrote X g k (a.loc.at i)) {v : Value}
    (hv : rebuild 3 bs = .ok v) : ∃ x, v = .bits 32 x := by
  have hr : X.Reads (g, k) a bs := ⟨pc, he⟩
  have hlen := (hX.rf (.thread (g, k)) a bs (Or.inl hr)).1
  refine rebuild4_word (by rw [hlen, hs]) (fun ob hob y hy => ?_) hv
  obtain ⟨i, hi, hbi⟩ := List.getElem_of_mem hob
  have hi4 : i < 4 := by omega
  obtain ⟨j, hj, dst, written, hw, hcv⟩ := hcov i hi4
  obtain ⟨j', dst', bytes, hj', hmw, -, hval⟩ :=
    Domain.local_read_src hX hr hl hc (by omega) hw hj hcv
  rw [List.getElem?_eq_getElem hi, hbi, hy, Option.some.injEq] at hval
  unfold wbyte at hval
  exact prior_word hp hX hσ hk hj' hmw y (List.mem_of_getElem? hval.symm)

/-! ## The stack bytes a loader state has stored -/

/-- The page-table loop's stack words: the page indices (offsets 96..103) and the rows
(64..71). -/
abbrev RR (o : Nat) : Prop := (96 ≤ o ∧ o < 104) ∨ (64 ≤ o ∧ o < 72)

/-- The stack offset of a packet's row addresses (`ptS`'s and `lw`'s `lb 32` or `lb 0`). -/
@[expose] def pkB (per : Loader.Per) (v : Bool) : Nat :=
  if Loader.pk per v = 2 ∨ Loader.pk per v = 4 then 32 else 0

/-- **The stack offsets a loader state has stored to.** -/
@[expose] def Need : Loader.Site → Nat → Prop
  | .pgLd .prime it, o | .pgSt .prime it, o =>
    it.val = 1 ∧ ((96 ≤ o ∧ o < 100) ∨ (64 ≤ o ∧ o < 68))
  | .rwSt .prime it, o =>
    (96 ≤ o ∧ o < 100 + 4 * it.val) ∨ (it.val = 1 ∧ 64 ≤ o ∧ o < 68)
  | .pgLd _ _, o | .pgSt _ _, o | .rwSt _ _, o | .slot _ _, o | .tw _, o | .te _ _, o
  | .ta _, o | .tc _ _, o => RR o
  | .ptP per v it, o | .ptR per v it, o | .ptS per v it, o =>
    RR o ∨ (it.val = 1 ∧ pkB per v ≤ o ∧ o < pkB per v + 8)
  | .lw per v _, o | .xl per v _, o | .xh per v _, o | .cp per v _ _, o | .commit per v, o
  | .arrive per v, o => RR o ∨ (pkB per v ≤ o ∧ o < pkB per v + 16)
  | _, _ => False

/-- The sites inside a packet's address loads (whose stored bytes include the packet's). -/
@[expose] def inPk : Loader.Site → Bool
  | .ptP _ _ it | .ptR _ _ it | .ptS _ _ it => it.val = 1
  | .lw .. | .xl .. | .xh .. | .cp .. | .commit .. | .arrive .. => true
  | _ => false

theorem need_RR {s : Loader.Site} (hs : inPk s = false) {o : Nat} (h : Need s o) : RR o := by
  cases s
  case pgLd per it | pgSt per it | rwSt per it => cases per <;> simp [Need] at h <;> omega
  all_goals simp [Need, inPk] at h hs ⊢
  all_goals omega

/-- The sites before the tile's loads and after them: they have stored nothing the reads
need. -/
@[expose] def early : Loader.Site → Bool
  | .setmax | .word _ | .down _ | .up _ _ | .total _ | .vote _ | .pre _ | .tiles _ | .q0 | .q1
  | .uk | .dw _ | .dq | .de | .da | .exit => true
  | _ => false

theorem need_early {s : Loader.Site} (hs : early s = true) {o : Nat} : ¬ Need s o := by
  cases s <;> simp [early, Need] at hs ⊢

section Targets
open Loader

theorem early_passStart (l : Bool) (d : D) : early (passStart p L g l d).site = true := by
  unfold passStart; cases l <;> simp only [D.ite] <;> split_ifs <;> rfl

theorem early_scanExit (l : Bool) (d : D) (gx cur : BitVec 64) :
    early (scanExit p l d gx cur).site = true := by
  unfold scanExit; simp only [D.ite]; split_ifs <;> rfl

theorem early_loopHead (l : Bool) (d : D) (grp acc : BitVec 64) :
    early (loopHead p L g l d grp acc).site = true := by
  unfold loopHead; simp only [D.ite]
  split
  · exact early_scanExit ..
  · split_ifs <;> rfl

theorem early_afterTotal (k : Epilogue.Scan) (d : D) (x : BitVec 64) :
    early (afterTotal p L g k d x).site = true := by
  unfold afterTotal
  cases k <;> simp only [D.ite] <;> split <;>
    first | exact early_scanExit .. | exact early_loopHead ..

theorem early_afterTiles {d d' : D} {x : BitVec 64} (h : afterTiles p L g d x = some d') :
    early d'.site = true := by
  unfold afterTiles at h
  dsimp only at h
  split at h
  · split at h
    · simp only [Option.some.injEq, D.ite] at h
      subst h
      split_ifs <;> rfl
    · cases h
  · cases h

theorem inPk_pgEnter (d : D) (per : Per) (it : Fin 2) :
    inPk (pgEnter p L g d per it).site = false := by
  unfold pgEnter D.iteS; split_ifs <;> rfl

theorem inPk_afterTail (d : D) : inPk (afterTail p L g d).site = false := by
  unfold afterTail D.iteS
  split
  · unfold passStart; simp only [D.ite]; split_ifs <;> rfl
  · exact inPk_pgEnter ..

theorem inPk_afterWarm (d : D) : inPk (afterWarm p L g w d).site = false := by
  unfold afterWarm D.iteS; dsimp only; split
  · exact inPk_afterTail ..
  · rfl

theorem inPk_afterPrime (d : D) : inPk (afterPrime p L g w d).site = false := by
  unfold afterPrime D.iteS; split
  · exact inPk_afterWarm ..
  · exact inPk_pgEnter ..

theorem inPk_warmEnd (d : D) : inPk (warmEnd p L g w d).site = false := by
  unfold warmEnd D.iteS; split
  · exact inPk_pgEnter ..
  · exact inPk_afterWarm ..

theorem inPk_steadyEnd (d : D) : inPk (steadyEnd p L g d).site = false := by
  unfold steadyEnd D.iteS; split
  · exact inPk_pgEnter ..
  · unfold passStart; simp only [D.ite]; split_ifs <;> rfl

theorem inPk_afterArrive (d : D) (per : Per) (v : Bool) :
    inPk (afterArrive p L g w d per v).site = false := by
  cases per <;> cases v
  · simp only [afterArrive, D.ite]; split_ifs <;> rfl
  · exact inPk_afterPrime ..
  · simp only [afterArrive, D.ite]; split_ifs <;> rfl
  · exact inPk_warmEnd ..
  · rfl
  · exact inPk_steadyEnd ..

theorem inPk_groupEnd (d : D) (t : Fin 7) : inPk (groupEnd p L g d t).site = false := by
  fin_cases t
  all_goals first | exact inPk_afterTail .. | rfl

theorem inPk_teNext (d : D) (t : Fin 7) (i : Fin 3) : inPk (teNext p L g d t i).site = false := by
  fin_cases i
  all_goals first | exact inPk_groupEnd .. | rfl

theorem inPk_teElected (d : D) (t : Fin 7) (i : Fin 3) : inPk (teElected d t i).site = false := by
  fin_cases i <;> rfl

end Targets

/-! ## The stored bytes along a step -/

section Step
open Loader

/-- The stack byte at offset `o` of lane `g`. -/
abbrev lb8 (L : Launch) (g o : Nat) : Loc := ⟨.local, g, L.localBase + o⟩

theorem addr_lb {c : Nat} {S : BitVec 64} (hlb : L.localBase + 128 ≤ 2 ^ 32)
    (hc : c + S.toNat ≤ 128) :
    wrapAddr 64 (add64 (Loader.lb L c) S) 0 = L.localBase + c + S.toNat := by
  simp only [wrapAddr, truncBits, add64, r64, Loader.lb, BitVec.toNat_add, BitVec.toNat_ofNat,
    BitVec.toNat_ofInt]
  omega

theorem lacc_covers {c n o : Nat} {S : BitVec 64} (hlb : L.localBase + 128 ≤ 2 ^ 32)
    (hc : c + S.toNat + n ≤ 128) (h1 : c + S.toNat ≤ o) (h2 : o < c + S.toNat + n) :
    (lacc g (add64 (Loader.lb L c) S) 0 n 0).Covers (lb8 L g o) := by
  simp only [Acc.Covers, Loc.InRange, lacc, Loc.at, addr_lb hlb (by omega : c + S.toNat ≤ 128)]
  exact ⟨trivial, trivial, by omega, by omega⟩

theorem shl2 (it : Fin 2) : (shl64 (m64 ((it.val : Nat) : Int)) 2).toNat = 4 * it.val := by
  fin_cases it <;> rfl

theorem shl3 (it : Fin 2) : (shl64 (m64 ((it.val : Nat) : Int)) 3).toNat = 8 * it.val := by
  fin_cases it <;> rfl

theorem wu4 (it : Fin 2) : (wideU4 (i32 ((it.val : Nat) : Int))).toNat = 4 * it.val := by
  fin_cases it <;> rfl

/-- The step obligation at site `s`: a successor's stored bytes were stored before, or by the
step's event. -/
@[expose] def StepN (p : Params) (L : Launch) (g w : Nat) (s : Site) : Prop :=
  ∀ (v : V) (kk : Fin 2) (e : Event) (d' : D), Ev p L g w ⟨s, v, kk⟩ e →
    (∀ f, e.kind ≠ .ub f) → succ p L g w ⟨s, v, kk⟩ e = some (some d') →
    ∀ o, Need d'.site o → Need s o ∨ ∃ a bs, e.kind = .wr a bs ∧ a.Covers (lb8 L g o)

set_option hygiene false in
/-- Reduce a step to its successor state. -/
macro "rd_tgt" : tactic => `(tactic| (
  obtain ⟨pc, kd⟩ := e
  cases kd <;> (try simp only [succ, word32, toExit, reduceCtorEq] at hn) <;>
    (repeat' split at hn) <;> (try simp only [Option.some.injEq, reduceCtorEq] at hn) <;>
    (try subst hn)))

set_option hygiene false in
/-- A step to an early site (nothing stored is needed). -/
macro "rd_early_step" : tactic => `(tactic| (
  intro v kk e d' hE hub hn o h
  exfalso
  refine need_early ?_ h
  rd_tgt
  all_goals first
    | rfl
    | exact early_passStart ..
    | exact early_afterTotal ..
    | (simp only [Option.map_eq_some_iff, Option.some.injEq] at hn
       obtain ⟨a, ha, rfl⟩ := hn
       exact early_afterTiles ha)
    | (simp only [D.ite]; split_ifs <;> rfl)
    | (fin_cases i <;> (try simp only [dwNext, D.ite]) <;> (try split_ifs) <;> rfl)
    | skip))

theorem stepN_setmax : StepN p L g w .setmax := by rd_early_step
theorem stepN_word {k : Epilogue.Scan} : StepN p L g w (.word k) := by rd_early_step
theorem stepN_down {k : Epilogue.Scan} : StepN p L g w (.down k) := by rd_early_step
theorem stepN_up {k : Epilogue.Scan} {j : Fin 5} : StepN p L g w (.up k j) := by rd_early_step
theorem stepN_total {k : Epilogue.Scan} : StepN p L g w (.total k) := by rd_early_step
theorem stepN_vote {l : Bool} : StepN p L g w (.vote l) := by rd_early_step
theorem stepN_pre {l : Bool} : StepN p L g w (.pre l) := by rd_early_step
theorem stepN_tiles {l : Bool} : StepN p L g w (.tiles l) := by rd_early_step
theorem stepN_q0 : StepN p L g w .q0 := by rd_early_step
theorem stepN_q1 : StepN p L g w .q1 := by rd_early_step

theorem stepN_dw {i : Fin 3} : StepN p L g w (.dw i) := by rd_early_step
theorem stepN_dq : StepN p L g w .dq := by rd_early_step
theorem stepN_de : StepN p L g w .de := by rd_early_step
theorem stepN_da : StepN p L g w .da := by rd_early_step
theorem stepN_exit : StepN p L g w .exit := by rd_early_step

theorem stepN_uk : StepN p L g w .uk := by
  intro v kk e d' hE hub hn o h
  exfalso
  rd_tgt
  unfold pgEnter D.iteS at h
  split_ifs at h <;> simp [Need] at h

set_option hygiene false in
/-- A step to a site that needs at most what the site has stored. -/
macro "rd_same_step" : tactic => `(tactic| (
  intro v kk e d' hE hub hn o h
  left
  rd_tgt
  all_goals first
    | exact h
    | (cases per <;> exact h)
    | (simp only [Need, D.mk'] at h ⊢; omega)
    | (simp only [D.ite] at h; split_ifs at h <;> exact h)))

theorem stepN_pgLd {per : Per} {it : Fin 2} : StepN p L g w (.pgLd per it) := by rd_same_step
theorem stepN_slot {per : Per} {hv : Bool} : StepN p L g w (.slot per hv) := by rd_same_step
theorem stepN_ptP {per : Per} {hv : Bool} {it : Fin 2} : StepN p L g w (.ptP per hv it) := by
  rd_same_step
theorem stepN_ptR {per : Per} {hv : Bool} {it : Fin 2} : StepN p L g w (.ptR per hv it) := by
  rd_same_step
theorem stepN_lw {per : Per} {hv : Bool} {h : Fin 2} : StepN p L g w (.lw per hv h) := by
  rd_same_step
theorem stepN_xl {per : Per} {hv : Bool} {i : Fin 16} : StepN p L g w (.xl per hv i) := by
  rd_same_step
theorem stepN_xh {per : Per} {hv : Bool} {i : Fin 16} : StepN p L g w (.xh per hv i) := by
  rd_same_step
theorem stepN_cp {per : Per} {hv : Bool} {i : Fin 16} {c : Fin 2} :
    StepN p L g w (.cp per hv i c) := by rd_same_step
theorem stepN_commit {per : Per} {hv : Bool} : StepN p L g w (.commit per hv) := by rd_same_step
theorem stepN_tw {t : Fin 7} : StepN p L g w (.tw t) := by rd_same_step
theorem stepN_ta {t : Fin 7} : StepN p L g w (.ta t) := by rd_same_step

set_option hygiene false in
/-- A step to a site that needs at most the page-table words. -/
macro "rd_rr_step" : tactic => `(tactic| (
  intro v kk e d' hE hub hn o h
  left
  rd_tgt
  all_goals first
    | exact .inl (need_RR (inPk_afterArrive ..) h)
    | exact need_RR (inPk_teElected ..) h
    | exact need_RR (inPk_teNext ..) h
    | exact need_RR (inPk_groupEnd ..) h
    | exact need_RR rfl h))

theorem stepN_arrive {per : Per} {hv : Bool} : StepN p L g w (.arrive per hv) := by rd_rr_step
theorem stepN_te {t : Fin 7} {i : Fin 3} : StepN p L g w (.te t i) := by rd_rr_step
theorem stepN_tc {t : Fin 7} {c : Fin 2} : StepN p L g w (.tc t c) := by rd_rr_step

theorem stepN_pgSt {m : Mem0} (hp : Pre p L m) {per : Per} {it : Fin 2} :
    StepN p L g w (.pgSt per it) := by
  intro v kk e d' hE hub hn o h
  have hlb := hp.localMemory.2.1
  simp only [Ev] at hE
  rcases hE with ⟨v', -, hk⟩ | ⟨f, hk⟩
  swap; · exact absurd hk (hub f)
  simp only [succ, D.mk', Option.some.injEq] at hn
  subst hn
  have h4 := wu4 it
  have hit := it.isLt
  by_cases hw : 96 + 4 * it.val ≤ o ∧ o < 100 + 4 * it.val
  · exact .inr ⟨_, _, hk, lacc_covers hlb (by omega) (by omega) (by omega)⟩
  · left
    cases per <;> simp only [Need] at h ⊢
    all_goals first | exact h | omega

theorem stepN_rwSt {m : Mem0} (hp : Pre p L m) {per : Per} {it : Fin 2} :
    StepN p L g w (.rwSt per it) := by
  intro v kk e d' hE hub hn o h
  have hlb := hp.localMemory.2.1
  simp only [Ev] at hE
  rcases hE with ⟨v', -, hk⟩ | ⟨f, hk⟩
  swap; · exact absurd hk (hub f)
  have h4 := wu4 it
  have hit := it.isLt
  by_cases hw : 64 + 4 * it.val ≤ o ∧ o < 68 + 4 * it.val
  · exact .inr ⟨_, _, hk, lacc_covers hlb (by omega) (by omega) (by omega)⟩
  left
  simp only [succ] at hn
  split at hn
  · simp only [Option.some.injEq] at hn
    subst hn
    have hpg : Need (pgEnter p L g ⟨.rwSt per it, v, kk⟩ per 1).site o →
        Need (.pgSt per 1) o := by
      unfold pgEnter D.iteS; split_ifs <;> (intro h; cases per <;> exact h)
    have := hpg h
    cases per <;> simp only [Need] at this ⊢ <;> first | exact this | omega
  · simp only [D.mk', Option.some.injEq] at hn
    subst hn
    cases per <;> simp only [Need] at h ⊢ <;> first | exact h | omega

theorem stepN_ptS {m : Mem0} (hp : Pre p L m) {per : Per} {hv : Bool} {it : Fin 2} :
    StepN p L g w (.ptS per hv it) := by
  intro v kk e d' hE hub hn o h
  have hlb := hp.localMemory.2.1
  simp only [Ev] at hE
  rcases hE with ⟨v', -, hk⟩ | ⟨f, hk⟩
  swap; · exact absurd hk (hub f)
  have hdst :
      (if pk per hv = 2 ∨ pk per hv = 4 then lb L 32 else lb L 0) = lb L (pkB per hv) := by
    unfold pkB; split_ifs <;> rfl
  rw [hdst] at hk
  have h8 := shl3 it
  have hit := it.isLt
  have hB : pkB per hv ≤ 32 := by unfold pkB; split_ifs <;> omega
  by_cases hw : pkB per hv + 8 * it.val ≤ o ∧ o < pkB per hv + 8 + 8 * it.val
  · exact .inr ⟨_, _, hk, lacc_covers hlb (by omega) (by omega) (by omega)⟩
  left
  simp only [succ] at hn
  split at hn
  · simp only [D.mk', Option.some.injEq] at hn
    subst hn
    simp only [Need] at h ⊢
    omega
  · simp only [pkStart, Option.some.injEq] at hn
    subst hn
    have hlw : Need (Site.lw per hv 0) o := by
      split_ifs at h <;> exact h
    simp only [Need] at hlw ⊢
    omega

/-- **The step obligation holds at every site.** -/
theorem stepN {m : Mem0} (hp : Pre p L m) (s : Site) : StepN p L g w s := by
  cases s with
  | setmax => exact stepN_setmax
  | word => exact stepN_word
  | down => exact stepN_down
  | up => exact stepN_up
  | total => exact stepN_total
  | vote => exact stepN_vote
  | pre => exact stepN_pre
  | tiles => exact stepN_tiles
  | q0 => exact stepN_q0
  | q1 => exact stepN_q1
  | uk => exact stepN_uk
  | pgLd => exact stepN_pgLd
  | pgSt => exact stepN_pgSt hp
  | rwSt => exact stepN_rwSt hp
  | slot => exact stepN_slot
  | ptP => exact stepN_ptP
  | ptR => exact stepN_ptR
  | ptS => exact stepN_ptS hp
  | lw => exact stepN_lw
  | xl => exact stepN_xl
  | xh => exact stepN_xh
  | cp => exact stepN_cp
  | commit => exact stepN_commit
  | arrive => exact stepN_arrive
  | tw => exact stepN_tw
  | te => exact stepN_te
  | ta => exact stepN_ta
  | tc => exact stepN_tc
  | dw => exact stepN_dw
  | dq => exact stepN_dq
  | de => exact stepN_de
  | da => exact stepN_da
  | exit => exact stepN_exit

end Step

section Inv
open Loader
variable {m : Mem0} {X : Execution}

/-- **A loader state has stored the stack bytes it needs** (before an event of the trace). -/
theorem need_inv (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {b : Bool} :
    ∀ k (d : Loader.D), k ≤ (X.tr g).length →
      Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.loader b, d⟩)) →
      k < (X.tr g).length → ∀ o, Need d.site o → Wrote X g k (lb8 L g o) := by
  refine Thread.lift (R := Thread.roleCtl p L) (i := .loader b)
    (fun d k => k < (X.tr g).length → ∀ o, Need d.site o → Wrote X g k (lb8 L g o)) ?_ ?_
  · intro k s e _ _ _ _ o h
    exact absurd h (need_early rfl)
  · intro k d e d' hσ hP he hn hlt o h
    have hub := Thread.not_last hX he hlt
    obtain ⟨t, ins, o', hat, hinv, hc, hf⟩ := Thread.fires hp hX he hub hσ
    have hE := Loader.shape hp hinv hat hc hf
    rcases stepN hp d.site d.v d.k e d' hE hub hn o h with h' | ⟨a, bs, hk, hcv⟩
    · exact (hP (by omega) o h').mono (by omega)
    · refine ⟨k, by omega, a, bs, ⟨e.pc, ?_⟩, hcv⟩
      rw [he, ← hk]

theorem addr_off {c : Nat} {off : Int} (hlb : L.localBase + 128 ≤ 2 ^ 32)
    (ho : off = 0 ∨ off = 8) (hc : c ≤ 32) :
    wrapAddr 64 (Loader.lb L c) off = L.localBase + c + off.toNat := by
  rcases ho with rfl | rfl <;>
    simp only [wrapAddr, truncBits, Loader.lb, BitVec.toNat_add, BitVec.toNat_ofNat,
      BitVec.toNat_ofInt] <;> omega

/-- **The loader's stack reads return 32-bit words**: a read at a page-table pointer site
(`ptP`, `ptR`) or a row-address site (`lw`) of a followed loader state rebuilds, if at all, to a
32-bit word. -/
theorem stack_read_word (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {k : Nat} {b : Bool} {d : Loader.D}
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.loader b, d⟩)))
    {e : Event} (he : X.get (g, k) = some e)
    (hs : ∃ per v it, d.site = .ptP per v it ∨ d.site = .ptR per v it ∨ d.site = .lw per v it)
    {a : Acc} {bs : List (Option Byte)} (hk : e.kind = .rd a bs) {v : Value}
    (hv : rebuild 3 bs = .ok v) : ∃ x, v = .bits 32 x := by
  have hlen := (List.getElem?_eq_some_iff.mp he).1
  have hlb := hp.localMemory.2.1
  have hub : ∀ f, e.kind ≠ .ub f := by rw [hk]; intro f h; cases h
  obtain ⟨t, ins, o', hat, hinv, hc, hf⟩ := Thread.fires hp hX he hub hσ
  have hE := Loader.shape hp hinv hat hc hf
  have hN := need_inv hp hX k d hlen.le hσ hlen
  have he' : X.get (g, k) = some ⟨e.pc, .rd a bs⟩ := by rw [he, ← hk]
  refine local_word hp hX hσ hlen he' ?_ ?_ ?_ ?_ hv
  all_goals obtain ⟨per, hv', it, hs | hs | hs⟩ := hs
  all_goals rcases d with ⟨s, dv, kk⟩
  all_goals simp only at hs
  all_goals subst hs
  all_goals simp only [Ev, hk, Kind.rd.injEq] at hE
  all_goals obtain ⟨_, rfl, -⟩ := hE
  all_goals try (simp [lacc, Loc.at]; done)
  all_goals intro i hi
  all_goals have := it.isLt
  · have h2 := shl2 it
    have := hN (96 + 4 * it.val + i) (by simp only [Need]; omega)
    have ha := addr_lb (L := L) (c := 96) (S := shl64 (m64 ((it.val : Nat) : Int)) 2) hlb
      (by rw [h2]; omega)
    simp only [lacc, Loc.at, ha, h2]
    simpa [lb8, Nat.add_assoc] using this
  · have h2 := shl2 it
    have := hN (64 + 4 * it.val + i) (by simp only [Need]; omega)
    have ha := addr_lb (L := L) (c := 64) (S := shl64 (m64 ((it.val : Nat) : Int)) 2) hlb
      (by rw [h2]; omega)
    simp only [lacc, Loc.at, ha, h2]
    simpa [lb8, Nat.add_assoc] using this
  · have hk2 := kk.isLt
    have hB : pkB per hv' ≤ 32 := by unfold pkB; split_ifs <;> omega
    have hoff : (if it.val = 0 then (0 : Int) else 8) = 0 ∨
        (if it.val = 0 then (0 : Int) else 8) = 8 := by split_ifs <;> simp
    have hdst : (if pk per hv' = 2 ∨ pk per hv' = 4 then lb L 32 else lb L 0) =
        lb L (pkB per hv') := by unfold pkB; split_ifs <;> rfl
    have hO : (if it.val = 0 then (0 : Int) else 8).toNat = 8 * it.val := by
      split_ifs with h0 <;> simp <;> omega
    have := hN (pkB per hv' + 8 * it.val + 4 * kk.val + i) (by simp only [Need]; omega)
    simp only [lacc, Loc.at, hdst, addr_off hlb hoff hB, hO]
    simpa [lb8, Nat.add_assoc] using this

end Inv

/-! ## The page-table loads' row condition -/

section PgOk
open Loader

/-- At a page-table load the row is below the used length (`rowCond` failed). -/
@[expose] def PgOk (p : Params) (L : Launch) (g : Nat) (d : D) : Prop :=
  ∀ per it, d.site = .pgLd per it → rowCond p L g d.v per it = false

theorem pgOk_pgEnter (d : D) (per : Per) (it : Fin 2) : PgOk p L g (pgEnter p L g d per it) := by
  intro per' it' hs
  unfold pgEnter D.iteS at hs ⊢
  cases hc : rowCond p L g d.v per it
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, Site.pgLd.injEq] at hs ⊢
    obtain ⟨rfl, rfl⟩ := hs
    exact hc
  · simp only [hc, ↓reduceIte] at hs
    cases hs

theorem pgOk_site {d : D} (h : ∀ per it, d.site ≠ .pgLd per it) : PgOk p L g d :=
  fun per it hs => absurd hs (h per it)

theorem pgOk_passStart (l : Bool) (d : D) : PgOk p L g (passStart p L g l d) :=
  pgOk_site fun per it h => by
    have := early_passStart (p := p) (L := L) (g := g) l d
    simp_all [early]

theorem pgOk_afterTail (d : D) : PgOk p L g (afterTail p L g d) := by
  unfold afterTail D.iteS
  split
  · exact pgOk_site fun per it h => by
      have := pgOk_passStart (p := p) (L := L) (g := g) true
        (D.mk' d.site { d.v with rnd := warmRounds d.v })
      have h2 := early_passStart (p := p) (L := L) (g := g) true
        (D.mk' d.site { d.v with rnd := warmRounds d.v })
      simp only at h; rw [h] at h2; simp [early] at h2
  · intro per it h; exact pgOk_pgEnter _ _ _ per it h

theorem pgOk_afterWarm (d : D) : PgOk p L g (afterWarm p L g w d) := by
  unfold afterWarm D.iteS; dsimp only; split
  · intro per it h; exact pgOk_afterTail d per it h
  · exact pgOk_site fun per it h => by simp at h

theorem pgOk_afterPrime (d : D) : PgOk p L g (afterPrime p L g w d) := by
  unfold afterPrime D.iteS; split
  · intro per it h; exact pgOk_afterWarm (w := w) _ per it h
  · intro per it h; exact pgOk_pgEnter _ _ _ per it h

theorem pgOk_warmEnd (d : D) : PgOk p L g (warmEnd p L g w d) := by
  unfold warmEnd D.iteS; split
  · intro per it h; exact pgOk_pgEnter _ _ _ per it h
  · intro per it h; exact pgOk_afterWarm (w := w) _ per it h

theorem pgOk_steadyEnd (d : D) : PgOk p L g (steadyEnd p L g d) := by
  unfold steadyEnd D.iteS; split
  · intro per it h; exact pgOk_pgEnter _ _ _ per it h
  · intro per it h
    have h2 := early_passStart (p := p) (L := L) (g := g) true (D.mk' d.site (roundV d.v))
    simp only at h; rw [h] at h2; simp [early] at h2

theorem pgOk_early {d : D} (h : early d.site = true) : PgOk p L g d :=
  pgOk_site fun per it hs => by rw [hs] at h; simp [early] at h

theorem pgOk_afterArrive (d : D) (per : Per) (v : Bool) :
    PgOk p L g (afterArrive p L g w d per v) := by
  cases per <;> cases v
  · simp only [afterArrive, D.ite]; split_ifs <;> (refine pgOk_site ?_; simp)
  · exact pgOk_afterPrime _
  · simp only [afterArrive, D.ite]; split_ifs <;> (refine pgOk_site ?_; simp)
  · exact pgOk_warmEnd _
  · (refine pgOk_site ?_; simp [afterArrive])
  · exact pgOk_steadyEnd _

theorem pgOk_groupEnd (d : D) (t : Fin 7) : PgOk p L g (groupEnd p L g d t) := by
  fin_cases t
  all_goals first | exact pgOk_afterTail _ | (refine pgOk_site ?_; simp [groupEnd])

theorem pgOk_teNext (d : D) (t : Fin 7) (i : Fin 3) : PgOk p L g (teNext p L g d t i) := by
  fin_cases i
  all_goals first | exact pgOk_groupEnd _ _ | (refine pgOk_site ?_; simp [teNext])

theorem pgOk_teElected (d : D) (t : Fin 7) (i : Fin 3) : PgOk p L g (teElected d t i) := by
  fin_cases i <;> (refine pgOk_site ?_; simp [teElected])

/-- The step obligation of `PgOk` at a site. -/
@[expose] def PgStep (p : Params) (L : Launch) (g w : Nat) (s : Site) : Prop :=
  ∀ (v : V) (kk : Fin 2) (e : Event) (d' : D), succ p L g w ⟨s, v, kk⟩ e = some (some d') →
    PgOk p L g d'

set_option hygiene false in
/-- A step's successor holds `PgOk`. -/
macro "rd_pg_step" : tactic => `(tactic| (
  intro v kk e d' hn
  rd_tgt
  all_goals first
    | (refine pgOk_site ?_; simp; done)
    | exact pgOk_passStart _ _
    | exact pgOk_early (early_afterTotal _ _ _)
    | exact pgOk_pgEnter _ _ _
    | exact pgOk_afterArrive _ _ _
    | exact pgOk_groupEnd _ _
    | exact pgOk_teNext _ _ _
    | exact pgOk_teElected _ _ _
    | (simp only [Option.map_eq_some_iff, Option.some.injEq] at hn
       obtain ⟨a, ha, rfl⟩ := hn
       exact pgOk_early (early_afterTiles ha))
    | (simp only [D.ite]; split_ifs <;> (refine pgOk_site ?_; simp; done))
    | (fin_cases i <;> (try simp only [dwNext, D.ite]) <;> (try split_ifs) <;>
        (refine pgOk_site ?_; simp; done))
    | (simp only [pkStart]; split_ifs <;> (refine pgOk_site ?_; simp; done))))

theorem pgStep_setmax : PgStep p L g w .setmax := by rd_pg_step
theorem pgStep_word {k : Epilogue.Scan} : PgStep p L g w (.word k) := by rd_pg_step
theorem pgStep_down {k : Epilogue.Scan} : PgStep p L g w (.down k) := by rd_pg_step
theorem pgStep_up {k : Epilogue.Scan} {j : Fin 5} : PgStep p L g w (.up k j) := by rd_pg_step
theorem pgStep_total {k : Epilogue.Scan} : PgStep p L g w (.total k) := by rd_pg_step
theorem pgStep_vote {l : Bool} : PgStep p L g w (.vote l) := by rd_pg_step
theorem pgStep_pre {l : Bool} : PgStep p L g w (.pre l) := by rd_pg_step
theorem pgStep_tiles {l : Bool} : PgStep p L g w (.tiles l) := by rd_pg_step
theorem pgStep_q0 : PgStep p L g w .q0 := by rd_pg_step
theorem pgStep_q1 : PgStep p L g w .q1 := by rd_pg_step
theorem pgStep_uk : PgStep p L g w .uk := by rd_pg_step
theorem pgStep_pgLd {per : Per} {it : Fin 2} : PgStep p L g w (.pgLd per it) := by rd_pg_step
theorem pgStep_pgSt {per : Per} {it : Fin 2} : PgStep p L g w (.pgSt per it) := by rd_pg_step
theorem pgStep_rwSt {per : Per} {it : Fin 2} : PgStep p L g w (.rwSt per it) := by rd_pg_step
theorem pgStep_slot {per : Per} {hv : Bool} : PgStep p L g w (.slot per hv) := by rd_pg_step
theorem pgStep_ptP {per : Per} {hv : Bool} {it : Fin 2} : PgStep p L g w (.ptP per hv it) := by
  rd_pg_step
theorem pgStep_ptR {per : Per} {hv : Bool} {it : Fin 2} : PgStep p L g w (.ptR per hv it) := by
  rd_pg_step
theorem pgStep_ptS {per : Per} {hv : Bool} {it : Fin 2} : PgStep p L g w (.ptS per hv it) := by
  rd_pg_step
theorem pgStep_lw {per : Per} {hv : Bool} {h : Fin 2} : PgStep p L g w (.lw per hv h) := by
  rd_pg_step
theorem pgStep_xl {per : Per} {hv : Bool} {i : Fin 16} : PgStep p L g w (.xl per hv i) := by
  rd_pg_step
theorem pgStep_xh {per : Per} {hv : Bool} {i : Fin 16} : PgStep p L g w (.xh per hv i) := by
  rd_pg_step
theorem pgStep_cp {per : Per} {hv : Bool} {i : Fin 16} {c : Fin 2} :
    PgStep p L g w (.cp per hv i c) := by rd_pg_step
theorem pgStep_commit {per : Per} {hv : Bool} : PgStep p L g w (.commit per hv) := by rd_pg_step
theorem pgStep_arrive {per : Per} {hv : Bool} : PgStep p L g w (.arrive per hv) := by rd_pg_step
theorem pgStep_tw {t : Fin 7} : PgStep p L g w (.tw t) := by rd_pg_step
theorem pgStep_te {t : Fin 7} {i : Fin 3} : PgStep p L g w (.te t i) := by rd_pg_step
theorem pgStep_ta {t : Fin 7} : PgStep p L g w (.ta t) := by rd_pg_step
theorem pgStep_tc {t : Fin 7} {c : Fin 2} : PgStep p L g w (.tc t c) := by rd_pg_step
theorem pgStep_dw {i : Fin 3} : PgStep p L g w (.dw i) := by rd_pg_step
theorem pgStep_dq : PgStep p L g w .dq := by rd_pg_step
theorem pgStep_de : PgStep p L g w .de := by rd_pg_step
theorem pgStep_da : PgStep p L g w .da := by rd_pg_step
theorem pgStep_exit : PgStep p L g w .exit := by rd_pg_step

theorem pgStep {s : Site} : PgStep p L g w s := by
  cases s with
  | setmax => exact pgStep_setmax
  | word => exact pgStep_word
  | down => exact pgStep_down
  | up => exact pgStep_up
  | total => exact pgStep_total
  | vote => exact pgStep_vote
  | pre => exact pgStep_pre
  | tiles => exact pgStep_tiles
  | q0 => exact pgStep_q0
  | q1 => exact pgStep_q1
  | uk => exact pgStep_uk
  | pgLd => exact pgStep_pgLd
  | pgSt => exact pgStep_pgSt
  | rwSt => exact pgStep_rwSt
  | slot => exact pgStep_slot
  | ptP => exact pgStep_ptP
  | ptR => exact pgStep_ptR
  | ptS => exact pgStep_ptS
  | lw => exact pgStep_lw
  | xl => exact pgStep_xl
  | xh => exact pgStep_xh
  | cp => exact pgStep_cp
  | commit => exact pgStep_commit
  | arrive => exact pgStep_arrive
  | tw => exact pgStep_tw
  | te => exact pgStep_te
  | ta => exact pgStep_ta
  | tc => exact pgStep_tc
  | dw => exact pgStep_dw
  | dq => exact pgStep_dq
  | de => exact pgStep_de
  | da => exact pgStep_da
  | exit => exact pgStep_exit

variable {m : Mem0} {X : Execution}

/-- **At a page-table load of a followed loader state the row is below the used length**
(`rowCond` failed: the page loop enters its load only then, `pgEnter`). -/
theorem pg_rowCond {b : Bool} :
    ∀ k (d : D), k ≤ (X.tr g).length →
      Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.loader b, d⟩)) →
      PgOk p L g d := by
  refine Thread.lift (R := Thread.roleCtl p L) (i := .loader b)
    (fun d _ => PgOk p L g d) ?_ ?_
  · intro k s e _ _ _
    exact pgOk_site (by simp)
  · intro k d e d' _ _ _ hn
    exact pgStep d.v d.k e d' hn

end PgOk

/-! ## The page-table loads read the launch's page words -/

section Page
open Loader
variable {m : Mem0} {X : Execution}

theorem shrur_W {a n : Nat} (ha : a < 2 ^ 32) (hn : n < 32) :
    shrur (W a) (i32 (n : Int)) = W (a / 2 ^ n) := by
  have h1 : (r32 (i32 (n : Int))).toNat = n := by
    simp only [r32, i32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_ofInt]; omega
  simp only [shrur, h1, show ¬ n ≥ 32 by omega, ↓reduceIte, r32_W ha]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, W, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by have := Nat.div_le_self a (2 ^ n); omega)]

theorem pgIdx_W {a : Nat} (ha : a < 2 ^ 31) : pgIdx (W a) = W (a / 16) := by
  have hm : mul64 (BitVec.ofNat 64 1) (zext (W a)) = W a := by
    apply BitVec.eq_of_toNat_eq
    simp only [mul64, r64, zext, r32, truncBits, W, BitVec.toNat_ofNat, BitVec.toNat_mul]
    simp
    omega
  have hh : hiWord (W a) = W 0 := by
    apply BitVec.eq_of_toNat_eq
    simp only [hiWord, truncBits, W, BitVec.toNat_ofNat]
    rw [Nat.div_eq_of_lt (by omega)]
    simp
  have hs : sub32 (W a) (W 0) = W a := by rw [sub32_W (by omega) (by omega)]; rfl
  have h1 := shrur_W (a := a) (n := 1) (by omega) (by omega)
  have h3 := shrur_W (a := a / 2) (n := 3) (by omega) (by omega)
  have ha2 : add32 (W (a / 2 ^ 1)) (W 0) = W (a / 2) := by rw [add32_W (by omega)]; rfl
  simp only [pgIdx, hm, hh, hs]
  rw [show (1 : Int) = ((1 : Nat) : Int) from rfl, h1, ha2,
    show (3 : Int) = ((3 : Nat) : Int) from rfl, h3]
  congr 1
  omega

theorem wide4_W {a : Nat} (ha : a < 2 ^ 29) : wide4 (W a) = W (4 * a) := by
  have h1 : toSigned 32 (r32 (W a)) = a := by rw [r32_W (by omega)]; exact toSigned_W (by omega)
  have h4 : toSigned 32 (i32 4) = 4 := by decide
  unfold wide4 mulWide
  rw [h1, h4]
  apply BitVec.eq_of_toNat_eq
  simp only [beq_self_eq_true, ↓reduceIte, truncBits, W, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  push_cast
  omega

theorem ptRow_toNat (hp : Pre p L m) {v : V} {b q : Nat} (hb : b < p.batch)
    (hch : chosen v.sc = W b) (hq : q < p.pageTableStride) :
    (add64 (ptRow p v) (W (4 * q))).toNat =
      p.pageTableBase + 4 * (b * p.pageTableStride + q) := by
  have hr := hp.ranges ⟨p.pageTableBase, 4 * p.batch * p.pageTableStride⟩
    (by simp [Params.inputRegions])
  simp only at hr
  have hbt := hp.shape.2.1
  have h4 : 4 * p.batch * p.pageTableStride = 4 * (p.batch * p.pageTableStride) := by ring
  have hsb : b * p.pageTableStride + q < p.batch * p.pageTableStride := by
    have : (b + 1) * p.pageTableStride ≤ p.batch * p.pageTableStride :=
      Nat.mul_le_mul_right _ hb
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have hm : mul64 (BitVec.ofNat 64 p.pageTableStride) (sext (chosen v.sc)) =
      W (p.pageTableStride * b) := by
    rw [hch, sext_W (by omega)]
    apply BitVec.eq_of_toNat_eq
    simp only [mul64, r64, truncBits, W, BitVec.toNat_ofNat, BitVec.toNat_mul]
    have : p.pageTableStride * b < 2 ^ 62 := by rw [Nat.mul_comm]; omega
    have hs : p.pageTableStride < 2 ^ 64 := by
      have := Nat.le_mul_of_pos_left p.pageTableStride (show 0 < p.batch by omega)
      omega
    simp only [Nat.mod_mod, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega)]
  simp only [ptRow, hm, shl64_2_W, add64_W, toNat_W (show p.pageTableBase +
    4 * (p.pageTableStride * b) + 4 * q < 2 ^ 64 by
      have : p.pageTableStride * b = b * p.pageTableStride := Nat.mul_comm _ _
      omega)]
  rw [Nat.mul_comm p.pageTableStride b]
  omega

/-- **The page-table words read are the launch's** (`Local.pageWords hp hX`). -/
@[expose] def PageWords (p : Params) (X : Execution) : Prop :=
  ∀ g k pc b i bs, b < p.batch → i < (p.kLength b + 15) / 16 →
    X.get (g, k) = some ⟨pc, .rd { loc := globalLoc (p.pageTableBase +
      4 * (b * p.pageTableStride + i)), size := 4 } bs⟩ →
    rebuild 3 bs = .ok (.bits 32 (BitVec.ofNat 64 (p.page b i)))

/-- **A page-table load of a loader lane returns the launch's page word** of the chosen request
`b` at the row's page, given the scan's choice (`hch`), the tile's page-table row (`hrd`, the
setup's at the first block), the used-K word (`hu`) and a nonnegative row (`hr0`); the row is
below the used length since the page loop loads only then (`pg_rowCond`). -/
theorem page_read (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hP : PageWords p X) {k : Nat}
    {b0 : Bool} {d : D}
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.loader b0, d⟩)))
    {e : Event} (he : X.get (g, k) = some e) {per : Per} {it : Fin 2}
    (hs : d.site = .pgLd per it) {b : Nat} (hb : b < p.batch) (hch : chosen d.v.sc = W b)
    (hrd : per = .prime → d.v.su.rd11 = ptRow p d.v) (hu : d.v.ukw = W (p.kLength b))
    (hr0 : (row0 p L g d.v per it).toNat < 2 ^ 31) {a : Acc} {bs : List (Option Byte)}
    (hk : e.kind = .rd a bs) :
    rebuild 3 bs = .ok (.bits 32 (BitVec.ofNat 64
      (p.page b ((row0 p L g d.v per it).toNat / 16)))) := by
  have hlen := (List.getElem?_eq_some_iff.mp he).1
  have hrow := pg_rowCond k d hlen.le hσ per it hs
  have hkl := (hp.lengths b hb).2.2
  have hst := (hp.pageTable b hb).1
  generalize hr : (row0 p L g d.v per it).toNat = r at hr0
  have hrW : row0 p L g d.v per it = W r := by rw [← hr]; exact eq_W _
  have hlt : r < p.kLength b := by
    unfold rowCond at hrow
    split_ifs at hrow
    · rw [hrW, hu, scmp_ge_W hr0 (by omega)] at hrow; simpa using hrow
    · rw [geW_eq, hrW, hu, scmp_ge_W hr0 (by omega)] at hrow; simpa using hrow
  have hq : r / 16 < (p.kLength b + 15) / 16 := by omega
  have hub : ∀ f, e.kind ≠ .ub f := by rw [hk]; intro f h; cases h
  obtain ⟨t, ins, o', hat, hinv, hc, hf⟩ := Thread.fires hp hX he hub hσ
  have hE := Loader.shape hp hinv hat hc hf
  rcases d with ⟨s, dv, kk⟩
  simp only at hs
  subst hs
  simp only [Ev, hk] at hE
  rcases hE with ⟨bs', hE⟩ | ⟨f, hE⟩
  swap; · cases hE
  simp only [Kind.rd.injEq] at hE
  obtain ⟨rfl, rfl⟩ := hE
  have hbase : (if per = .prime then dv.su.rd11 else ptRow p dv) = ptRow p dv := by
    split_ifs with hp'
    · exact hrd hp'
    · rfl
  simp only at hrW hch hu
  rw [hbase, hrW, pgIdx_W hr0, wide4_W (by omega),
    ptRow_toNat hp hb hch (by omega)] at hk
  refine hP g k e.pc b (r / 16) bs hb hq ?_
  rw [he]
  obtain ⟨pc, kd⟩ := e
  simp only at hk
  subst hk
  rfl

end Page

/-! ## The rows of the page loop are nonnegative words -/

section Rows
open Loader

theorem cdivS_W {k : Nat} (hk : k < 2 ^ 31) : cdivS (W k) = W (k / 128) := by
  have h1 : shrs (W k) 31 = W 0 := by
    have := toNat_shrs_W hk (k := 31) (by decide)
    rw [show k / 2 ^ 31 = 0 by omega] at this
    exact this
  have h2 : shru (W 0) 25 = W 0 := by decide
  have h3 : add32 (W k) (W 0) = W k := by rw [add32_W (by omega)]; rfl
  have h4 := toNat_shrs_W hk (k := 7) (by decide)
  simp only [cdivS, h1, h2, h3]
  exact h4

theorem toSigned_lt {y : BitVec 64} (hy : y.toNat < 2 ^ 32) (h : 0 < toSigned 32 y) :
    y.toNat < 2 ^ 31 ∧ toSigned 32 y = y.toNat := by
  unfold toSigned at h ⊢
  simp only at h ⊢
  rw [Nat.mod_eq_of_lt hy] at h ⊢
  split_ifs at h ⊢ with h1
  · exact ⟨by omega, rfl⟩
  · omega

/-- **A positive block count is at most the used length's blocks plus one.** -/
theorem r28_pos (v0 : V) {k : Nat} (hu : v0.ukw = W k) (hk : k + 256 < 2 ^ 31)
    (h : scmpi .gt .s (setup p L g v0).r28 0 = true) :
    1 ≤ (setup p L g v0).r28.toNat ∧ (setup p L g v0).r28.toNat ≤ k / 128 + 1 := by
  have h0 : toSigned 32 (i32 0) = 0 := by decide
  have hX : ∃ c ≤ 1,
      add32 (cdivS v0.ukw) (sel (cdivP v0.ukw) (i32 1) (i32 0)) = W (k / 128 + c) := by
    rw [hu, cdivS_W (by omega)]
    cases cdivP (W k)
    · exact ⟨0, by omega,
        by rw [show sel false (i32 1) (i32 0) = W 0 from rfl, add32_W (by omega)]⟩
    · exact ⟨1, le_rfl,
        by rw [show sel true (i32 1) (i32 0) = W 1 from rfl, add32_W (by omega)]⟩
  obtain ⟨c, hc, hXe⟩ := hX
  simp only [setup] at h ⊢
  rw [hXe] at h ⊢
  generalize hY : add32 (cdivS (addi (add32 (add32 (shl v0.co.row 8) v0.ukw)
    (sub32 v0.sc.c0 v0.sc.c1)) 256)) (sel (cdivP (addi (add32 (add32 (shl v0.co.row 8) v0.ukw)
      (sub32 v0.sc.c0 v0.sc.c1)) 256)) (i32 1) (i32 0)) = Y at h ⊢
  have hXs : toSigned 32 (r32 (W (k / 128 + c))) = (k / 128 + c : Nat) := by
    rw [r32_W (by omega)]; exact toSigned_W (by omega)
  have hy : (r32 Y).toNat < 2 ^ 32 := by simp only [r32, truncBits, BitVec.toNat_ofNat]; omega
  have hrr : r32 (r32 Y) = r32 Y := by
    apply BitVec.eq_of_toNat_eq; simp only [r32, truncBits, BitVec.toNat_ofNat]; omega
  simp only [min32] at h ⊢
  split_ifs at h ⊢ with hlt
  · rw [r32_W (by omega), toNat_W (by omega)]
    simp only [scmpi, PTX.compare, r32_W (show k / 128 + c < 2 ^ 32 by omega), h0] at h
    rw [toSigned_W (by omega)] at h
    simp at h
    omega
  · simp only [scmpi, PTX.compare, hrr, h0] at h
    have hpos : 0 < toSigned 32 (r32 Y) := by simpa using h
    obtain ⟨h1, h2⟩ := toSigned_lt hy hpos
    have hle : toSigned 32 (r32 Y) ≤ toSigned 32 (r32 (W (k / 128 + c))) := by
      by_contra hc'
      exact hlt (by simp only [PTX.compare]; simpa using (lt_of_not_ge hc'))
    rw [hXs] at hle
    omega

theorem iv_a7 (L : Launch) (g : Nat) : Iv 0 7 (andi (shru (tidW L g) 3) 7) :=
  iv_andi 7 (by norm_num)

theorem iv_a56 (L : Launch) (g : Nat) : Iv 0 56 (andi (shl (tidW L g) 3) 56) :=
  iv_andi 56 (by norm_num)

theorem iv_lane (L : Launch) (g : Nat) :
    Iv 0 63 (add32 (andi (shru (tidW L g) 3) 7) (andi (shl (tidW L g) 3) 56)) :=
  iv_add32 (iv_a7 L g) (iv_a56 L g) (by norm_num)

theorem iv_laneOr (L : Launch) (g : Nat) :
    Iv 0 63 (or32 (andi (shru (tidW L g) 3) 7) (andi (shl (tidW L g) 3) 56)) := by
  have h7 : (r32 (andi (shru (tidW L g) 3) 7)).toNat < 2 ^ 6 := by
    have := (iv_r32 (iv_a7 L g) (by norm_num)).2
    omega
  have h56 : (r32 (andi (shl (tidW L g) 3) 56)).toNat < 2 ^ 6 := by
    have := (iv_r32 (iv_a56 L g) (by norm_num)).2
    omega
  refine ⟨Nat.zero_le _, ?_⟩
  have h2 : (r32 (andi (shru (tidW L g) 3) 7) ||| r32 (andi (shl (tidW L g) 3) 56)).toNat < 64 := by
    simp only [BitVec.toNat_or]
    exact Nat.or_lt_two_pow h7 h56
  exact Nat.le_of_lt_succ h2

theorem iv_it (it : Fin 2) : Iv 0 64 (shl (i32 ((it.val : Nat) : Int)) 6) := by
  fin_cases it <;> exact ⟨Nat.zero_le _, by decide⟩

theorem iv_W {n : Nat} (h : n < 2 ^ 64) : Iv n n (W n) := iv_lit n h

/-- **The prime block's rows are below the used length plus a block.** -/
theorem row0_prime (v0 v : V) {k : Nat} (hsu : v.su = setup p L g v0) (hu : v0.ukw = W k)
    (hk : k + 256 < 2 ^ 31) (it : Fin 2) : (row0 p L g v .prime it).toNat ≤ k + 127 := by
  have hsel : Iv 0 (128 * (k / 128)) (sel (scmpi .gt .s (setup p L g v0).r28 0)
      (shl (addi (setup p L g v0).r28 (-1)) 7) (i32 0)) := by
    unfold sel
    split_ifs with hp'
    · obtain ⟨h1, h2⟩ := r28_pos v0 hu hk hp'
      generalize hB : (setup p L g v0).r28.toNat = B at h1 h2
      have hI : Iv B B (setup p L g v0).r28 := ⟨hB.ge, hB.le⟩
      have h3 := iv_addi_neg hI 1 h1 (by omega)
      have h4 := iv_shl h3 7 (by norm_num) (by omega)
      exact iv_mono (Nat.zero_le _) (by omega) h4
    · exact iv_mono le_rfl (Nat.zero_le _) (iv_i32 0 (by norm_num))
  have hor := iv_or (iv_r32 (iv_lane L g) (by norm_num)) (iv_r32 hsel (by omega))
  have h35 : Iv 0 (63 + 128 * (k / 128)) v.su.r35 := by
    rw [hsu]; simpa only [setup] using hor
  have := (iv_add32 h35 (iv_it it) (by omega)).2
  simp only [row0]
  omega

/-- **A later block's rows are below the used length plus a block**, given the round's offset
(`r56 - rnd ≥ 0`). -/
theorem row0_later (v0 v : V) {k r : Nat} (hsu : v.su = setup p L g v0) (hu : v0.ukw = W k)
    (hk : k + 256 < 2 ^ 31) (h56 : v.r56 = addi v.su.r28 (-2)) (hr : v.rnd = W r)
    (hr2 : (r : Int) + 2 ≤ toSigned 32 v.su.r28) {per : Per} (hper : per ≠ .prime)
    (it : Fin 2) : (row0 p L g v per it).toNat ≤ k + 127 := by
  have hpos : scmpi .gt .s (setup p L g v0).r28 0 = true := by
    have h0 : toSigned 32 (i32 0) = 0 := by decide
    have hrr : r32 (setup p L g v0).r28 = (setup p L g v0).r28 := by
      apply BitVec.eq_of_toNat_eq; simp only [setup, min32]; split_ifs <;>
        simp only [r32, truncBits, BitVec.toNat_ofNat] <;> omega
    rw [← hsu]
    simp only [scmpi, PTX.compare, h0]
    rw [hsu, hrr, ← hsu]
    simpa using (show (0 : Int) < toSigned 32 v.su.r28 by omega)
  obtain ⟨h1, h2⟩ := r28_pos v0 hu hk hpos
  rw [← hsu] at h1 h2
  generalize hB : v.su.r28.toNat = B at h1 h2
  have hBs : toSigned 32 v.su.r28 = B := by
    unfold toSigned; simp only; rw [hB, Nat.mod_eq_of_lt (by omega)]; split_ifs <;> omega
  have hrB : r + 2 ≤ B := by omega
  have hI : Iv B B v.su.r28 := ⟨hB.ge, hB.le⟩
  have h56' : Iv (B - 2) (B - 2) v.r56 := by rw [h56]; exact iv_addi_neg hI 2 (by omega) (by omega)
  have h56W : v.r56 = W (B - 2) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_W (by omega)]
    exact le_antisymm h56'.2 h56'.1
  have hsub : sub32 v.r56 v.rnd = W (B - 2 - r) := by
    rw [hr, h56W]
    exact sub32_W (by omega) (by omega)
  have hX : Iv 0 (128 * (k / 128) - 128) (shl (sub32 v.r56 v.rnd) 7) := by
    rw [hsub]
    exact iv_mono (Nat.zero_le _) (by
      have : (B - 2 - r) * 2 ^ 7 ≤ 128 * (k / 128) - 128 := by
        have : B - 2 - r + 1 ≤ k / 128 := by omega
        omega
      exact this) (iv_shl (iv_W (by omega)) 7 (by norm_num) (by omega))
  cases per
  · exact absurd rfl hper
  · have h3 := iv_add32 (iv_laneOr L g) hX (by omega)
    have := (iv_add32 h3 (iv_it it) (by omega)).2
    simp only [row0]
    omega
  · have h3 : Iv 0 (63 + (128 * (k / 128) - 128)) (or32 (or32 (andi (shru (tidW L g) 3) 7)
        (andi (shl (tidW L g) 3) 56)) (shl (sub32 v.r56 v.rnd) 7)) :=
      iv_or (iv_r32 (iv_laneOr L g) (by norm_num)) (iv_r32 hX (by omega))
    have := (iv_add32 h3 (iv_it it) (by omega)).2
    simp only [row0]
    omega

theorem setup_rd11 (v : V) : (setup p L g v).rd11 = ptRow p v := rfl

variable {m : Mem0} {X : Execution}

/-- **A page-table load of a loader lane returns a 32-bit word** (the launch's page word), at a
state whose tile setup is that of the scan's choice `b` (`hsu`, `hch0`, `hu0`), whose choice
and used-K word are `b`'s (`hch`, `hu`), and, in a later block, whose round is below the
block count less two (`hlate`, the warm and steady rounds). -/
theorem page_word (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hP : PageWords p X) {k : Nat} {b0 : Bool} {d : D}
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.loader b0, d⟩)))
    {e : Event} (he : X.get (g, k) = some e) {per : Per} {it : Fin 2}
    (hs : d.site = .pgLd per it) {v0 : V} {b : Nat} (hb : b < p.batch)
    (hsu : d.v.su = setup p L g v0) (hch0 : chosen v0.sc = W b) (hch : chosen d.v.sc = W b)
    (hu0 : v0.ukw = W (p.kLength b)) (hu : d.v.ukw = W (p.kLength b))
    (hlate : per ≠ .prime → ∃ r, d.v.r56 = addi d.v.su.r28 (-2) ∧ d.v.rnd = W r ∧
      (r : Int) + 2 ≤ toSigned 32 d.v.su.r28)
    {a : Acc} {bs : List (Option Byte)} (hk : e.kind = .rd a bs) :
    ∃ x, rebuild 3 bs = .ok (.bits 32 x) := by
  have hkl := (hp.lengths b hb).2.2
  have hr0 : (row0 p L g d.v per it).toNat < 2 ^ 31 := by
    by_cases hper : per = .prime
    · subst hper
      have := row0_prime v0 d.v hsu hu0 (by omega) it
      omega
    · obtain ⟨r, h56, hr, hr2⟩ := hlate hper
      have := row0_later v0 d.v hsu hu0 (by omega) h56 hr hr2 hper it
      omega
  have hrd : per = .prime → d.v.su.rd11 = ptRow p d.v := fun _ => by
    rw [hsu, setup_rd11]
    simp only [ptRow, hch0, hch]
  exact ⟨_, page_read hp hX hP hσ he hs hb hch hrd hu hr0 hk⟩

end Rows

end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceScanLd.Rd


/-! # The loader warps along the scheduler's closed forms

The loader warps (14 and 15) run the output warp's scheduler scan on their own scan words
(`Loader.SchedD`), so `toE` reads a loader state as an output-warp state: the scan sites as
themselves, the request's reads, the used-K read and the tile's blocks as the writeback
(`.ready 0`), the drain as the return of the pass it ends. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceScanLd
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.TraceScan PTX.Kernels.TmlFa4Fwd.Proof.TraceSched

noncomputable section

/-! ## The loader scan as the output warp's -/

/-- The output-warp site of a loader site (`l`: the drain's pass). -/
@[expose] def siteE (l : Bool) : Loader.Site → Epilogue.Site
  | .setmax => .start
  | .word k => .word k
  | .down k => .down k
  | .up k j => .up k j
  | .total k => .total k
  | .vote l => .vote l
  | .pre l => .pre l
  | .tiles l => .tiles l
  | .q0 => .q0
  | .q1 => .q1
  | .dw _ | .dq | .de | .da | .exit => .exit l
  | _ => .ready 0

/-- The output-warp state of a loader state: its scan words (the drain's pass is the Q parity's
reset, `qp = 0`, of the second pass's end). -/
@[expose] def toE (d : Loader.D) : Epilogue.D :=
  { site := siteE (decide (d.v.qp = i32 0)) d.site, w := d.v.sc.w, dn := d.v.sc.dn,
    tl := d.v.sc.tl, u1 := d.v.sc.u1, u2 := d.v.sc.u2, u4 := d.v.sc.u4, u8 := d.v.sc.u8,
    u16 := d.v.sc.u16, tot := d.v.sc.tot, grp := d.v.sc.grp, acc := d.v.sc.acc,
    gx := d.v.sc.gx, cur := d.v.sc.cur, bal := d.v.sc.bal, pv := d.v.sc.pv, nt := d.v.sc.nt,
    c0 := d.v.sc.c0, c1 := d.v.sc.c1 }

variable {p : Params} {L : Launch} {g w : Nat}

theorem toE_ite {c : Bool} {a b : Loader.D} :
    toE (Loader.D.ite c a b) = if c = true then toE a else toE b := by
  cases c <;> rfl

theorem batchOf_eq (l : Bool) : Loader.batchOf p l = Epilogue.batchOf p l := rfl

theorem dec_i32_1 : decide (i32 1 = i32 0) = false := by decide

theorem i32_1_ne : ¬ (i32 1 = i32 0) := by decide

theorem toE_scanExit (late : Bool) (d : Loader.D) (gx cur : BitVec 64) :
    toE (Loader.scanExit p late d gx cur) = Epilogue.scanExit p late (toE d) gx cur := by
  unfold Loader.scanExit Epilogue.scanExit
  rw [toE_ite, batchOf_eq]
  cases late <;> split <;> simp [toE, siteE, dec_i32_1]

theorem toE_loopHead (hcta : Loader.ctaW L g = Epilogue.ctaW L g) (late : Bool)
    (d : Loader.D) (grp acc : BitVec 64) :
    toE (Loader.loopHead p L g late d grp acc) =
      Epilogue.loopHead p L g late (toE d) grp acc := by
  unfold Loader.loopHead Epilogue.loopHead
  rw [toE_ite, toE_ite, toE_scanExit, hcta]
  cases late <;> rfl

theorem toE_afterTotal (hcta : Loader.ctaW L g = Epilogue.ctaW L g) (k : Epilogue.Scan)
    (d : Loader.D) (x : BitVec 64) :
    toE (Loader.afterTotal p L g k d x) = Epilogue.afterTotal p L g k (toE d) x := by
  unfold Loader.afterTotal Epilogue.afterTotal
  cases k <;> simp only [toE_ite, toE_scanExit, toE_loopHead hcta, hcta] <;> rfl

theorem word32_map (v : Value) (f : BitVec 64 → Loader.D) :
    (Loader.word32 v f).map (Option.map toE) = Epilogue.word32 v (fun x => toE (f x)) := by
  by_cases h : ∃ x, v = .bits 32 x
  · obtain ⟨x, rfl⟩ := h; rfl
  · have h1 : Loader.word32 v f = some none := by
      unfold Loader.word32; split
      · exact absurd ⟨_, rfl⟩ h
      · rfl
    have h2 : Epilogue.word32 v (fun x => toE (f x)) = some none := by
      unfold Epilogue.word32; split
      · exact absurd ⟨_, rfl⟩ h
      · rfl
    rw [h1, h2]; rfl

/-- The scan sites, where the loader lane steps as the output warp. -/
@[expose] def ScanSite : Loader.Site → Prop
  | .word _ | .down _ | .up _ _ | .total _ | .vote _ | .pre _ | .q0 | .q1 => True
  | _ => False

/-- **At a scan site the loader lane steps as the output warp.** -/
theorem succ_comm (hcta : Loader.ctaW L g = Epilogue.ctaW L g)
    {d : Loader.D} {e : Event} (hs : ScanSite d.site) :
    Epilogue.succ p L g (toE d) e = (Loader.succ p L g w d e).map (Option.map toE) := by
  rcases d with ⟨site, v, k⟩
  obtain ⟨pc, kd⟩ := e
  cases site <;> simp only [ScanSite] at hs
  all_goals (cases kd <;> simp only [Loader.succ, Epilogue.succ, toE, siteE,
    Option.map_none, Option.map_some])
  all_goals (try (rename_i bs; cases rebuild 3 bs <;> simp only [Option.map_none]))
  all_goals first
    | (rw [word32_map]; rfl)
    | (rw [word32_map]; congr 1; funext x; rename_i j _ _ _ _ _ _; fin_cases j <;> rfl)
    | (rw [word32_map]; congr 1; funext x; rw [toE_afterTotal hcta]; rfl)
    | (simp only [Loader.D.ite, Loader.scAt]; split <;> rfl)

/-! ## The loader's rounds: how many packets a tile has -/

section Rounds
open PTX.Kernels.TmlFa4Fwd.Proof.Loader

/-- The signed value of a 32-bit word. -/
abbrev sv (x : BitVec 64) : Int := toSigned 32 x

/-- The warm rounds of a tile with block word `b`. -/
@[expose] def wRn (b : BitVec 64) : Nat := (min (max (sv (addi b (-1))) 0) 9).toNat

/-- The warm rounds done before the steady rounds: none with fewer than two blocks. -/
@[expose] def w0 (b : BitVec 64) : Nat := if sv b < 2 then 0 else wRn b

/-- **The packets of a tile with block word `b`.** -/
@[expose] def pkts (b : BitVec 64) : Nat :=
  2 + 2 * w0 b + 2 * (sv (addi b (-1)) - wRn b).toNat

/-- The tile's blocks: the first block, a warm round, a steady round, the last Bias group. -/
inductive Blk where
  | prime | warm | steady | tma6
  deriving DecidableEq

/-- The block of a site of the tile's loads (`none` elsewhere). -/
@[expose] def bc : Site → Option Blk
  | .pgLd per _ | .pgSt per _ | .rwSt per _ | .slot per _ | .ptP per _ _ | .ptR per _ _
  | .ptS per _ _ | .lw per _ _ | .xl per _ _ | .xh per _ _ | .cp per _ _ _ | .commit per _
  | .arrive per _ =>
    some (match per with | .prime => .prime | .warm => .warm | .steady => .steady)
  | .tw t | .te t _ | .ta t | .tc t _ =>
    some (if t.val < 4 then .prime else if t.val < 6 then .warm else .tma6)
  | _ => none

/-- A site of the tile's loads. -/
abbrev Site.blk (s : Site) : Bool := (bc s).isSome

/-- The commits of the current block before a site. -/
@[expose] def inBlk : Site → Nat
  | .slot _ v | .ptP _ v _ | .ptR _ v _ | .ptS _ v _ | .lw _ v _ | .xl _ v _ | .xh _ v _
  | .cp _ v _ _ | .commit _ v => if v then 1 else 0
  | .arrive _ v => if v then 2 else 1
  | .tw t | .te t _ | .ta t | .tc t _ => if t.val < 6 then 1 else 0
  | _ => 0

/-- The shuffles of the current packet before a site. -/
@[expose] def pktSh : Site → Nat
  | .lw _ _ h => 16 * h.val
  | .xl _ _ i => 2 * i.val
  | .xh _ _ i => 2 * i.val + 1
  | .cp _ _ i _ => 2 * i.val + 2
  | .commit _ _ => 32
  | _ => 0

/-- A commit adds one to the block's commits. -/
abbrev cm (e : Event) : Nat := if TraceLoader.isACom e then 1 else 0

/-- The commits of thread `g` before its event `k`. -/
abbrev cmc (X : Execution) (g k : Nat) : Nat := ((X.tr g).take k).countP TraceLoader.isACom

/-- The rounds conjuncts of a block `o` at a state with `ib` commits of its block so far. -/
@[expose] def RoundsB (o : Option Blk) (ib : Nat) (v : V) (nc : Nat) : Prop :=
  match o with
  | some .prime => nc = ib
  | some .warm => ∃ r, v.rnd = W r ∧ 2 ≤ sv v.su.r28 ∧ r < wRn v.su.r28 ∧ nc = 2 + 2 * r + ib
  | some .steady => ∃ r, v.rnd = W r ∧ wRn v.su.r28 ≤ r ∧ (r : Int) < sv (addi v.su.r28 (-1)) ∧
      nc = 2 + 2 * w0 v.su.r28 + 2 * (r - wRn v.su.r28) + ib
  | some .tma6 => v.rnd = W (wRn v.su.r28) ∧ 2 ≤ sv v.su.r28 ∧ nc = 2 + 2 * wRn v.su.r28 + ib
  | none => True

/-- The rounds conjuncts at a state of the tile's blocks, with `nc` commits so far. -/
@[expose] def Rounds (s : Site) (v : V) (nc : Nat) : Prop :=
  v.su.r31 = addi v.su.r28 (-1) ∧ RoundsB (bc s) (inBlk s) v nc

theorem sv_spec (x : BitVec 64) :
    sv x % 2 ^ 32 = ((x.toNat % 2 ^ 32 : Nat) : Int) ∧ -2 ^ 31 ≤ sv x ∧ sv x < 2 ^ 31 := by
  simp only [sv, toSigned]
  have h := Nat.mod_lt x.toNat (show 0 < 2 ^ 32 by decide)
  split <;> omega

theorem sv_r32 (x : BitVec 64) : sv (r32 x) = sv x := by
  simp only [sv, toSigned, r32, truncBits, BitVec.toNat_ofNat]
  rw [show x.toNat % 2 ^ 32 % 2 ^ 64 % 2 ^ (32 : Nat) = x.toNat % 2 ^ 32 by omega]

theorem sv_W {n : Nat} (h : n < 2 ^ 31) : sv (W n) = n := toSigned_W h

theorem toNat_addi (x : BitVec 64) (n : Int) :
    ((addi x n).toNat : Int) % 2 ^ 32 = ((x.toNat : Int) + n) % 2 ^ 32 := by
  simp only [addi, r32, i32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt]
  omega

theorem sv_addi_neg1 (x : BitVec 64) (h : -2 ^ 31 < sv x) : sv (addi x (-1)) = sv x - 1 := by
  have h1 := sv_spec (addi x (-1))
  have h2 := sv_spec x
  have h3 := toNat_addi x (-1)
  omega

theorem scmp_lt_s (x y : BitVec 64) : scmp .lt .s x y = decide (sv x < sv y) := by
  simp only [scmp, PTX.compare]
  rw [show toSigned 32 (r32 x) = sv x from sv_r32 x, show toSigned 32 (r32 y) = sv y from sv_r32 y]

theorem scmp_ge_s (x y : BitVec 64) : scmp .ge .s x y = decide (sv y ≤ sv x) := by
  simp only [scmp, PTX.compare]
  rw [show toSigned 32 (r32 x) = sv x from sv_r32 x, show toSigned 32 (r32 y) = sv y from sv_r32 y]

theorem sv_i32 {n : Int} (h0 : -2 ^ 31 ≤ n) (h1 : n < 2 ^ 31) : sv (i32 n) = n := by
  have h := sv_spec (i32 n)
  have h2 : ((i32 n).toNat : Int) % 2 ^ 32 = n % 2 ^ 32 := by
    simp only [i32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
    omega
  omega

theorem scmpi_lt_s (x : BitVec 64) {n : Int} (h0 : -2 ^ 31 ≤ n) (h1 : n < 2 ^ 31) :
    scmpi .lt .s x n = decide (sv x < n) := by
  simp only [scmpi, PTX.compare]
  rw [show toSigned 32 (r32 x) = sv x from sv_r32 x,
    show toSigned 32 (i32 n) = n from sv_i32 h0 h1]

theorem scmpi_gt_s (x : BitVec 64) {n : Int} (h0 : -2 ^ 31 ≤ n) (h1 : n < 2 ^ 31) :
    scmpi .gt .s x n = decide (n < sv x) := by
  simp only [scmpi, PTX.compare]
  rw [show toSigned 32 (r32 x) = sv x from sv_r32 x,
    show toSigned 32 (i32 n) = n from sv_i32 h0 h1]

/-- The warm rounds as the code computes them (`warmRounds`). -/
theorem warm_eq (x : BitVec 64) :
    min32 (max32 x (i32 0)) (i32 9) = W (min (max (sv x) 0) 9).toNat := by
  have hs := sv_spec x
  have h0 : sv (i32 0) = 0 := sv_i32 (by decide) (by decide)
  have h9 : sv (i32 9) = 9 := sv_i32 (by decide) (by decide)
  simp only [max32, min32]
  have hm : PTX.compare .gt .s 32 (r32 x) (r32 (i32 0)) = decide (0 < sv x) := by
    simp only [PTX.compare]
    rw [show toSigned 32 (r32 x) = sv x from sv_r32 x,
      show toSigned 32 (r32 (i32 0)) = 0 from (sv_r32 _).trans h0]
  rw [hm]
  by_cases hp : 0 < sv x
  · simp only [hp, decide_true, ↓reduceIte]
    have hl : PTX.compare .lt .s 32 (r32 (r32 x)) (r32 (i32 9)) = decide (sv x < 9) := by
      simp only [PTX.compare]
      rw [show toSigned 32 (r32 (r32 x)) = sv x from (sv_r32 _).trans (sv_r32 x),
        show toSigned 32 (r32 (i32 9)) = 9 from (sv_r32 _).trans h9]
    rw [hl]
    by_cases h9' : sv x < 9
    · simp only [h9', decide_true, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq
      have hx := sv_spec x
      simp only [r32, truncBits, BitVec.toNat_ofNat, W]
      omega
    · simp only [h9', decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [show min (max (sv x) 0) 9 = 9 by omega]
      rfl
  · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hl : PTX.compare .lt .s 32 (r32 (r32 (i32 0))) (r32 (i32 9)) = true := by
      simp only [PTX.compare]
      rw [show toSigned 32 (r32 (r32 (i32 0))) = 0 from (sv_r32 _).trans ((sv_r32 _).trans h0),
        show toSigned 32 (r32 (i32 9)) = 9 from (sv_r32 _).trans h9]
      decide
    rw [hl]
    simp only [↓reduceIte]
    rw [show min (max (sv x) 0) 9 = 0 by omega]
    rfl

theorem wRn_le (b : BitVec 64) : wRn b ≤ 9 := by
  unfold wRn; omega

theorem wRn_pos {b : BitVec 64} (h : 2 ≤ sv b) : 1 ≤ wRn b := by
  have := sv_addi_neg1 b (by omega)
  unfold wRn; omega

theorem w0_of {b : BitVec 64} (h : 2 ≤ sv b) : w0 b = wRn b := by
  unfold w0; simp only [show ¬ sv b < 2 by omega, ↓reduceIte]

theorem warmRounds_eq {v : V} (h : v.su.r31 = addi v.su.r28 (-1)) :
    warmRounds v = W (wRn v.su.r28) := by
  simp only [warmRounds, h, warm_eq, wRn]

/-- **The packets are the closed form's** (`ldPk`'s): two with fewer than two blocks, else two
per block (the block word is not the least 32-bit word). -/
theorem pkts_eq {b : BitVec 64} (hb : -2 ^ 31 < sv b) :
    pkts b = if sv b < 2 then 2 else 2 * (sv b).toNat := by
  have h1 := sv_addi_neg1 b hb
  unfold pkts w0 wRn
  split_ifs with h <;> omega


theorem sv_shrs7 (x : BitVec 64) : -2 ^ 24 ≤ sv (shrs x 7) ∧ sv (shrs x 7) < 2 ^ 24 := by
  have h7 : (i32 7).toNat = 7 := by decide
  have hx := sv_spec x
  have hq : sv (shrs x 7) = sv x / 2 ^ 7 := by
    simp only [shrs, h7, show min 7 32 = 7 by decide]
    rw [show toSigned 32 (r32 x) = sv x from sv_r32 x]
    exact sv_i32 (by omega) (by omega)
  rw [hq]; omega

theorem sv_add01 {a : BitVec 64} {c : Bool} (h0 : -2 ^ 24 ≤ sv a) (h1 : sv a < 2 ^ 24) :
    -2 ^ 24 ≤ sv (add32 a (sel c (i32 1) (i32 0))) := by
  have ha := sv_spec a
  have key : ∀ y : BitVec 64, (y.toNat : Int) % 2 ^ 32 ≤ 1 → (y.toNat : Int) % 2 ^ 32 ≥ 0 →
      -2 ^ 24 ≤ sv (add32 a y) := by
    intro y hy0 hy1
    have hr := sv_spec (add32 a y)
    have ht : ((add32 a y).toNat : Int) % 2 ^ 32 = ((a.toNat : Int) + y.toNat) % 2 ^ 32 := by
      simp only [add32, r32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add]
      omega
    omega
  cases c
  · exact key _ (by decide) (by decide)
  · exact key _ (by decide) (by decide)

theorem sv_min32_ge {x y : BitVec 64} {n : Int} (hx : n ≤ sv x) (hy : n ≤ sv y) :
    n ≤ sv (min32 x y) := by
  simp only [min32]
  split
  · rw [sv_r32]; exact hx
  · rw [sv_r32]; exact hy

/-- **The tile's block word is not the least 32-bit word** (it is at least `-2^24`). -/
theorem r28_gt (p : Params) (L : Launch) (g : Nat) (v : V) :
    -2 ^ 31 < sv (setup p L g v).r28 := by
  have h1 := sv_shrs7 (add32 v.ukw (shru (shrs v.ukw 31) 25))
  have h2 := sv_shrs7 (add32 (addi (add32 (add32 (shl (v.co.row) 8) v.ukw)
    (sub32 v.sc.c0 v.sc.c1)) 256) (shru (shrs (addi (add32 (add32 (shl (v.co.row) 8) v.ukw)
    (sub32 v.sc.c0 v.sc.c1)) 256) 31) 25))
  have := sv_min32_ge (sv_add01 (c := cdivP v.ukw) h1.1 h1.2)
    (sv_add01 (c := cdivP (addi (add32 (add32 (shl (v.co.row) 8) v.ukw)
      (sub32 v.sc.c0 v.sc.c1)) 256)) h2.1 h2.2)
  simp only [setup, cdivS]
  omega

end Rounds

/-! ## The loader's blocks: what a step keeps -/

section Blocks
open PTX.Kernels.TmlFa4Fwd.Proof.Loader

/-- The shuffles, ballots and commits of a site's event. -/
@[expose] def shAt : Site → Nat
  | .xl .. | .xh .. | .down _ | .up _ _ | .total _ | .pre _ | .tiles _ => 1
  | _ => 0
@[expose] def vtAt : Site → Nat
  | .vote _ => 1
  | _ => 0
@[expose] def cmAt : Site → Nat
  | .commit .. => 1
  | _ => 0

/-- **The counts of a loader event** are its site's. -/
theorem ev_counts {d : D} {e : Event} (hev : Ev p L g w d e) :
    sh e = shAt d.site ∧ vt e = vtAt d.site ∧ cm e = cmAt d.site := by
  obtain ⟨pc, kind⟩ := e
  rcases d with ⟨site, v, k⟩
  cases site
  case word sk => cases sk <;> simp only [Ev] at hev <;>
    rcases hev with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨rfl, rfl, rfl⟩
  all_goals simp only [Ev] at hev
  all_goals first
    | (subst hev; exact ⟨rfl, rfl, rfl⟩)
    | (rcases hev with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨rfl, rfl, rfl⟩)
    | (rcases hev with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨rfl, rfl, rfl⟩)
    | (rcases hev with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨rfl, rfl, rfl⟩)
    | (rcases hev with ⟨_, _, rfl, _⟩ | ⟨_, rfl⟩ <;> exact ⟨rfl, rfl, rfl⟩)
    | (obtain ⟨_, rfl⟩ := hev; exact ⟨rfl, rfl, rfl⟩)
    | (obtain ⟨_, _, rfl⟩ := hev; exact ⟨rfl, rfl, rfl⟩)
    | (obtain ⟨_, _, _, rfl⟩ := hev; exact ⟨rfl, rfl, rfl⟩)

/-- The ends of a block's V half and of the last Bias group (their successors may leave the
block). -/
@[expose] def blkEnd : Site → Bool
  | .arrive _ v => v
  | .te t i => decide (t.val = 6 ∧ i.val = 2)
  | .tc t c => decide (t.val = 6 ∧ c.val = 1)
  | _ => false

/-- What a step inside a block keeps. -/
@[expose] def BlkKeeps (d d' : D) : Prop :=
  d'.v.sc = d.v.sc ∧ d'.v.su = d.v.su ∧ d'.v.rnd = d.v.rnd ∧ bc d'.site = bc d.site ∧
    pktSh d'.site + 32 * cmAt d.site = pktSh d.site + shAt d.site ∧
    inBlk d'.site = inBlk d.site + cmAt d.site ∧ vtAt d.site = 0 ∧ d'.v.r56 = d.v.r56 ∧
    d'.v.ukw = d.v.ukw

/-- **A step inside a block keeps the scan state, the setup and the round, and counts its commit
and its shuffle.** -/
theorem blk_step {d d' : D} {e : Event} (hb : (bc d.site).isSome = true)
    (hx : blkEnd d.site = false) (hn : succ p L g w d e = some (some d')) : BlkKeeps d d' := by
  rcases d with ⟨s, v, kk⟩
  cases s <;> simp only [bc, Option.isSome, Bool.false_eq_true] at hb
  all_goals simp only [blkEnd, decide_eq_false_iff_not] at hx
  all_goals simp only [succ, word32, D.mk', pgEnter, D.iteS, pkStart, afterArrive, groupEnd,
    teNext, teElected, D.ite] at hn
  all_goals (repeat' split at hn)
  all_goals simp only [Option.some.injEq, reduceCtorEq] at hn
  all_goals try subst hn
  all_goals first
    | (simp [BlkKeeps, bc, inBlk, pktSh, shAt, vtAt, cmAt]; done)
    | (simp [BlkKeeps, bc, inBlk, pktSh, shAt, vtAt, cmAt]; omega)
    | (simp_all [BlkKeeps, bc, inBlk, pktSh, shAt, vtAt, cmAt]; done)
    | (rename_i hv; cases hv <;> simp [BlkKeeps, bc, inBlk, pktSh, shAt, vtAt, cmAt])


/-! ### The successors at the ends of the blocks -/

/-- Where a state is after the end of a block: in a block with its rounds conjuncts and no
shuffle of a packet, or at the start of the second pass with all the tile's packets. -/
@[expose] def AfterBlk (p : Params) (L : Launch) (g : Nat) (d d' : D) (nc : Nat) : Prop :=
  (d'.v.sc = d.v.sc ∧ d'.v.su = d.v.su ∧ (bc d'.site).isSome = true ∧
      Rounds d'.site d'.v nc ∧ pktSh d'.site = 0 ∧ d'.v.r56 = addi d'.v.su.r28 (-2) ∧
      d'.v.ukw = d.v.ukw) ∨
    (∃ s v', d' = passStart p L g true (D.mk' s v') ∧ v'.sc = d.v.sc ∧ nc = pkts d.v.su.r28)

theorem iteS_pos {c : Bool} {a b : D} (h : c = true) (ha : a.k = 0) : D.iteS c a b = a := by
  subst h; obtain ⟨s, v, k⟩ := a; simp only at ha; subst ha; rfl

theorem iteS_neg {c : Bool} {a b : D} (h : c = false) (hb : b.k = 0) : D.iteS c a b = b := by
  subst h; obtain ⟨s, v, k⟩ := b; simp only at hb; subst hb; rfl

theorem ite_k {c : Bool} {a b : D} (ha : a.k = 0) (hb : b.k = 0) : (D.ite c a b).k = 0 := by
  unfold D.ite; split <;> assumption

theorem passStart_k (late : Bool) (d : D) : (passStart p L g late d).k = 0 := by
  unfold passStart; exact ite_k rfl rfl

theorem pgEnter_k (d : D) (per : Per) (it : Fin 2) : (pgEnter p L g d per it).k = 0 := rfl

theorem pgEnter_props (d : D) (per : Per) (it : Fin 2) :
    (pgEnter p L g d per it).v.sc = d.v.sc ∧ (pgEnter p L g d per it).v.su = d.v.su ∧
      (pgEnter p L g d per it).v.rnd = d.v.rnd ∧
      bc (pgEnter p L g d per it).site = bc (.pgLd per it) ∧
      inBlk (pgEnter p L g d per it).site = 0 ∧ pktSh (pgEnter p L g d per it).site = 0 ∧
      (pgEnter p L g d per it).v.r56 = d.v.r56 ∧ (pgEnter p L g d per it).v.ukw = d.v.ukw := by
  unfold pgEnter D.iteS
  split <;> simp [bc, inBlk, pktSh]

/-- A block's first state from the page loop's entry. -/
theorem after_pg {d : D} {per : Per} {nc : Nat} (s : Site) (v0 : V) (hsc : v0.sc = d.v.sc)
    (hsu : v0.su = d.v.su) (hu : v0.ukw = d.v.ukw) (h56 : v0.r56 = addi v0.su.r28 (-2))
    (h31 : v0.su.r31 = addi v0.su.r28 (-1))
    (hB : RoundsB (bc (.pgLd per 0)) 0 v0 nc) :
    AfterBlk p L g d (pgEnter p L g (D.mk' s v0) per 0) nc := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    pgEnter_props (p := p) (L := L) (g := g) (D.mk' s v0) per 0
  refine .inl ⟨h1.trans hsc, h2.trans hsu, by rw [h4]; cases per <;> rfl, ?_, h6,
    by rw [h7, h2]; exact h56, h8.trans hu⟩
  refine ⟨by rw [h2]; exact h31, ?_⟩
  rw [h4, h5]
  cases per <;> simpa [RoundsB, bc, h2, h3] using hB

theorem afterTail_eq (d : D) : afterTail p L g d =
    D.iteS (scmp .ge .s (warmRounds d.v) d.v.su.r31)
      (passStart p L g true (D.mk' d.site { d.v with rnd := warmRounds d.v }))
      (pgEnter p L g (D.mk' d.site { d.v with rnd := warmRounds d.v }) .steady 0) := rfl

/-- **After the warm rounds** (`afterTail`): the steady rounds from `wRn b`, or the second pass. -/
theorem after_tail {d : D} {nc : Nat} (h31 : d.v.su.r31 = addi d.v.su.r28 (-1))
    (h56 : d.v.r56 = addi d.v.su.r28 (-2))
    (hnc : nc = 2 + 2 * w0 d.v.su.r28) :
    AfterBlk p L g d (afterTail p L g d) nc := by
  have hw := warmRounds_eq h31
  have hs : sv (W (wRn d.v.su.r28)) = wRn d.v.su.r28 :=
    sv_W (by have := wRn_le d.v.su.r28; omega)
  rw [afterTail_eq, hw]
  by_cases hc : sv (addi d.v.su.r28 (-1)) ≤ (wRn d.v.su.r28 : Int)
  · have hc' : scmp .ge .s (W (wRn d.v.su.r28)) d.v.su.r31 = true := by
      rw [scmp_ge_s, hs, h31]; exact decide_eq_true hc
    rw [iteS_pos hc' (passStart_k _ _)]
    refine .inr ⟨d.site, { d.v with rnd := W (wRn d.v.su.r28) }, rfl, rfl, ?_⟩
    rw [hnc, pkts, show (sv (addi d.v.su.r28 (-1)) - wRn d.v.su.r28).toNat = 0 by omega,
      Nat.mul_zero, Nat.add_zero]
  · have hc' : scmp .ge .s (W (wRn d.v.su.r28)) d.v.su.r31 = false := by
      rw [scmp_ge_s, hs, h31]; exact decide_eq_false hc
    rw [iteS_neg hc' (pgEnter_k _ _ _)]
    have hB : RoundsB (some .steady) 0 { d.v with rnd := W (wRn d.v.su.r28) } nc :=
      ⟨wRn d.v.su.r28, rfl, le_refl _,
        show (wRn d.v.su.r28 : Int) < sv (addi d.v.su.r28 (-1)) by omega, by simp [hnc]⟩
    exact after_pg d.site _ rfl rfl rfl h56 h31 hB

theorem afterBlk_of {d d0 x : D} {nc : Nat} (h : AfterBlk p L g d0 x nc)
    (hsc : d0.v.sc = d.v.sc) (hsu : d0.v.su = d.v.su) (hu : d0.v.ukw = d.v.ukw) :
    AfterBlk p L g d x nc := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7⟩ | ⟨s, v', h1, h2, h3⟩
  · exact .inl ⟨h1.trans hsc, h2.trans hsu, h3, h4, h5, h6, h7.trans hu⟩
  · exact .inr ⟨s, v', h1, h2.trans hsc, by rw [h3, hsu]⟩

theorem afterWarm_eq (d : D) : afterWarm p L g w d =
    D.iteS (not14 w || !(scmpi .gt .s d.v.su.r28 10 && scmpi .lt .s d.v.su.r29 0))
      (afterTail p L g d) (D.mk' (.tw 6) d.v) := rfl

theorem afterTail_k (d : D) : (afterTail p L g d).k = 0 := rfl

/-- **After the warm rounds, warp 14's last Bias group or the steady rounds.** -/
theorem after_warm {d : D} {nc : Nat} (h31 : d.v.su.r31 = addi d.v.su.r28 (-1))
    (h56 : d.v.r56 = addi d.v.su.r28 (-2))
    (hnc : nc = 2 + 2 * w0 d.v.su.r28) (h6 : 10 < sv d.v.su.r28 → d.v.rnd = W (wRn d.v.su.r28)) :
    AfterBlk p L g d (afterWarm p L g w d) nc := by
  rw [afterWarm_eq]
  cases hc : (not14 w || !(scmpi .gt .s d.v.su.r28 10 && scmpi .lt .s d.v.su.r29 0))
  · rw [iteS_neg rfl rfl]
    have hg : scmpi .gt .s d.v.su.r28 10 = true := by
      revert hc; cases scmpi .gt .s d.v.su.r28 10 <;> simp
    rw [scmpi_gt_s _ (by decide) (by decide)] at hg
    have h10 : (10 : Int) < sv d.v.su.r28 := of_decide_eq_true hg
    refine .inl ⟨rfl, rfl, rfl, ⟨h31, ?_⟩, rfl, h56, rfl⟩
    show d.v.rnd = W (wRn d.v.su.r28) ∧ 2 ≤ sv d.v.su.r28 ∧ nc = 2 + 2 * wRn d.v.su.r28 + 0
    exact ⟨h6 h10, by omega, by rw [hnc, w0_of (by omega), Nat.add_zero]⟩
  · rw [iteS_pos rfl (afterTail_k _)]
    exact after_tail h31 h56 hnc

theorem afterPrime_eq (d : D) : afterPrime p L g w d =
    D.iteS (scmpi .lt .s d.v.su.r28 2)
      (afterWarm p L g w (D.mk' d.site
        { d.v with slot := i32 2, par := i32 1, r56 := addi d.v.su.r28 (-2) }))
      (pgEnter p L g (D.mk' d.site
        { d.v with
          slot := i32 2
          par := i32 1
          r56 := addi d.v.su.r28 (-2)
          rnd := i32 0
          bq1 := d.v.bq0 }) .warm 0) := rfl

theorem afterWarm_k (d : D) : (afterWarm p L g w d).k = 0 := by
  rw [afterWarm_eq]

/-- **After the first block**: the warm rounds, or as after the warm rounds. -/
theorem after_prime {d : D} {nc : Nat} (h31 : d.v.su.r31 = addi d.v.su.r28 (-1))
    (hnc : nc = 2) : AfterBlk p L g d (afterPrime p L g w d) nc := by
  rw [afterPrime_eq]
  by_cases hc : sv d.v.su.r28 < 2
  · have hc' : scmpi .lt .s d.v.su.r28 2 = true := by
      rw [scmpi_lt_s _ (by decide) (by decide)]; exact decide_eq_true hc
    rw [iteS_pos hc' (afterWarm_k _)]
    refine afterBlk_of (after_warm h31 rfl ?_ fun h => absurd (show 10 < sv d.v.su.r28 from h)
      (by omega)) rfl rfl rfl
    show nc = 2 + 2 * w0 d.v.su.r28
    rw [hnc, w0]; simp [hc]
  · have hc' : scmpi .lt .s d.v.su.r28 2 = false := by
      rw [scmpi_lt_s _ (by decide) (by decide)]; exact decide_eq_false hc
    rw [iteS_neg hc' (pgEnter_k _ _ _)]
    have hB : RoundsB (some .warm) 0 { d.v with
        slot := i32 2
        par := i32 1
        r56 := addi d.v.su.r28 (-2)
        rnd := i32 0
        bq1 := d.v.bq0 } nc :=
      ⟨0, rfl, show 2 ≤ sv d.v.su.r28 by omega,
        show 0 < wRn d.v.su.r28 from wRn_pos (by omega), by simp [hnc]⟩
    exact after_pg d.site _ rfl rfl rfl rfl h31 hB

theorem warmEnd_eq (d : D) : warmEnd p L g w d =
    D.iteS (scmp .ne .b (addi d.v.rnd 1) (warmRounds d.v))
      (pgEnter p L g (D.mk' d.site (roundV d.v)) .warm 0)
      (afterWarm p L g w (D.mk' d.site (roundV d.v))) := rfl

/-- **After a warm round's V half**: the next warm round, or the end of the warm rounds. -/
theorem warm_end {d : D} {nc r : Nat} (h31 : d.v.su.r31 = addi d.v.su.r28 (-1))
    (h56 : d.v.r56 = addi d.v.su.r28 (-2))
    (hr : d.v.rnd = W r) (h2 : 2 ≤ sv d.v.su.r28) (hlt : r < wRn d.v.su.r28)
    (hnc : nc = 2 + 2 * r + 2) :
    AfterBlk p L g d (warmEnd p L g w d) nc := by
  have h9 := wRn_le d.v.su.r28
  have ha : addi d.v.rnd 1 = W (r + 1) := by rw [hr]; exact addi1_W (by omega)
  have hrv : (roundV d.v).rnd = W (r + 1) := ha
  rw [warmEnd_eq, ha, warmRounds_eq h31, scmp_ne_b_W (by omega) (by omega)]
  by_cases hc : r + 1 = wRn d.v.su.r28
  · rw [iteS_neg (decide_eq_false (not_not.mpr hc)) (afterWarm_k _)]
    refine afterBlk_of (after_warm h31 h56 ?_ fun _ => ?_) rfl rfl rfl
    · show nc = 2 + 2 * w0 d.v.su.r28
      rw [hnc, w0_of h2]; omega
    · show (roundV d.v).rnd = W (wRn d.v.su.r28)
      rw [hrv, hc]
  · rw [iteS_pos (decide_eq_true hc) (pgEnter_k _ _ _)]
    have hB : RoundsB (some .warm) 0 (roundV d.v) nc :=
      ⟨r + 1, hrv, show 2 ≤ sv d.v.su.r28 from h2, show r + 1 < wRn d.v.su.r28 by omega,
        by simp [hnc]; omega⟩
    exact after_pg d.site _ rfl rfl rfl h56 h31 hB

theorem steadyEnd_eq (d : D) : steadyEnd p L g d =
    D.iteS (scmp .lt .s (addi d.v.rnd 1) d.v.su.r31)
      (pgEnter p L g (D.mk' d.site (roundV d.v)) .steady 0)
      (passStart p L g true (D.mk' d.site (roundV d.v))) := rfl

/-- **After a steady round's V half**: the next steady round, or the second pass. -/
theorem steady_end {d : D} {nc r : Nat} (h31 : d.v.su.r31 = addi d.v.su.r28 (-1))
    (h56 : d.v.r56 = addi d.v.su.r28 (-2))
    (hr : d.v.rnd = W r) (hle : wRn d.v.su.r28 ≤ r) (hlt : (r : Int) < sv (addi d.v.su.r28 (-1)))
    (hnc : nc = 2 + 2 * w0 d.v.su.r28 + 2 * (r - wRn d.v.su.r28) + 2) :
    AfterBlk p L g d (steadyEnd p L g d) nc := by
  have hs := sv_spec (addi d.v.su.r28 (-1))
  have ha : addi d.v.rnd 1 = W (r + 1) := by rw [hr]; exact addi1_W (by omega)
  have hrv : (roundV d.v).rnd = W (r + 1) := ha
  have hsv : sv (W (r + 1)) = (r + 1 : Nat) := sv_W (by omega)
  rw [steadyEnd_eq, ha, scmp_lt_s, hsv, h31]
  by_cases hc : ((r + 1 : Nat) : Int) < sv (addi d.v.su.r28 (-1))
  · rw [iteS_pos (decide_eq_true hc) (pgEnter_k _ _ _)]
    have hB : RoundsB (some .steady) 0 (roundV d.v) nc :=
      ⟨r + 1, hrv, show wRn d.v.su.r28 ≤ r + 1 by omega,
        show ((r + 1 : Nat) : Int) < sv (addi d.v.su.r28 (-1)) from hc, by simp [hnc]; omega⟩
    exact after_pg d.site _ rfl rfl rfl h56 h31 hB
  · rw [iteS_neg (decide_eq_false hc) (passStart_k _ _)]
    refine .inr ⟨d.site, roundV d.v, rfl, rfl, ?_⟩
    have key : ∀ (a b : Nat) (S : Int), b ≤ r → (r : Int) < S → ¬ ((r + 1 : Nat) : Int) < S →
        2 + 2 * a + 2 * (r - b) + 2 = 2 + 2 * a + 2 * (S - b).toNat := by
      intro a b S h1 h2 h3; omega
    rw [hnc, pkts]
    exact key _ _ _ hle hlt hc

end Blocks

/-! ## The loader's reference values -/

section LFits
open PTX.Kernels.TmlFa4Fwd.Proof.Loader

/-- The pass of a loader state's scan (`true`: the second; at the drain the Q parity's reset). -/
@[expose] def lateS (d : D) : Bool :=
  match d.site with
  | .word k | .down k | .up k _ | .total k => k.late
  | .vote l | .pre l | .tiles l => l
  | .dw _ | .dq | .de | .da | .exit => decide (d.v.qp = i32 0)
  | _ => false

/-- **The reference values at a state of a loader lane**, with the thread's shuffles `ns`,
ballots `nv` and commits `nc` before it: the output warp's on `toE d` at the shuffle count less
32 per committed packet and the current packet's shuffles; in the blocks the tile's setup is the
reference one and the rounds follow `Rounds`; in the second pass all the tile's packets are
committed. -/
@[expose] def LFits (p : Params) (L : Launch) (g : Nat) (d : D) (ns nv nc : Nat) : Prop :=
  if d.site = .setmax then ns = 3 ∧ nv = 0 ∧ nc = 0
  else if (bc d.site).isSome then
    32 * nc + pktSh d.site ≤ ns ∧ Fits p L g (toE d) (ns - 32 * nc - pktSh d.site) nv ∧
      d.v.su = setup p L g (vRef p L g) ∧ Rounds d.site d.v nc ∧
      (bc d.site ≠ some .prime → d.v.r56 = addi d.v.su.r28 (-2)) ∧
      d.v.ukw = Mma.ukv p (chosen1 p (g / L.block))
  else
    32 * nc ≤ ns ∧ Fits p L g (toE d) (ns - 32 * nc) nv ∧
      nc = (if lateS d then ldPk p L g else 0) ∧
      ((d.site = .q0 ∨ d.site = .q1 ∨ d.site = .uk) → d.v.co = coords p L g d.v.sc) ∧
      ((d.site = .vote true ∨ d.site = .pre true ∨ d.site = .tiles true) → d.v.qp = i32 0)

/-- The off-block part of `LFits`. -/
@[expose] def LOff (p : Params) (L : Launch) (g : Nat) (d : D) (ns nv nc : Nat) : Prop :=
  32 * nc ≤ ns ∧ Fits p L g (toE d) (ns - 32 * nc) nv ∧
    nc = (if lateS d then ldPk p L g else 0) ∧
    ((d.site = .q0 ∨ d.site = .q1 ∨ d.site = .uk) → d.v.co = coords p L g d.v.sc) ∧
    ((d.site = .vote true ∨ d.site = .pre true ∨ d.site = .tiles true) → d.v.qp = i32 0)

/-- The block part of `LFits`. -/
@[expose] def LBlk (p : Params) (L : Launch) (g : Nat) (d : D) (ns nv nc : Nat) : Prop :=
  32 * nc + pktSh d.site ≤ ns ∧ Fits p L g (toE d) (ns - 32 * nc - pktSh d.site) nv ∧
    d.v.su = setup p L g (vRef p L g) ∧ Rounds d.site d.v nc ∧
    (bc d.site ≠ some .prime → d.v.r56 = addi d.v.su.r28 (-2)) ∧
    d.v.ukw = Mma.ukv p (chosen1 p (g / L.block))

theorem lfits_off {d : D} {ns nv nc : Nat} (h0 : d.site ≠ .setmax)
    (h1 : (bc d.site).isSome = false) : LFits p L g d ns nv nc ↔ LOff p L g d ns nv nc := by
  simp only [LFits, LOff, h0, h1, ↓reduceIte, Bool.false_eq_true]

theorem lfits_blk {d : D} {ns nv nc : Nat} (h1 : (bc d.site).isSome = true) :
    LFits p L g d ns nv nc ↔ LBlk p L g d ns nv nc := by
  have h0 : d.site ≠ .setmax := fun h => by rw [h] at h1; simp [bc] at h1
  simp only [LFits, LBlk, h0, h1, ↓reduceIte]

/-- What the reference says a loader event returns: the output warp's reference at a scan site
(at the shifted count in the second pass), the launch's used-K length at its read. -/
@[expose]
def LExpect (p : Params) (L : Launch) (g : Nat) (d : D) (ns nc : Nat) (e : Event) : Prop :=
  match d.site, e.kind with
  | .uk, .rd _ bs => rebuild 3 bs = .ok (.bits 32 (Mma.ukv p (Loader.chosen d.v.sc)))
  | _, _ => Expect p L g (toE d) (ns - 32 * nc) e

/-- **The output warp's step at a scan site keeps its reference values.** -/
theorem efits_scan {d : D} {c : Epilogue.D} {e : Event} {n nv : Nat}
    (hs : ScanSite d.site) (hF : Fits p L g (toE d) n nv) (hE : Expect p L g (toE d) n e)
    (hev : Ev p L g w d e) (hn : (Epilogue.code p L g).next (toE d) e = some (some c)) :
    Fits p L g c (n + sh e) (nv + vt e) := by
  obtain ⟨h1, h2, -⟩ := ev_counts hev
  rw [h1, h2]
  rcases d with ⟨site, v, k⟩
  cases site <;> simp only [ScanSite] at hs <;>
    simp only [shAt, vtAt, Nat.add_zero]
  case word k => exact fits_next_word rfl hF hE hn
  case down k => exact fits_next_down rfl hF hE hn
  case up k j => exact fits_next_up rfl hF hE hn
  case total k => exact fits_next_total rfl hF hE hn
  case vote l => exact fits_next_vote rfl hF hE hn
  case pre l => exact fits_next_pre rfl hF hE hn
  case q0 =>
    refine fits_next_write ?_ (by simp [toE, siteE]) hF hE hn
    simp only [Fits, toE, siteE] at hF
    exact hF
  case q1 =>
    refine fits_next_write ?_ (by simp [toE, siteE]) hF hE hn
    simp only [Fits, toE, siteE] at hF
    obtain ⟨R, bal, h, -⟩ := hF
    exact ⟨R, bal, h⟩

/-- **The loader successor of a scan site**: off the blocks, in the same pass, the request's
coordinates kept, the Q parity reset kept. -/
theorem scan_succ {d d' : D} {e : Event} (hs : ScanSite d.site)
    (hn : succ p L g w d e = some (some d')) :
    d'.site ≠ .setmax ∧ (bc d'.site).isSome = false ∧ lateS d' = lateS d ∧
      d'.v.co = d.v.co ∧
      ((d'.site = .q0 ∨ d'.site = .q1 ∨ d'.site = .uk) → (d.site = .q0 ∨ d.site = .q1) ∧
        coords p L g d'.v.sc = coords p L g d.v.sc) ∧
      (((d.site = .vote true ∨ d.site = .pre true ∨ d.site = .tiles true) → d.v.qp = i32 0) →
        (d'.site = .vote true ∨ d'.site = .pre true ∨ d'.site = .tiles true) →
          d'.v.qp = i32 0) := by
  rcases d with ⟨s, v, kk⟩
  obtain ⟨pc, kind⟩ := e
  cases s <;> simp only [ScanSite] at hs
  all_goals (cases kind <;> simp only [succ, reduceCtorEq] at hn)
  all_goals (try (split at hn))
  all_goals (try simp only [word32] at hn)
  all_goals (try (split at hn))
  all_goals simp only [Option.some.injEq, reduceCtorEq] at hn
  all_goals (try subst hn)
  all_goals simp only [scAt, D.mk', afterTotal, loopHead, scanExit, D.ite]
  all_goals (repeat' split)
  all_goals simp_all [lateS, bc, Epilogue.Scan.late, loopOf, scanLate, coords, i32_1_ne]


theorem lexp_off {d : D} {ns nc : Nat} {e : Event} (hs : d.site ≠ .uk)
    (h : LExpect p L g d ns nc e) : Expect p L g (toE d) (ns - 32 * nc) e := by
  rcases d with ⟨site, v, k⟩
  obtain ⟨pc, kind⟩ := e
  cases site <;> first | exact absurd rfl hs | (cases kind <;> exact h)

theorem scan_not_blk {s : Site} (hs : ScanSite s) : s ≠ .setmax ∧ (bc s).isSome = false ∧
    s ≠ .uk := by
  cases s <;> simp_all [ScanSite, bc]

theorem code_next (d : Epilogue.D) (e : Event) :
    (Epilogue.code p L g).next d e = Epilogue.succ p L g d e := rfl

/-- **A scan step keeps the reference values.** -/
theorem lfits_scan (hcta : ctaW L g = Epilogue.ctaW L g) {d d' : D} {e : Event}
    {ns nv nc : Nat} (hs : ScanSite d.site) (hF : LFits p L g d ns nv nc)
    (hE : LExpect p L g d ns nc e) (hev : Ev p L g w d e)
    (hn : succ p L g w d e = some (some d')) :
    LFits p L g d' (ns + sh e) (nv + vt e) (nc + cm e) := by
  obtain ⟨h0, hb, hu⟩ := scan_not_blk hs
  obtain ⟨hc1, hc2, hc3⟩ := ev_counts hev
  have hcm : cm e = 0 := by
    rw [hc3]; rcases d with ⟨site, v, k⟩; cases site <;> simp_all [ScanSite, cmAt]
  rw [hcm, Nat.add_zero]
  obtain ⟨f1, f2, f3, f4, f5⟩ := (lfits_off h0 hb).mp hF
  obtain ⟨n0, n1, n2, n3, n4, n5⟩ := scan_succ hs hn
  have hcomm := succ_comm (p := p) (w := w) hcta (e := e) hs
  rw [hn] at hcomm
  have hC := efits_scan hs f2 (lexp_off hu hE) hev hcomm
  refine (lfits_off n0 n1).mpr ⟨by omega, ?_, by rw [n2]; exact f3, fun h => ?_, fun h => ?_⟩
  · rw [show ns + sh e - 32 * nc = ns - 32 * nc + sh e by omega]; exact hC
  · obtain ⟨h1, h2⟩ := n4 h
    rw [n3, h2]; exact f4 (by rcases h1 with h1 | h1 <;> simp [h1])
  · exact n5 f5 h


/-- **The first pass's choice of a tile keeps the reference values.** -/
theorem lfits_tiles {d d' : D} {e : Event} {ns nv nc : Nat} (hs : d.site = .tiles false)
    (hF : LFits p L g d ns nv nc) (hE : LExpect p L g d ns nc e)
    (hn : succ p L g w d e = some (some d')) :
    LFits p L g d' (ns + sh e) (nv + vt e) (nc + cm e) := by
  rcases d with ⟨site, v, k⟩
  simp only at hs; subst hs
  obtain ⟨-, hFit, hnc, -, -⟩ := (lfits_off (by simp) (by simp [bc])).mp hF
  simp only [lateS, Bool.false_eq_true, ↓reduceIte] at hnc
  subst hnc
  have hE' := lexp_off (by simp) hE
  simp only [Nat.mul_zero, Nat.sub_zero] at hFit hE'
  obtain ⟨pc, kind⟩ := e
  cases kind <;> simp only [succ, reduceCtorEq] at hn
  rename_i md a b c rv ok
  cases rv <;> (try (simp at hn; done))
  rename_i n x
  by_cases h32 : n = 32
  · subst h32
    simp only [↓reduceIte, Option.map_eq_some_iff, Option.some.injEq, exists_eq_right] at hn
    have hT := fits_tilesD (p := p) (L := L) (g := g) (d := toE ⟨.tiles false, v, k⟩) (x := x)
      rfl hFit fun R n0 v0 hP hEnd => by
        have := hE' R n0 v0 hP hEnd
        simp only [Value.bits.injEq, true_and] at this
        rw [this]; rfl
    have hsh : sh ⟨pc, .shfl md a b c (.bits 32 x) ok⟩ = 1 := rfl
    have hvt : vt ⟨pc, .shfl md a b c (.bits 32 x) ok⟩ = 0 := rfl
    have hcm : cm ⟨pc, .shfl md a b c (.bits 32 x) ok⟩ = 0 := rfl
    rw [hsh, hvt, hcm]
    simp only [afterTiles] at hn
    split at hn
    · split at hn
      · simp only [Option.some.injEq] at hn
        subst hn
        simp only [D.ite]
        split <;> rename_i hch
        · refine (lfits_off (by simp) (by simp [bc])).mpr ⟨by omega, ?_, by simp [lateS], ?_,
            by simp⟩
          · simp only [Nat.mul_zero, Nat.sub_zero, Nat.add_zero]
            convert hT using 1
            have hch' : scmp .lt .s (Epilogue.chosen { toE ⟨.tiles false, v, k⟩ with nt := x })
                (Epilogue.paramW p.batch) = true := hch
            simp only [tilesD, hch', ↓reduceIte]
            rfl
          · intro _; rfl
        · refine (lfits_off (by simp) (by simp [bc])).mpr ⟨by omega, ?_,
            by simp [lateS, i32_1_ne], by simp, by simp⟩
          simp only [Nat.mul_zero, Nat.sub_zero, Nat.add_zero]
          convert hT using 1
          have hch' : scmp .lt .s (Epilogue.chosen { toE ⟨.tiles false, v, k⟩ with nt := x })
              (Epilogue.paramW p.batch) = false := by
            cases h : scmp .lt .s (chosen { v.sc with nt := x }) (paramW p.batch)
            · exact h
            · exact absurd h hch
          simp only [tilesD, hch', Bool.false_eq_true, ↓reduceIte]
          simp only [toE, siteE, dec_i32_1]
      · cases hn
    · cases hn
  · simp [h32] at hn


/-- **The second pass's tile count leads to the drain** with the output warp's return values. -/
theorem lfits_tiles2 {d d' : D} {e : Event} {ns nv nc : Nat} (hs : d.site = .tiles true)
    (hF : LFits p L g d ns nv nc) (hE : LExpect p L g d ns nc e)
    (hn : succ p L g w d e = some (some d')) :
    LFits p L g d' (ns + sh e) (nv + vt e) (nc + cm e) := by
  rcases d with ⟨site, v, k⟩
  simp only at hs; subst hs
  obtain ⟨h0, hFit, hnc, -, hq⟩ := (lfits_off (by simp) (by simp [bc])).mp hF
  have hq0 : v.qp = i32 0 := hq (by simp)
  simp only [lateS, ↓reduceIte] at hnc
  have hE' := lexp_off (by simp) hE
  obtain ⟨pc, kind⟩ := e
  cases kind <;> simp only [succ, reduceCtorEq] at hn
  rename_i md a b c rv ok
  cases rv <;> (try (simp at hn; done))
  rename_i n x
  by_cases h32 : n = 32
  · subst h32
    simp only [↓reduceIte, Option.some.injEq] at hn
    subst hn
    have hsh : sh ⟨pc, .shfl md a b c (.bits 32 x) ok⟩ = 1 := rfl
    have hvt : vt ⟨pc, .shfl md a b c (.bits 32 x) ok⟩ = 0 := rfl
    have hcm : cm ⟨pc, .shfl md a b c (.bits 32 x) ok⟩ = 0 := rfl
    rw [hsh, hvt, hcm]
    have hT := fits_next_tiles (p := p) (L := L) (g := g) (late := true)
      (d := toE ⟨.tiles true, v, k⟩) (d' := toE (scAt ⟨.tiles true, v, k⟩ (.dw 0) fun c => c))
      (by simp [toE, siteE]) hFit hE' (by
        rw [code_next]
        simp [Epilogue.succ, toE, siteE, hq0])
    refine (lfits_off (by simp) (by simp [bc])).mpr ⟨by omega, ?_,
      by simp [lateS, hq0, hnc], by simp, by simp⟩
    rw [show ns + 1 - 32 * (nc + 0) = ns - 32 * nc + 1 by omega, Nat.add_zero]
    exact hT
  · simp [h32] at hn

/-- **The `setmaxnreg` leads to the scan's first round** with the output warp's first values. -/
theorem lfits_setmax {d d' : D} {e : Event} {ns nv nc : Nat} (hs : d.site = .setmax)
    (hF : LFits p L g d ns nv nc) (hev : Ev p L g w d e)
    (hn : succ p L g w d e = some (some d')) :
    LFits p L g d' (ns + sh e) (nv + vt e) (nc + cm e) := by
  rcases d with ⟨site, v, k⟩
  simp only at hs; subst hs
  simp only [LFits, ↓reduceIte] at hF
  obtain ⟨rfl, rfl, rfl⟩ := hF
  obtain ⟨hc1, hc2, hc3⟩ := ev_counts hev
  rw [hc1, hc2, hc3]
  simp only [shAt, vtAt, cmAt, Nat.add_zero]
  simp only [succ, Option.some.injEq] at hn
  subst hn
  have h0 := fits_next_start (p := p) (L := L) (g := g) (d := toE ⟨.setmax, v, k⟩)
    (e := ⟨0, .exit⟩) (ns := 3) (nv := 0) (by simp [toE, siteE])
    (by simp [Fits, toE, siteE]) (d' := toE (passStart p L g false ⟨.setmax, v, k⟩)) (by
      rw [code_next]
      simp only [Epilogue.succ, toE, siteE, passStart, Bool.false_eq_true, ↓reduceIte, D.ite]
      split <;> rfl)
  unfold passStart at h0 ⊢
  simp only [Bool.false_eq_true, ↓reduceIte, D.ite] at h0 ⊢
  split <;> rename_i hb <;> simp only [hb, ↓reduceIte] at h0 <;>
    exact (lfits_off (by simp) (by simp [bc])).mpr ⟨by omega,
      by simpa using h0, by simp [lateS, Epilogue.Scan.late], by simp, by simp⟩

/-- The drain's sites. -/
@[expose] def drainS : Site → Prop
  | .dw _ | .dq | .de | .da | .exit => True
  | _ => False

theorem lfits_drain_congr {s s' : Site} {v : V} {k k' : Fin 2} {ns nv nc : Nat}
    (hs : drainS s) (hs' : drainS s') (h : LFits p L g ⟨s, v, k⟩ ns nv nc) :
    LFits p L g ⟨s', v, k'⟩ ns nv nc := by
  have hd : ∀ {s : Site} {kk : Fin 2}, drainS s → s ≠ .setmax ∧ (bc s).isSome = false ∧
      (∀ l, siteE l s = .exit l) ∧ lateS ⟨s, v, kk⟩ = decide (v.qp = i32 0) ∧
      ¬ (s = .q0 ∨ s = .q1 ∨ s = .uk) ∧ ¬ (s = .vote true ∨ s = .pre true ∨ s = .tiles true) := by
    intro s hs
    cases s <;> simp_all [drainS, bc, siteE, lateS]
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hd (kk := k) hs
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hd (kk := k') hs'
  obtain ⟨h0, hFit, hnc, -, -⟩ := (lfits_off a1 a2).mp h
  refine (lfits_off b1 b2).mpr ⟨h0, ?_, ?_, fun h => absurd h b5, fun h => absurd h b6⟩
  · have : toE ⟨s', v, k'⟩ = toE ⟨s, v, k⟩ := by simp only [toE, a3, b3]
    rw [this]; exact hFit
  · rw [hnc]
    have : lateS ⟨s', v, k'⟩ = lateS ⟨s, v, k⟩ := by
      rw [a4, b4]
    rw [this]

/-- **The drain's steps keep the reference values** (no shuffle, ballot or commit). -/
theorem lfits_drain {d d' : D} {e : Event} {ns nv nc : Nat} (hs : drainS d.site)
    (hF : LFits p L g d ns nv nc) (hev : Ev p L g w d e)
    (hn : succ p L g w d e = some (some d')) :
    LFits p L g d' (ns + sh e) (nv + vt e) (nc + cm e) := by
  obtain ⟨hc1, hc2, hc3⟩ := ev_counts hev
  rw [hc1, hc2, hc3]
  rcases d with ⟨site, v, k⟩
  cases site <;> simp only [drainS] at hs <;> simp only [shAt, vtAt, cmAt, Nat.add_zero]
  all_goals obtain ⟨h0, hFit, hnc, -, -⟩ := (lfits_off (by simp) (by simp [bc])).mp hF
  all_goals obtain ⟨pc, kind⟩ := e
  all_goals simp only [succ, dwNext, toExit, D.ite, D.mk'] at hn
  all_goals (repeat' split at hn)
  all_goals simp only [Option.some.injEq, reduceCtorEq] at hn
  all_goals (try subst hn)
  all_goals first
    | exact hF
    | exact lfits_drain_congr (by simp [drainS]) (by simp [drainS]) hF


theorem lcoords_congr {a b : SchedD} (h1 : a.cur = b.cur) (h2 : a.tot = b.tot)
    (h3 : a.pv = b.pv) (h4 : a.nt = b.nt) : coords p L g a = coords p L g b := by
  simp only [coords, h1, h2, h3, h4]

theorem setup_congr {v1 v2 : V} (hb : v1.sc.bal = v2.sc.bal) (hgx : v1.sc.gx = v2.sc.gx)
    (h0 : v1.sc.c0 = v2.sc.c0) (h1 : v1.sc.c1 = v2.sc.c1) (hco : v1.co = v2.co)
    (hu : v1.ukw = v2.ukw) : setup p L g v1 = setup p L g v2 := by
  simp only [setup, chosen, hb, hgx, h0, h1, hco, hu]

/-- **At the chosen request the loader's words are the reference ones**: the tile's setup from
the used-K length is the reference tile's. -/
theorem setup_ref {m : Mem0} (hp : Pre p L m) {d : D} {ns nv : Nat}
    (hF : Fits p L g (toE d) ns nv) (hs : siteE (decide (d.v.qp = i32 0)) d.site = .ready 0)
    (hco : d.v.co = coords p L g d.v.sc) :
    setup p L g { d.v with ukw := Mma.ukv p (chosen d.v.sc) } = setup p L g (vRef p L g) ∧
      chosen d.v.sc = chosen1 p (g / L.block) := by
  have hF' := hF
  simp only [Fits, toE, hs] at hF'
  obtain ⟨R, bal, ⟨⟨hPk, htot, hgx, hcur, hbal, hpv, hnt⟩, -, -⟩, hc0, hc1⟩ := hF'
  obtain ⟨rfl, rfl, -⟩ := picked_eq hp hPk
  have hch : chosen d.v.sc = chosen1 p (g / L.block) := by
    simp only [chosen, chosen1, chosenV, bal1, endR1]
    rw [show d.v.sc.bal = _ from hbal, show d.v.sc.gx = _ from hgx]
  refine ⟨setup_congr ?_ ?_ ?_ ?_ ?_ ?_, hch⟩
  · exact hbal
  · exact hgx
  · show d.v.sc.c0 = qv p (chosen1 p (g / L.block))
    rw [← hch]; exact hc0
  · show d.v.sc.c1 = qv p (addi (chosen1 p (g / L.block)) 1)
    rw [← hch]; exact hc1
  · show d.v.co = coords p L g (schedRef p (g / L.block))
    rw [hco]
    exact lcoords_congr hcur htot hpv hnt
  · show Mma.ukv p (chosen d.v.sc) = Mma.ukv p (chosen1 p (g / L.block))
    rw [hch]

theorem siteE_blk {s : Site} (l : Bool) (h : (bc s).isSome = true) : siteE l s = .ready 0 := by
  cases s <;> simp_all [bc, siteE]

theorem toE_blk {d d' : D} (h : (bc d.site).isSome = true) (h' : (bc d'.site).isSome = true)
    (hsc : d'.v.sc = d.v.sc) : toE d' = toE d := by
  simp only [toE, siteE_blk _ h, siteE_blk _ h', hsc]

theorem toE_ready {d d' : D} (h : (bc d'.site).isSome = true)
    (h' : ∀ l, siteE l d.site = .ready 0) (hsc : d'.v.sc = d.v.sc) : toE d' = toE d := by
  simp only [toE, siteE_blk _ h, h', hsc]

theorem setup_r31 (v : V) : (setup p L g v).r31 = addi (setup p L g v).r28 (-1) := by
  simp only [setup]

/-- **The used-K read starts the first block** with the reference tile's setup. -/
theorem lfits_uk {m : Mem0} (hp : Pre p L m) {d d' : D} {e : Event} {ns nv nc : Nat}
    (hs : d.site = .uk) (hF : LFits p L g d ns nv nc) (hE : LExpect p L g d ns nc e)
    (hev : Ev p L g w d e) (hn : succ p L g w d e = some (some d')) :
    LFits p L g d' (ns + sh e) (nv + vt e) (nc + cm e) := by
  rcases d with ⟨site, v, k⟩
  simp only at hs; subst hs
  obtain ⟨-, hFit, hnc, hco, -⟩ := (lfits_off (by simp) (by simp [bc])).mp hF
  simp only [lateS, Bool.false_eq_true, ↓reduceIte] at hnc
  subst hnc
  have hco' := hco (by simp)
  simp only [Nat.mul_zero, Nat.sub_zero] at hFit
  obtain ⟨hsu, hch⟩ := setup_ref hp hFit (by simp [siteE]) hco'
  obtain ⟨pc, kind⟩ := e
  obtain ⟨hc1, hc2, hc3⟩ := ev_counts hev
  rw [hc1, hc2, hc3]
  simp only [shAt, vtAt, cmAt, Nat.add_zero]
  cases kind <;> simp only [succ, reduceCtorEq] at hn
  rename_i a bs
  simp only [LExpect] at hE
  rw [hE] at hn
  simp only [word32, Option.some.injEq] at hn
  subst hn
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := pgEnter_props (p := p) (L := L) (g := g)
    (D.mk' .uk (withSetup p L g { v with ukw := Mma.ukv p (chosen v.sc) })) .prime 0
  have hb : (bc (pgEnter p L g (D.mk' .uk (withSetup p L g
      { v with ukw := Mma.ukv p (chosen v.sc) })) .prime 0).site).isSome = true := by
    rw [p4]; rfl
  refine (lfits_blk hb).mpr ⟨by rw [p6]; omega, ?_, ?_, ⟨?_, ?_⟩, fun h => absurd p4 (by
    rw [p4] at h ⊢; simp [bc] at h), ?_⟩
  · rw [toE_ready (d := ⟨.uk, v, k⟩) hb (fun _ => rfl) p1, p6]
    simpa using hFit
  · rw [p2]; exact hsu
  · rw [p2]; exact setup_r31 _
  · rw [p4, p5]; simp only [RoundsB, bc]
  · rw [p8]; show Mma.ukv p (chosen v.sc) = _; rw [hch]


/-- The rounds conjuncts carry over a step that keeps the block, the round and the setup. -/
theorem roundsB_step {o : Option Blk} {ib nc c : Nat} {v v' : V} (hr : v'.rnd = v.rnd)
    (hu : v'.su = v.su) (h : RoundsB o ib v nc) : RoundsB o (ib + c) v' (nc + c) := by
  unfold RoundsB at h ⊢
  rw [hr, hu]
  split at h
  · omega
  · obtain ⟨r, h1, h2, h3, h4⟩ := h; exact ⟨r, h1, h2, h3, by omega⟩
  · obtain ⟨r, h1, h2, h3, h4⟩ := h; exact ⟨r, h1, h2, h3, by omega⟩
  · exact ⟨h.1, h.2.1, by omega⟩
  · trivial

/-- **A step inside a block keeps the reference values.** -/
theorem lfits_inblk {d d' : D} {e : Event} {ns nv nc : Nat} (hb : (bc d.site).isSome = true)
    (hx : blkEnd d.site = false) (hF : LFits p L g d ns nv nc) (hev : Ev p L g w d e)
    (hn : succ p L g w d e = some (some d')) :
    LFits p L g d' (ns + sh e) (nv + vt e) (nc + cm e) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := blk_step hb hx hn
  obtain ⟨c1, c2, c3⟩ := ev_counts hev
  obtain ⟨f1, f2, f3, ⟨r1, r2⟩, f5, f6⟩ := (lfits_blk hb).mp hF
  have hb' : (bc d'.site).isSome = true := by rw [h4]; exact hb
  rw [c1, c2, c3, h7, Nat.add_zero]
  refine (lfits_blk hb').mpr ⟨by omega, ?_, by rw [h2]; exact f3, ⟨by rw [h2]; exact r1, ?_⟩,
    fun h => by rw [h8, h2]; exact f5 (by rw [← h4]; exact h), by rw [h9]; exact f6⟩
  · rw [toE_blk hb hb' h1, show ns + shAt d.site - 32 * (nc + cmAt d.site) - pktSh d'.site =
      ns - 32 * nc - pktSh d.site by omega]
    exact f2
  · rw [h4, h6]; exact roundsB_step h3 h2 r2

/-- **The reference values after the end of a block**: in the next block, or at the start of the
second pass with all the tile's packets. -/
theorem lfits_after {d d' : D} {ns nv nc : Nat} (hb : (bc d.site).isSome = true)
    (h0 : pktSh d.site = 0) (hF : LFits p L g d ns nv nc) (hA : AfterBlk p L g d d' nc) :
    LFits p L g d' ns nv nc := by
  obtain ⟨f1, f2, f3, -, -, f6⟩ := (lfits_blk hb).mp hF
  rw [h0, Nat.add_zero] at f1
  rw [h0, Nat.sub_zero] at f2
  rcases hA with ⟨a1, a2, a3, a4, a5, a6, a7⟩ | ⟨s, v', rfl, a1, a2⟩
  · refine (lfits_blk a3).mpr ⟨by omega, ?_, by rw [a2]; exact f3, a4, fun _ => a6,
      by rw [a7]; exact f6⟩
    rw [toE_blk hb a3 a1, a5, Nat.sub_zero]; exact f2
  · have hC : ∃ R bal, ChosenVals p (g / L.block) R bal (toE d) (ns - 32 * nc) nv := by
      have := f2
      simp only [Fits, toE, siteE_blk _ hb] at this
      obtain ⟨R, bal, hC, -⟩ := this
      exact ⟨R, bal, hC⟩
    obtain ⟨R, bal, hC⟩ := hC
    have hP2 := fits_pass2 (p := p) (L := L) (g := g) hC
    have hpk : nc = ldPk p L g := by
      rw [a2, f3]
      have h28 := r28_gt p L g (vRef p L g)
      rw [pkts_eq h28]
      rfl
    unfold passStart
    simp only [↓reduceIte, D.ite]
    split <;> rename_i hc
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (show scmp .gt .s (Epilogue.laneW L g)
        (Epilogue.paramW p.batch) = true from hc))] at hP2
      refine (lfits_off (by simp) (by simp [bc])).mpr ⟨by omega, ?_, by simp [lateS, hpk,
        Epilogue.Scan.late], by simp, by simp⟩
      convert hP2 using 1
      simp only [toE, siteE, a1]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (show ¬ scmp .gt .s (Epilogue.laneW L g)
        (Epilogue.paramW p.batch) = true from hc))] at hP2
      refine (lfits_off (by simp) (by simp [bc])).mpr ⟨by omega, ?_, by simp [lateS, hpk,
        Epilogue.Scan.late], by simp, by simp⟩
      convert hP2 using 1
      simp only [toE, siteE, a1]


theorem six_ne : ((6 : Fin 7).val = 3) = False := by decide

theorem groupEnd_6 (d : D) (h : 6 < 7) : groupEnd p L g d ⟨6, h⟩ = afterTail p L g d := rfl

/-- **The end of a block keeps the reference values.** -/
theorem lfits_end {d d' : D} {e : Event} {ns nv nc : Nat} (hb : (bc d.site).isSome = true)
    (hx : blkEnd d.site = true) (hF : LFits p L g d ns nv nc) (hev : Ev p L g w d e)
    (hn : succ p L g w d e = some (some d')) :
    LFits p L g d' (ns + sh e) (nv + vt e) (nc + cm e) := by
  obtain ⟨-, -, -, ⟨r1, r2⟩, q56, -⟩ := (lfits_blk hb).mp hF
  obtain ⟨c1, c2, c3⟩ := ev_counts hev
  rw [c1, c2, c3]
  rcases d with ⟨s, v, kk⟩
  cases s <;> simp only [blkEnd, decide_eq_true_eq, Bool.false_eq_true] at hx
  case arrive per b =>
    subst hx
    simp only [shAt, vtAt, cmAt, Nat.add_zero]
    simp only [succ, afterArrive, Option.some.injEq] at hn
    subst hn
    refine lfits_after hb rfl hF ?_
    cases per
    · exact after_prime r1 (by simpa [RoundsB, bc, inBlk] using r2)
    · simp only [RoundsB, bc, inBlk] at r2
      obtain ⟨r, h1, h2, h3, h4⟩ := r2
      exact warm_end r1 (q56 (by simp [bc])) h1 h2 h3 h4
    · simp only [RoundsB, bc, inBlk] at r2
      obtain ⟨r, h1, h2, h3, h4⟩ := r2
      exact steady_end r1 (q56 (by simp [bc])) h1 h2 h3 h4
  case te t i =>
    obtain ⟨ht, hi⟩ := hx
    have : t = 6 := Fin.ext ht
    subst this
    have : i = 2 := Fin.ext hi
    subst this
    simp only [shAt, vtAt, cmAt, Nat.add_zero]
    obtain ⟨pc, kind⟩ := e
    cases kind <;> simp only [succ, reduceCtorEq] at hn
    simp only [Option.some.injEq] at hn
    split at hn
    · simp only [teElected, six_ne, ↓reduceIte] at hn
      subst hn
      obtain ⟨f1, f2, f3, -, -, f6⟩ := (lfits_blk hb).mp hF
      refine (lfits_blk (by rfl)).mpr ⟨f1, ?_, f3, ⟨r1, ?_⟩, fun _ => q56 (by simp [bc]), f6⟩
      · have := toE_blk (d := ⟨.te 6 2, v, kk⟩) (d' := D.mk' (.tc 6 1) v) hb rfl rfl
        rw [this]; exact f2
      · simpa [RoundsB, bc, inBlk] using r2
    · simp only [teNext] at hn
      subst hn
      refine lfits_after hb rfl hF ?_
      simp [RoundsB, bc, inBlk] at r2
      simp only [six_ne, ↓reduceIte]
      exact after_tail r1 (q56 (by simp [bc])) (by rw [r2.2.2, w0_of r2.2.1])
  case tc t c =>
    obtain ⟨ht, hc⟩ := hx
    have : t = 6 := Fin.ext ht
    subst this
    have : c = 1 := Fin.ext hc
    subst this
    simp only [shAt, vtAt, cmAt, Nat.add_zero]
    simp only [succ, Option.some.injEq, Fin.isValue, Fin.val_one, one_ne_zero,
      ↓reduceIte] at hn
    subst hn
    refine lfits_after hb rfl hF ?_
    simp [RoundsB, bc, inBlk] at r2
    exact after_tail r1 (q56 (by simp [bc])) (by rw [r2.2.2, w0_of r2.2.1])


/-- **Every step of a loader lane on an event that returns what the reference says keeps the
reference values**, with the shuffle, ballot and commit it adds. -/
theorem lfits_next {m : Mem0} (hp : Pre p L m) (hcta : ctaW L g = Epilogue.ctaW L g)
    {d d' : D} {e : Event} {ns nv nc : Nat} (hF : LFits p L g d ns nv nc)
    (hE : LExpect p L g d ns nc e) (hev : Ev p L g w d e)
    (hn : succ p L g w d e = some (some d')) :
    LFits p L g d' (ns + sh e) (nv + vt e) (nc + cm e) := by
  by_cases hs : ScanSite d.site
  · exact lfits_scan hcta hs hF hE hev hn
  by_cases ht : d.site = .tiles false
  · exact lfits_tiles ht hF hE hn
  by_cases ht2 : d.site = .tiles true
  · exact lfits_tiles2 ht2 hF hE hn
  by_cases hu : d.site = .uk
  · exact lfits_uk hp hu hF hE hev hn
  by_cases hm : d.site = .setmax
  · exact lfits_setmax hm hF hev hn
  cases hb : (bc d.site).isSome
  · refine lfits_drain ?_ hF hev hn
    rcases d with ⟨site, v, k⟩
    cases site <;> simp_all [ScanSite, bc, drainS]
  · cases hx : blkEnd d.site
    · exact lfits_inblk hb hx hF hev hn
    · exact lfits_end hb hx hF hev hn

end LFits

/-! ## What the scan's events return -/

section Expect
open PTX.Kernels.TmlFa4Fwd.Proof.Loader

theorem trunc64_trunc64 (y : BitVec 64) : truncBits 64 (truncBits 64 y) = truncBits 64 y := by
  apply BitVec.eq_of_toNat_eq; simp [truncBits]

theorem add_ofInt0 (y : BitVec 64) : y + BitVec.ofInt 64 0 = y := by simp

/-- **The output-warp event table at the loader's scan sites.** -/
theorem evE_of (hcta : ctaW L g = Epilogue.ctaW L g) {d : D} {e : Event}
    (hev : Ev p L g w d e) (hs : ScanSite d.site ∨ d.site = .tiles false ∨ d.site = .tiles true) :
    Epilogue.Ev p L g (toE d) e := by
  rcases d with ⟨site, v, k⟩
  obtain ⟨pc, kind⟩ := e
  cases site <;> simp only [ScanSite, Site.tiles.injEq, reduceCtorEq, or_false, false_or]
    at hs
  case word sk =>
    cases sk <;> simp only [Ev] at hev <;>
      simp only [Epilogue.Ev, toE, siteE, Epilogue.rdAddr, add_ofInt0] <;> exact hev
  case q0 =>
    simp only [Ev] at hev
    simp only [Epilogue.Ev, toE, siteE, Epilogue.rdAddr, add_ofInt0, Epilogue.vbits,
      trunc64_trunc64]
    exact hev
  case q1 =>
    simp only [Ev] at hev
    simp only [Epilogue.Ev, toE, siteE, Epilogue.rdAddr, Epilogue.vbits, trunc64_trunc64]
    exact hev
  case down sk => simp only [Ev] at hev; simp only [Epilogue.Ev, toE, siteE]; exact hev
  case up sk j => simp only [Ev] at hev; simp only [Epilogue.Ev, toE, siteE]; exact hev
  case total sk => simp only [Ev] at hev; simp only [Epilogue.Ev, toE, siteE]; exact hev
  case vote l =>
    simp only [Ev] at hev
    simp only [Epilogue.Ev, toE, siteE]
    obtain ⟨b, hb⟩ := hev
    refine ⟨b, ?_⟩
    rw [hb]
    simp only [votePred, Epilogue.votePred, hcta]
  case pre l =>
    simp only [Ev] at hev
    simp only [Epilogue.Ev, toE, siteE, truncBits_addi]
    exact hev
  case tiles l =>
    simp only [Ev] at hev
    simp only [Epilogue.Ev, toE, siteE, truncBits_popc]
    exact hev


/-- The pass of an output-warp scan site. -/
@[expose] def lateE : Epilogue.Site → Bool
  | .word k | .down k | .up k _ | .total k => k.late
  | .vote l | .pre l | .tiles l => l
  | _ => false

/-- **The loader collective at a pass position**: after the first pass the tile's packets'
shuffles. -/
theorem lcoll_pass {m : Mem0} (hp : Pre p L m) {X : Execution} {n0 v0 o nc : Nat}
    {late : Bool} (hP : PassStart p (g / L.block) late n0 v0)
    (hnc : nc = if late then ldPk p L g else 0) {h : Nat} (hc : h / L.block = g / L.block)
    (ho : o < passLen p (g / L.block) late) :
    n0 + v0 + o + 32 * nc < ldTotal p L h ∧
      ldColl p L X h (n0 + v0 + o + 32 * nc) = passColl p (g / L.block) late (laneOf L h) o := by
  obtain ⟨h1, h2⟩ := passStart_pos hp hP
  have hk : ldPk p L h = ldPk p L g := ldPk_cta hc
  cases late
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1 hnc
    subst hnc
    refine ⟨by unfold ldTotal; rw [hc]; omega, ?_⟩
    have e1 : ¬ (n0 + v0 + o + 32 * 0 < 3) := by omega
    have e2 : n0 + v0 + o + 32 * 0 < 3 + passLen p (g / L.block) false := by omega
    simp only [ldColl, hc, e1, e2, ↓reduceIte]
    rw [show n0 + v0 + o + 32 * 0 - 3 = o by omega]
  · simp only [↓reduceIte] at h1 hnc
    rw [hnc]
    have hpk := h2 rfl
    refine ⟨by unfold ldTotal; rw [hc, hpk, hk]; simp only [↓reduceIte]; omega, ?_⟩
    have e1 : ¬ (n0 + v0 + o + 32 * ldPk p L g < 3) := by omega
    have e2 : ¬ (n0 + v0 + o + 32 * ldPk p L g < 3 + passLen p (g / L.block) false) := by omega
    have e3 : ¬ (n0 + v0 + o + 32 * ldPk p L g - (3 + passLen p (g / L.block) false) <
        32 * ldPk p L g) := by omega
    simp only [ldColl, hc, hk, e1, e2, e3, ↓reduceIte]
    rw [show n0 + v0 + o + 32 * ldPk p L g - (3 + passLen p (g / L.block) false) -
      32 * ldPk p L g = o by omega]

/-- The loader collectives of a scan round's steps. -/
theorem lcolls_round {m : Mem0} (hp : Pre p L m) {X : Execution} {n0 v0 r j nc : Nat}
    {late : Bool} (hP : PassStart p (g / L.block) late n0 v0)
    (hR : Reached p (g / L.block) late r) (hnc : nc = if late then ldPk p L g else 0)
    (hj : j < 7) :
    ∀ h, h / L.block = g / L.block → n0 + v0 + (7 * r + j) + 32 * nc < ldTotal p L h ∧
      ldColl p L X h (n0 + v0 + (7 * r + j) + 32 * nc) = roundColl p late r j (laneOf L h) := by
  intro h hc
  obtain ⟨h1, h2⟩ := passColl_round (l := laneOf L h) hp hR hj
  obtain ⟨h3, h4⟩ := lcoll_pass (X := X) hp hP hnc hc h1
  exact ⟨h3, h4.trans h2⟩

section EExpect
variable {m : Mem0} {X : Execution} {S : CollSched L} {b0 : Bool} {ns nv : Nat}
open _root_.PTX.Kernels.TmlFa4Fwd.Proof.Epilogue in
theorem eexpect (hp : Pre p L m) (hI : InputWords p X)
    (hS : Follows L S (.loader b0) (ldColl p L X) (ldTotal p L))
    (hg : g < L.threads) (hepi : Role.ofWarp (Thread.warp L g) = .loader b0) {k : Nat}
    {d : Epilogue.D} {nc : Nat} (hlate : nc = if lateE d.site then ldPk p L g else 0)
    {e : Event} (he : X.get (g, k) = some e) (hF : Fits p L g d ns nv)
    (hn : colls X g k = ns + nv + 32 * nc) (hev : TraceSoft.EvE p L g d e)
    (hrb : isColl e = true → RecvBefore L X S g (k + 1)) :
    Expect p L g d ns e := by
  have hb := batch_lt hp
  have hl : laneOf L g < 32 := Nat.mod_lt _ (by decide)
  obtain ⟨pc, kind⟩ := e
  cases hs : d.site with
  | word k' =>
    simp only [TraceSoft.EvE, Epilogue.Ev, hs] at hev
    rcases hev with ⟨bs, hk⟩ | ⟨f, hk⟩ <;> subst hk <;> simp only [Expect, hs]
    intro r n0 v0 hP hR hns
    simp only [Fits, hs] at hF
    obtain ⟨r', n0', v0', hP', hR', hns', -, hL, hrd⟩ := hF
    obtain ⟨rfl, -⟩ := hP.unique hP'
    obtain rfl : r = r' := by omega
    have hidx := reqN_le hp hl hrd
    rw [rdAddr_eq hp hs hR hL hrd] at he
    rw [req_W hp _ r hl]
    exact read_word hp hI hidx he
  | q0 | q1 =>
    obtain ⟨R, bal, hC⟩ : ∃ R bal, ChosenVals p (g / L.block) R bal d ns nv := by
      simp only [Fits, hs] at hF
      first | exact hF | (obtain ⟨R, bal, h, -⟩ := hF; exact ⟨R, bal, h⟩)
    obtain ⟨i, hi, hib⟩ := chosen_W hp hC
    simp only [TraceSoft.EvE, Epilogue.Ev, hs] at hev
    rcases hev with ⟨bs, hk⟩ | ⟨f, hk⟩ <;> subst hk <;> simp only [Expect, hs]
    · first
        | (have haddr : (rdAddr p L g d).toNat = p.cuQBase + 4 * i := by
            simp only [rdAddr, hs, hi]
            exact addrS_toNat0 hp (by omega)
           rw [haddr] at he
           rw [hi]
           exact read_word hp hI (by omega) he)
        | (have haddr : (rdAddr p L g d).toNat = p.cuQBase + 4 * (i + 1) := by
            simp only [rdAddr, hs, hi]
            exact addrS_toNat4 hp hib
           rw [haddr] at he
           rw [hi, addi1_W (by omega)]
           exact read_word hp hI hib he)
  | down k' =>
    simp only [TraceSoft.EvE, Epilogue.Ev, hs] at hev
    obtain ⟨recv, ok, hk⟩ := hev
    subst hk
    simp only [Expect, hs]
    intro r n0 v0 hP hR hns
    simp only [Fits, hs] at hF
    obtain ⟨r', n0', v0', hP', hR', hns', hnv', -, -⟩ := hF
    obtain ⟨rfl, rfl⟩ := hP.unique hP'
    obtain rfl : r = r' := by omega
    have hpos : colls X g k = n0 + v0 + (7 * r + 0) + 32 * nc := by omega
    have := recv_shfl hp hS hg hepi (hrb rfl) he (f := fun l => .bits 32 (wv p k'.late r l))
      (fun h hc => by
        rw [hpos]
        have := lcolls_round (X := X) hp hP hR.1 (nc := nc)
          (by rw [hlate, hs]; rfl) (j := 0) (by decide) h hc
        simpa [roundColl] using this)
    rw [this, shflSource_down_one]
    simp only [dnv]
    split <;> split <;> first | rfl | omega
  | up k' j =>
    simp only [TraceSoft.EvE, Epilogue.Ev, hs] at hev
    obtain ⟨recv, ok, hk⟩ := hev
    subst hk
    simp only [Expect, hs]
    intro r n0 v0 hP hR hns
    simp only [Fits, hs] at hF
    obtain ⟨r', n0', v0', hP', hR', hns', hnv', -, -⟩ := hF
    obtain ⟨rfl, rfl⟩ := hP.unique hP'
    obtain rfl : r = r' := by omega
    have hpos : colls X g k = n0 + v0 + (7 * r + (j.val + 1)) + 32 * nc := by omega
    have := recv_shfl hp hS hg hepi (hrb rfl) he (f := fun l => .bits 32 (psum p k'.late r j.val l))
      (fun h hc => by
        rw [hpos]
        have := lcolls_round (X := X) hp hP hR.1 (nc := nc)
          (by rw [hlate, hs]; rfl) (j := j.val + 1) (by omega) h hc
        simpa [roundColl] using this)
    rw [this]
    have hj : 2 ^ j.val < 32 := by have := j.isLt; interval_cases (j.val) <;> decide
    rw [shflSource_up hj]
    simp only [upSrc]
    split <;> rfl
  | total k' =>
    simp only [TraceSoft.EvE, Epilogue.Ev, hs] at hev
    obtain ⟨recv, ok, hk⟩ := hev
    subst hk
    simp only [Expect, hs]
    intro r n0 v0 hP hR hns
    simp only [Fits, hs] at hF
    obtain ⟨r', n0', v0', hP', hR', hns', hnv', -, -⟩ := hF
    obtain ⟨rfl, rfl⟩ := hP.unique hP'
    obtain rfl : r = r' := by omega
    have hpos : colls X g k = n0 + v0 + (7 * r + 6) + 32 * nc := by omega
    have := recv_shfl hp hS hg hepi (hrb rfl) he (f := fun l => .bits 32 (psum p k'.late r 5 l))
      (fun h hc => by
        rw [hpos]
        have := lcolls_round (X := X) hp hP hR.1 (nc := nc)
          (by rw [hlate, hs]; rfl) (j := 6) (by omega) h hc
        simpa [roundColl] using this)
    rw [this, shflSource_idx31]
    rfl
  | vote late =>
    simp only [TraceSoft.EvE, Epilogue.Ev, hs] at hev
    obtain ⟨bv, hk⟩ := hev
    subst hk
    simp only [Expect, hs]
    intro R n0 v0 hP hE hns
    simp only [Fits, hs] at hF
    obtain ⟨R', n0', v0', hP', hEV, hns', hnv', -⟩ := hF
    obtain ⟨rfl, rfl⟩ := hP.unique hP'
    obtain rfl := hE.unique hEV.1
    have hpos : colls X g k = n0 + v0 + 7 * (R + 1) + 32 * nc := by omega
    exact recv_vote hp hS hg hepi (hrb rfl) he (f := predv p (g / L.block) late R) (fun h hc => by
      rw [hpos]
      obtain ⟨h1, h2⟩ := passColl_vote (l := laneOf L h) hp hE hEV.2.2.2.2
      obtain ⟨h3, h4⟩ := lcoll_pass (X := X) hp hP (nc := nc) (by rw [hlate, hs]; rfl) hc h1
      exact ⟨h3, h4.trans h2⟩)
  | pre late =>
    simp only [TraceSoft.EvE, Epilogue.Ev, hs] at hev
    obtain ⟨recv, ok, hk⟩ := hev
    subst hk
    simp only [Expect, hs]
    intro R n0 v0 hP hE hns
    simp only [Fits, hs] at hF
    obtain ⟨R', n0', v0', hP', hEV, hns', hnv', -, hB, h0⟩ := hF
    obtain ⟨rfl, rfl⟩ := hP.unique hP'
    obtain rfl := hE.unique hEV.1
    have hbal := hB.unique (balOf_balv _)
    rw [hbal] at h0
    have hpos : colls X g k = n0 + v0 + (7 * (R + 1) + 1) + 32 * nc := by omega
    have := recv_shfl hp hS hg hepi (hrb rfl) he (f := fun l => .bits 32 (psum p late R 5 l))
      (fun h hc => by
        rw [hpos]
        obtain ⟨h1, h2⟩ := passColl_pre (l := laneOf L h) hp hE hEV.2.2.2.2 h0
        obtain ⟨h3, h4⟩ := lcoll_pass (X := X) hp hP (nc := nc) (by rw [hlate, hs]; rfl) hc h1
        exact ⟨h3, h4.trans h2⟩)
    rw [this, shflSource_idx31, truncBits_addi]
  | tiles late =>
    simp only [TraceSoft.EvE, Epilogue.Ev, hs] at hev
    obtain ⟨recv, ok, hk⟩ := hev
    subst hk
    simp only [Expect, hs]
    intro R n0 v0 hP hE
    simp only [Fits, hs] at hF
    obtain ⟨R', n0', v0', hP', hEV, hns', hnv', -, hB, -⟩ := hF
    obtain ⟨rfl, rfl⟩ := hP.unique hP'
    obtain rfl := hE.unique hEV.1
    have hbal := hB.unique (balOf_balv _)
    rw [hbal] at hns'
    have hsel := selN_pos (balv p (g / L.block) late R)
    have hpos : colls X g k =
        n0 + v0 + (7 * (R + 1) + selN (balv p (g / L.block) late R)) + 32 * nc := by
      omega
    have := recv_shfl hp hS hg hepi (hrb rfl) he (f := fun l => .bits 32 (tlv p late R l))
      (fun h hc => by
        rw [hpos]
        obtain ⟨h1, h2⟩ := passColl_tiles (l := laneOf L h) hp hE hEV.2.2.2.2
        obtain ⟨h3, h4⟩ := lcoll_pass (X := X) hp hP (nc := nc) (by rw [hlate, hs]; rfl) hc h1
        exact ⟨h3, h4.trans h2⟩)
    rw [this, shflSource_idx31, truncBits_popc]
  | _ => simp only [Expect, hs]


end EExpect

end Expect

/-! ## The loader's collectives are the scheduled ones -/

section EFits
variable {m : Mem0} {X : Execution} {ns nv : Nat}
open _root_.PTX.Kernels.TmlFa4Fwd.Proof.Epilogue

theorem efits_shfl (hp : Pre p L m) {d : Epilogue.D} {pc : Nat} {md : ShflMode} {a r : Value}
    {b c : Nat} {o : Bool} {nc : Nat} (hlate : nc = if lateE d.site then ldPk p L g else 0)
    (hF : Fits p L g d ns nv) (hev : Epilogue.Ev p L g d ⟨pc, .shfl md a b c r o⟩) :
    ns + nv + 32 * nc < ldTotal p L g ∧ ldColl p L X g (ns + nv + 32 * nc) = .shfl a ∧
      ∃ x, a = .bits 32 x := by
  cases hs : d.site <;> simp only [Epilogue.Ev, hs] at hev
  case start => obtain ⟨_, _, _, h⟩ := hev; cases h
  case word | q0 | q1 => rcases hev with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  case vote | ready => obtain ⟨_, h⟩ := hev; cases h
  case store => exact absurd hev Bool.false_ne_true
  case commit | drain | free | exit => cases hev
  case down k =>
    obtain ⟨_, _, h⟩ := hev
    simp only [Kind.shfl.injEq] at h
    obtain ⟨-, rfl, -⟩ := h
    simp only [Fits, hs] at hF
    obtain ⟨r, n0, v0, hP, hR, hns, hnv, -, hw⟩ := hF
    obtain ⟨h1, h2⟩ := lcolls_round (X := X) hp hP hR.1 (nc := nc)
      (by rw [hlate, hs]; rfl) (j := 0) (by decide) g rfl
    refine ⟨by omega, ?_, _, rfl⟩
    rw [show ns + nv + 32 * nc = n0 + v0 + (7 * r + 0) + 32 * nc by omega, h2, hw]
    simp [roundColl]
  case up k j =>
    obtain ⟨_, _, h⟩ := hev
    simp only [Kind.shfl.injEq] at h
    obtain ⟨-, rfl, -⟩ := h
    simp only [Fits, hs] at hF
    obtain ⟨r, n0, v0, hP, hR, hns, hnv, -, hRV⟩ := hF
    obtain ⟨h1, h2⟩ := lcolls_round (X := X) hp hP hR.1 (nc := nc)
      (by rw [hlate, hs]; rfl) (j := j.val + 1) (by omega) g rfl
    refine ⟨by omega, ?_, _, rfl⟩
    rw [show ns + nv + 32 * nc = n0 + v0 + (7 * r + (j.val + 1)) + 32 * nc by omega, h2,
      partialAt_eq hRV]
    simp [roundColl]
  case total k =>
    obtain ⟨_, _, h⟩ := hev
    simp only [Kind.shfl.injEq] at h
    obtain ⟨-, rfl, -⟩ := h
    simp only [Fits, hs] at hF
    obtain ⟨r, n0, v0, hP, hR, hns, hnv, -, hRV⟩ := hF
    obtain ⟨h1, h2⟩ := lcolls_round (X := X) hp hP hR.1 (nc := nc)
      (by rw [hlate, hs]; rfl) (j := 6) (by omega) g rfl
    refine ⟨by omega, ?_, _, rfl⟩
    rw [show ns + nv + 32 * nc = n0 + v0 + (7 * r + 6) + 32 * nc by omega, h2, prefixD_eq hRV]
    simp [roundColl]
  case pre l =>
    obtain ⟨_, _, h⟩ := hev
    simp only [Kind.shfl.injEq] at h
    obtain ⟨-, rfl, -⟩ := h
    simp only [Fits, hs] at hF
    obtain ⟨R, n0, v0, hP, hEV, hns, hnv, hRV, hB, h0⟩ := hF
    rw [hB.unique (balOf_balv _)] at h0
    obtain ⟨h1, h2⟩ := passColl_pre (l := laneOf L g) hp hEV.1 hEV.2.2.2.2 h0
    obtain ⟨h3, h4⟩ := lcoll_pass (X := X) hp hP (nc := nc) (by rw [hlate, hs]; rfl) rfl h1
    refine ⟨by omega, ?_, _, rfl⟩
    rw [show ns + nv + 32 * nc = n0 + v0 + (7 * (R + 1) + 1) + 32 * nc by omega, h4, h2,
      prefixD_eq hRV]
  case tiles l =>
    obtain ⟨_, _, h⟩ := hev
    simp only [Kind.shfl.injEq] at h
    obtain ⟨-, rfl, -⟩ := h
    simp only [Fits, hs] at hF
    obtain ⟨R, n0, v0, hP, hEV, hns, hnv, hRV, hB, -⟩ := hF
    rw [hB.unique (balOf_balv _)] at hns
    have hsel := selN_pos (balv p (g / L.block) l R)
    obtain ⟨h1, h2⟩ := passColl_tiles (l := laneOf L g) hp hEV.1 hEV.2.2.2.2
    obtain ⟨h3, h4⟩ := lcoll_pass (X := X) hp hP (nc := nc) (by rw [hlate, hs]; rfl) rfl h1
    refine ⟨by omega, ?_, _, rfl⟩
    rw [show ns + nv + 32 * nc =
        n0 + v0 + (7 * (R + 1) + selN (balv p (g / L.block) l R)) + 32 * nc by omega, h4,
      h2, hRV.1]

theorem efits_vote (hp : Pre p L m) {d : Epilogue.D} {pc mask : Nat} {a : Bool}
    {bal : BitVec 32} {nc : Nat} (hlate : nc = if lateE d.site then ldPk p L g else 0)
    (hF : Fits p L g d ns nv) (hev : Epilogue.Ev p L g d ⟨pc, .vote mask a bal⟩) :
    ns + nv + 32 * nc < ldTotal p L g ∧ ldColl p L X g (ns + nv + 32 * nc) = .vote a ∧
      mask = 2 ^ 32 - 1 := by
  cases hs : d.site <;> simp only [Epilogue.Ev, hs] at hev
  case start => obtain ⟨_, _, _, h⟩ := hev; cases h
  case word | q0 | q1 => rcases hev with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  case down | up | total | pre | tiles => obtain ⟨_, _, h⟩ := hev; cases h
  case ready => obtain ⟨_, h⟩ := hev; cases h
  case store => exact absurd hev Bool.false_ne_true
  case commit | drain | free | exit => cases hev
  case vote l =>
    obtain ⟨_, h⟩ := hev
    simp only [Kind.vote.injEq] at h
    obtain ⟨rfl, rfl, -⟩ := h
    simp only [Fits, hs] at hF
    obtain ⟨R, n0, v0, hP, hEV, hns, hnv, hRV⟩ := hF
    obtain ⟨h1, h2⟩ := passColl_vote (l := laneOf L g) hp hEV.1 hEV.2.2.2.2
    obtain ⟨h3, h4⟩ := lcoll_pass (X := X) hp hP (nc := nc) (by rw [hlate, hs]; rfl) rfl h1
    refine ⟨by omega, ?_, rfl⟩
    rw [show ns + nv + 32 * nc = n0 + v0 + 7 * (R + 1) + 32 * nc by omega, h4, h2, votePred,
      prefixD_eq hRV, hEV.2.2.2.1, hEV.2.1]
    rfl

theorem eexit (hp : Pre p L m) {d : Epilogue.D} {l : Bool} {nc : Nat} (hF : Fits p L g d ns nv)
    (hs : d.site = .exit l) (hnc : nc = if l then ldPk p L g else 0) :
    ldTotal p L g ≤ ns + nv + 32 * nc := by
  simp only [Fits, hs] at hF
  obtain ⟨n0, v0, hP, R, hE, h⟩ := hF
  obtain ⟨h1, h2⟩ := passStart_pos hp hP
  obtain rfl := endR_eq hp hE
  rcases h with ⟨hgx, hns, hnv⟩ | ⟨bal, hB, hgx, hns, hnv, hnp⟩
  · have hv : votes p (g / L.block) l = false := by simp [votes, hgx]
    cases l
    · have hk : picks p (g / L.block) = false := by simp [picks, hv]
      simp only [Bool.false_eq_true, ↓reduceIte] at hnc
      simp only [ldTotal, passLen, hk, hv, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      omega
    · simp only [↓reduceIte] at hnc
      simp only [ldTotal, passLen, h2 rfl, hv, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      omega
  · have hv : votes p (g / L.block) l = true := by simp [votes, hgx]
    obtain rfl := hB.unique (balOf_balv _)
    cases l
    · have hk : picks p (g / L.block) = false := by
        cases hk : picks p (g / L.block)
        · rfl
        · exfalso
          apply hnp rfl
          simp only [picks, Bool.and_eq_true] at hk
          exact ⟨end_endR hp, balOf_balv _, hgx, hk.2⟩
      simp only [Bool.false_eq_true, ↓reduceIte] at hnc
      simp only [ldTotal, passLen, hk, hv, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      omega
    · simp only [↓reduceIte] at hnc
      simp only [ldTotal, passLen, h2 rfl, hv, ↓reduceIte] at h1 ⊢
      omega


end EFits

/-! ## The loader lane along its trace -/

section Trace
open PTX.Kernels.TmlFa4Fwd.Proof.Loader
variable {m : Mem0} {X : Execution} {S : CollSched L} {b0 : Bool} {ns nv nc : Nat}

/-- The used-K words read are the launch words (`Local.usedKWords`). -/
@[expose] def UsedK (p : Params) (X : Execution) : Prop :=
  ∀ g k pc b bs, b < p.batch →
    X.get (g, k) = some ⟨pc, .rd { loc := globalLoc (p.usedKBase + 4 * b), size := 4 } bs⟩ →
    rebuild 3 bs = .ok (.bits 32 (BitVec.ofNat 64 (p.kLength b)))

theorem lexp_of_off {d : D} {e : Event} (hs : d.site ≠ .uk)
    (h : Expect p L g (toE d) (ns - 32 * nc) e) : LExpect p L g d ns nc e := by
  rcases d with ⟨site, v, k⟩
  obtain ⟨pc, kind⟩ := e
  cases site <;> first | exact absurd rfl hs | (cases kind <;> exact h)

theorem ukAddr_toNat' (hp : Pre p L m) {x : BitVec 64} {i : Nat} (hi : i < p.batch)
    (hc : x = W i) : (vbits (addrS p.usedKBase x)).toNat = p.usedKBase + 4 * i := by
  have h := TraceSoft.usedK_room hp
  have hb := batch_lt hp
  have hs : toSigned 32 (r32 (W i)) = i := by
    rw [r32_W (by omega)]; exact toSigned_W (by omega)
  have h4 : toSigned 32 (i32 4) = 4 := by decide
  subst hc
  simp only [vbits, hs, h4]
  simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt,
    Nat.reducePow]
  omega

/-- **What every event of a loader lane that holds the reference values returns is what the
reference says.** -/
theorem lexpect (hp : Pre p L m) (hI : InputWords p X) (hU : UsedK p X)
    (hS : Follows L S (.loader b0) (ldColl p L X) (ldTotal p L)) (hg : g < L.threads)
    (hr : Role.ofWarp (Thread.warp L g) = .loader b0) (hcta : ctaW L g = Epilogue.ctaW L g)
    {k : Nat} {d : D} {e : Event} (he : X.get (g, k) = some e) (hF : LFits p L g d ns nv nc)
    (hn : colls X g k = ns + nv) (hev : Ev p L g w d e)
    (hrb : isColl e = true → RecvBefore L X S g (k + 1)) : LExpect p L g d ns nc e := by
  by_cases hu : d.site = .uk
  · rcases d with ⟨site, v, kk⟩
    simp only at hu; subst hu
    obtain ⟨-, hFit, hnc, -, -⟩ := (lfits_off (by simp) (by simp [bc])).mp hF
    simp only [lateS, Bool.false_eq_true, ↓reduceIte] at hnc
    subst hnc
    simp only [Nat.mul_zero, Nat.sub_zero] at hFit
    have hC : ∃ R bal, ChosenVals p (g / L.block) R bal (toE ⟨.uk, v, kk⟩) ns nv := by
      simp only [Fits, toE, siteE] at hFit
      obtain ⟨R, bal, h, -⟩ := hFit
      exact ⟨R, bal, h⟩
    obtain ⟨R, bal, hC⟩ := hC
    obtain ⟨i, hi, hib⟩ := chosen_W hp hC
    obtain ⟨pc, kind⟩ := e
    simp only [Ev] at hev
    rcases hev with ⟨bs, hk⟩ | ⟨f, hk⟩ <;> subst hk
    · simp only [LExpect]
      have hi' : chosen v.sc = W i := hi
      rw [ukAddr_toNat' hp (by omega) hi'] at he
      rw [hU g k pc i bs (by omega) he, hi']
      simp only [Mma.ukv, r32_W (show i < 2 ^ 32 by have := batch_lt hp; omega),
        toNat_W (show i < 2 ^ 64 by have := batch_lt hp; omega)]
    · simp [LExpect, Expect, toE, siteE]
  · apply lexp_of_off hu
    by_cases hsc : ScanSite d.site ∨ d.site = .tiles false ∨ d.site = .tiles true
    · have h0 : d.site ≠ .setmax ∧ (bc d.site).isSome = false := by
        rcases d with ⟨site, v, kk⟩
        rcases hsc with h | h | h <;> cases site <;> simp_all [ScanSite, bc]
      obtain ⟨f1, hFit, hnc, -, -⟩ := (lfits_off h0.1 h0.2).mp hF
      have hl : lateS d = lateE (toE d).site := by
        rcases d with ⟨site, v, kk⟩
        rcases hsc with h | h | h <;> cases site <;> simp_all [ScanSite, lateS, lateE, toE, siteE]
      rw [hl] at hnc
      refine eexpect hp hI hS hg hr hnc he hFit (by omega) ?_ hrb
      have := evE_of hcta hev hsc
      rcases d with ⟨site, v, kk⟩
      rcases hsc with h | h | h <;> cases site <;> simp_all [ScanSite, TraceSoft.EvE, toE, siteE]
    · rcases d with ⟨site, v, kk⟩
      obtain ⟨pc, kind⟩ := e
      cases site <;> simp only [ScanSite, not_or] at hsc <;>
        first
        | (simp at hsc; done)
        | (cases kind <;> simp [Expect, toE, siteE])


/-- **The loader lane's invariant**: at a followed state before an event, if the lane's earlier
collectives received the scheduled values, the state holds the reference values. -/
@[expose] def LInv (p : Params) (L : Launch) (X : Execution) (S : CollSched L) (g : Nat)
    (d : D) (k : Nat) : Prop :=
  k < (X.tr g).length → RecvBefore L X S g k →
    LFits p L g d (shc X g k) (vtc X g k) (cmc X g k)

theorem linv (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hI : InputWords p X) (hU : UsedK p X)
    (hS : Follows L S (.loader b0) (ldColl p L X) (ldTotal p L)) (hg : g < L.threads)
    (hr : Role.ofWarp (Thread.warp L g) = .loader b0) :
    ∀ k (d : D), k ≤ (X.tr g).length →
      Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.loader b0, d⟩)) →
      LInv p L X S g d k := by
  have hcta : ctaW L g = Epilogue.ctaW L g := TraceSoft.cta_eq hp hg false
  refine Thread.lift (R := Thread.roleCtl p L) (i := .loader b0)
    (fun d k => LInv p L X S g d k) ?_ ?_
  · intro k s e hσ he h1 _ _
    obtain ⟨h3, h0⟩ := entry_counts hp hX hg hσ he h1
    obtain ⟨j, A, R, t6, -, hC, -, -⟩ :=
      TraceLoader.led_entry (b := b0) (W := false) hp hX hg hσ
    have hco := hC.2.2.1
    show LFits p L g (D.mk' .setmax {}) _ _ _
    simp only [LFits, ↓reduceIte]
    refine ⟨h3, h0, ?_⟩
    have : cmc X g (k + 1) = TraceLoader.acoms X g (k + 1) := rfl
    rw [this, hco]
    simp [TraceLoader.snap, TraceLoader.kvPos, TraceLoader.isArr]
  · intro k d e d' hσ hP he hn hlt hrb
    have hk : k < (X.tr g).length := by omega
    have hF := hP hk fun i hi => hrb i (by omega)
    have hub := Thread.not_last hX he hlt
    obtain ⟨t, ins, o, hat, hi, hc, hf⟩ := Thread.fires hp hX he hub hσ
    have hev : Ev p L g (wOf b0) d e := Loader.shape hp hi hat hc hf
    have hE := lexpect hp hI hU hS hg hr hcta he hF (colls_eq X g k) hev (fun _ => hrb)
    have h2 := lfits_next hp hcta hF hE hev hn
    have hs := Thread.countP_succ (X := X) he Execution.isShfl
    have hv := Thread.countP_succ (X := X) he isVoteE
    have hc := Thread.countP_succ (X := X) he TraceLoader.isACom
    simp only [shc, vtc, cmc] at h2 ⊢
    rw [hs, hv, hc]
    exact h2

end Trace

/-! ## The loader warps' share of the collective ledger -/

section Ledger
open PTX.Kernels.TmlFa4Fwd.Proof.Loader
variable {m : Mem0} {X : Execution} {S : CollSched L} {b0 : Bool}

theorem colls_lt {i j : Nat} {e : Event} (he : X.get (g, i) = some e)
    (hc : isColl e = true) (hij : i < j) : colls X g i < colls X g j := by
  have h1 := Thread.countP_succ (X := X) he isColl
  have h2 := Thread.countP_mono (X := X) (g := g) isColl (show i + 1 ≤ j by omega)
  simp only [colls] at h1 h2 ⊢
  rw [hc] at h1
  simp only [↓reduceIte] at h1
  omega

/-- **The recorded operand of a shuffle is its own.** -/
theorem xlOp_eq {i pc : Nat} {md : ShflMode} {b c : Nat} {av r : Value} {o : Bool}
    (he : X.get (g, i) = some ⟨pc, .shfl md av b c r o⟩) : xlOp X g (colls X g i) = av := by
  have hex : ∃ i' pc md a b c r o, X.get (g, i') = some ⟨pc, .shfl md a b c r o⟩ ∧
      colls X g i' = colls X g i := ⟨i, pc, md, av, b, c, r, o, he, rfl⟩
  unfold xlOp
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨pc', md', a', b', c', r', o', he', hc'⟩ := hex.choose_spec
  have hi : hex.choose = i := by
    rcases Nat.lt_trichotomy hex.choose i with h | h | h
    · exact absurd hc' (Nat.ne_of_lt (colls_lt he' rfl h))
    · exact h
    · exact absurd hc' (Nat.ne_of_gt (colls_lt he rfl h))
  rw [hi, he]

/-- Before a half's commit, the tile has a packet left. -/
theorem nc_lt {o : Option Blk} {ib nc : Nat} {v : V} (hR : RoundsB o ib v nc)
    (ho : o ≠ none ∧ o ≠ some .tma6) (hib : ib ≤ 1) : nc < pkts v.su.r28 := by
  unfold RoundsB at hR
  unfold pkts
  split at hR
  · omega
  · obtain ⟨r, -, h2, h3, h4⟩ := hR
    have := w0_of h2
    omega
  · obtain ⟨r, -, h2, h3, h4⟩ := hR
    omega
  · exact absurd rfl ho.2
  · exact absurd rfl ho.1

theorem ldPk_of {v : V} (h : v.su = setup p L g (vRef p L g)) : pkts v.su.r28 = ldPk p L g := by
  rw [h, pkts_eq (r28_gt p L g _)]; rfl

/-- **A packet's row shuffle is the scheduled one.** -/
theorem ld_xl (hp : Pre p L m) {d : D} {pc : Nat} {md : ShflMode} {a r : Value} {b c i : Nat}
    {o : Bool} {ns nv nc : Nat} (hb : (bc d.site).isSome = true) (hF : LFits p L g d ns nv nc)
    (hev : Ev p L g w d ⟨pc, .shfl md a b c r o⟩)
    (he : X.get (g, i) = some ⟨pc, .shfl md a b c r o⟩) (hn : colls X g i = ns + nv) :
    colls X g i < ldTotal p L g ∧ ldColl p L X g (colls X g i) = .shfl a ∧
      ∃ x, a = .bits 32 x := by
  obtain ⟨f1, f2, f3, ⟨-, f4⟩, -, -⟩ := (lfits_blk hb).mp hF
  have hF' := f2
  simp only [Fits, toE, siteE_blk _ hb] at hF'
  obtain ⟨R, bal, ⟨⟨hPk, -⟩, hns, hnv⟩, -⟩ := hF'
  obtain ⟨rfl, rfl, hpk⟩ := picked_eq hp hPk
  have hv : votes p (g / L.block) false = true := by simp [votes, hPk.2.2.1]
  have hpl : passLen p (g / L.block) false =
      7 * (endR p (g / L.block) false + 1) + 1 +
        selN (balv p (g / L.block) false (endR p (g / L.block) false)) := by
    simp only [passLen, hv, ↓reduceIte]; omega
  have hpk' := ldPk_of (p := p) (L := L) f3
  -- the site is a row shuffle
  rcases d with ⟨site, v, kk⟩
  have hsite : ∃ per hv j, (site = .xl per hv j ∨ site = .xh per hv j) ∧
      pktSh site < 32 := by
    obtain ⟨c1, -, -⟩ := ev_counts hev
    cases site <;> simp_all [shAt, bc, sh, Execution.isShfl, pktSh] <;> omega
  obtain ⟨per, hv', j, hsj, hpt⟩ := hsite
  have hlt := nc_lt f4 (by rcases hsj with h | h <;> subst h <;> cases per <;> simp [bc])
    (by rcases hsj with h | h <;> subst h <;> cases hv' <;> simp [inBlk])
  rw [hpk'] at hlt
  have hpos : colls X g i = 3 + passLen p (g / L.block) false + (32 * nc + pktSh site) := by
    simp only at hns hnv; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hpos]; unfold ldTotal; simp only [hpk, ↓reduceIte]; omega
  · have e1 : ¬ (colls X g i < 3) := by omega
    have e2 : ¬ (colls X g i < 3 + passLen p (g / L.block) false) := by omega
    have e3 : colls X g i - (3 + passLen p (g / L.block) false) < 32 * ldPk p L g := by omega
    simp only [ldColl, e1, e2, e3, ↓reduceIte]
    rw [xlOp_eq he]
  · rcases hsj with h | h <;> subst h <;> simp only [Ev] at hev <;>
      obtain ⟨_, _, h⟩ := hev <;> simp only [Kind.shfl.injEq] at h <;> exact ⟨_, h.2.1⟩


theorem ev_shfl_site {d : D} {pc : Nat} {md : ShflMode} {a r : Value} {b c : Nat} {o : Bool}
    (hev : Ev p L g w d ⟨pc, .shfl md a b c r o⟩) :
    (ScanSite d.site ∨ d.site = .tiles false ∨ d.site = .tiles true) ∨
      (bc d.site).isSome = true := by
  obtain ⟨c1, -, -⟩ := ev_counts hev
  rcases d with ⟨site, v, k⟩
  cases site <;> simp_all [shAt, bc, sh, Execution.isShfl, ScanSite]

theorem ev_vote_site {d : D} {pc mask : Nat} {a : Bool} {bal : BitVec 32}
    (hev : Ev p L g w d ⟨pc, .vote mask a bal⟩) : ScanSite d.site := by
  obtain ⟨-, c2, -⟩ := ev_counts hev
  rcases d with ⟨site, v, k⟩
  cases site <;> simp_all [vtAt, vt, isVoteE, ScanSite]

theorem ev_mode {d : D} {pc : Nat} {md : VoteMode} {mask : Nat} {a v : Bool} :
    ¬ Ev p L g w d ⟨pc, .voteMode md mask a v⟩ := by
  intro hev
  rcases d with ⟨site, v', k⟩
  cases site
  case word sk => cases sk <;> simp [Ev] at hev
  all_goals simp [Ev] at hev

theorem ev_exit_site {d : D} {pc : Nat} (hev : Ev p L g w d ⟨pc, .exit⟩) : d.site = .exit := by
  rcases d with ⟨site, v', k⟩
  cases site
  case word sk => cases sk <;> simp [Ev] at hev
  all_goals simp [Ev] at hev
  all_goals rfl

theorem scan_off {d : D} (hsc : ScanSite d.site ∨ d.site = .tiles false ∨ d.site = .tiles true) :
    d.site ≠ .setmax ∧ (bc d.site).isSome = false ∧ lateS d = lateE (toE d).site := by
  rcases d with ⟨site, v, kk⟩
  rcases hsc with h | h | h <;> cases site <;> simp_all [ScanSite, bc, lateS, lateE, toE, siteE]

/-- At a followed loader state with the scheduled values: the reference values and the event's
shape. -/
theorem fits_at (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hI : InputWords p X) (hU : UsedK p X)
    (hS : Follows L S (.loader b0) (ldColl p L X) (ldTotal p L)) (hg : g < L.threads)
    (hr : Role.ofWarp (Thread.warp L g) = .loader b0) {i : Nat} {d : D} {e : Event}
    (hσ : Frame.stateAt (Thread.ctl p L) X g i = some (some (.inr ⟨.loader b0, d⟩)))
    (hrb : RecvBefore L X S g i) (he : X.get (g, i) = some e) (hub : ∀ f, e.kind ≠ .ub f) :
    LFits p L g d (shc X g i) (vtc X g i) (cmc X g i) ∧ Ev p L g (wOf b0) d e := by
  have hi := (List.getElem?_eq_some_iff.mp he).1
  have hF := linv hp hX hI hU hS hg hr i d hi.le hσ hi hrb
  obtain ⟨t, ins, o', hat, hin, hc, hf⟩ := Thread.fires hp hX he hub hσ
  exact ⟨hF, Loader.shape hp hin hat hc hf⟩

/-- **The loader warps' share of the collective ledger** (`TraceSched.RoleLedger`), for a
schedule that schedules them as `ldColl`, the launch's cu_q words and used-K words. -/
theorem roleLedgerU (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hI : InputWords p X) (hU : UsedK p X)
    (hS : Follows L S (.loader b0) (ldColl p L X) (ldTotal p L)) (hg : g < L.threads)
    (hr : Role.ofWarp (Thread.warp L g) = .loader b0) : RoleLedger p L X S g (.loader b0) where
  shfl := by
    intro i d pc md a b c rr o hσ hrb he
    obtain ⟨hF, hev⟩ := fits_at hp hX hI hU hS hg hr hσ hrb he (fun f h => by cases h)
    have hcta : ctaW L g = Epilogue.ctaW L g := TraceSoft.cta_eq hp hg false
    obtain ⟨h1, h2, h3⟩ : colls X g i < ldTotal p L g ∧
        ldColl p L X g (colls X g i) = .shfl a ∧ ∃ x, a = .bits 32 x := by
      rcases ev_shfl_site hev with hsc | hb
      · obtain ⟨n0, n1, n2⟩ := scan_off hsc
        obtain ⟨f1, hFit, hnc, -, -⟩ := (lfits_off n0 n1).mp hF
        rw [n2] at hnc
        have := efits_shfl (X := X) hp hnc hFit (evE_of hcta hev hsc)
        rwa [show shc X g i - 32 * cmc X g i + vtc X g i + 32 * cmc X g i = colls X g i by
          rw [colls_eq]; omega] at this
      · exact ld_xl hp hb hF hev he (colls_eq X g i)
    obtain ⟨h4, h5⟩ := col_shfl ((col_of hS hg hr h1).trans h2)
    exact ⟨h4, h5.symm, (hS g hg hr).1 ▸ h1, h3⟩
  vote := by
    intro i d pc mask a bal hσ hrb he
    obtain ⟨hF, hev⟩ := fits_at hp hX hI hU hS hg hr hσ hrb he (fun f h => by cases h)
    have hcta : ctaW L g = Epilogue.ctaW L g := TraceSoft.cta_eq hp hg false
    have hsc : ScanSite d.site ∨ d.site = .tiles false ∨ d.site = .tiles true :=
      .inl (ev_vote_site hev)
    obtain ⟨n0, n1, n2⟩ := scan_off hsc
    obtain ⟨f1, hFit, hnc, -, -⟩ := (lfits_off n0 n1).mp hF
    rw [n2] at hnc
    have h := efits_vote (X := X) hp hnc hFit (evE_of hcta hev hsc)
    rw [show shc X g i - 32 * cmc X g i + vtc X g i + 32 * cmc X g i = colls X g i by
      rw [colls_eq]; omega] at h
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨h4, h5⟩ := col_vote ((col_of hS hg hr h1).trans h2)
    exact ⟨h4, h3, h5.symm, (hS g hg hr).1 ▸ h1⟩
  mode := by
    intro i d pc md mask a v hσ hrb he
    obtain ⟨t, ins, o', hat, hin, hc, hf⟩ := Thread.fires hp hX he (fun f h => by cases h) hσ
    exact ev_mode (Loader.shape hp hin hat hc hf)
  exit := by
    intro k d pc hσ hrb he
    obtain ⟨hF, hev⟩ := fits_at hp hX hI hU hS hg hr hσ hrb he (fun f h => by cases h)
    have hs := ev_exit_site hev
    have h0 : d.site ≠ .setmax ∧ (bc d.site).isSome = false := by rw [hs]; simp [bc]
    obtain ⟨f1, hFit, hnc, -, -⟩ := (lfits_off h0.1 h0.2).mp hF
    have hs' : (toE d).site = .exit (decide (d.v.qp = i32 0)) := by simp [toE, hs, siteE]
    have hl : lateS d = decide (d.v.qp = i32 0) := by simp [lateS, hs]
    rw [hl] at hnc
    have := eexit hp hFit hs' hnc
    rw [(hS g hg hr).1, colls_eq]
    omega


/-- **The loader warps' share of the collective ledger** (`TraceSched.RoleLedger`), for a
schedule that schedules them as `ldColl`. -/
theorem roleLedger (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hS : Follows L S (.loader b0) (ldColl p L X) (ldTotal p L)) (hg : g < L.threads)
    (hr : Role.ofWarp (Thread.warp L g) = .loader b0) : RoleLedger p L X S g (.loader b0) :=
  roleLedgerU hp hX (Local.inputWords hp hX)
    (fun g k pc b bs hb he => Local.usedKWords hp hX g k pc b bs hb he) hS hg hr


/-! ## The loader warps keep their lanes -/

/-- The read sites of the loader. -/
@[expose] def ReadSite : Site → Prop
  | .word _ | .q0 | .q1 | .uk | .pgLd _ _ | .ptP _ _ _ | .ptR _ _ _ | .lw _ _ _ => True
  | _ => False

/-- **The loader machine gives a lane up only on a shuffle or a read that returns no 32-bit
word.** -/
theorem succ_ne {d : D} {e : Event} (hw : w = 14 ∨ w = 15)
    (hsh : ∀ pc md a b c recv ok, e = ⟨pc, .shfl md a b c recv ok⟩ → ∃ x, recv = .bits 32 x)
    (hrd : ReadSite d.site → ∀ a bs v, e.kind = .rd a bs → rebuild 3 bs = .ok v →
      ∃ x, v = .bits 32 x) :
    succ p L g w d e ≠ some none := by
  intro hn
  obtain ⟨pc, kind⟩ := e
  have hx : toExit w d ≠ some none := by simp [toExit, hw]
  rcases d with ⟨site, v, k⟩
  cases site <;> simp only [ReadSite] at hrd <;> simp only [succ] at hn
  case word | q0 | q1 | uk | pgLd | ptP | ptR | lw =>
    cases kind <;> simp only [reduceCtorEq] at hn
    rename_i a bs
    cases hb : rebuild 3 bs <;> rw [hb] at hn <;> simp only [reduceCtorEq] at hn
    rename_i vv
    obtain ⟨x, rfl⟩ := hrd trivial a bs vv rfl hb
    simp [word32] at hn
  case down | up | total | pre | xl | xh =>
    cases kind <;> simp only [reduceCtorEq] at hn
    rename_i md a b c recv ok
    obtain ⟨x, rfl⟩ := hsh pc md a b c recv ok rfl
    simp only [word32, reduceCtorEq, Option.some.injEq] at hn
  case tiles l =>
    cases kind <;> simp only [reduceCtorEq] at hn
    rename_i md a b c recv ok
    obtain ⟨x, rfl⟩ := hsh pc md a b c recv ok rfl
    simp only at hn
    split at hn
    · simp at hn
    · cases h : afterTiles p L g ⟨.tiles l, v, k⟩ x <;> rw [h] at hn <;> simp at hn
  case dw i =>
    cases kind <;> simp only [reduceCtorEq] at hn
    split at hn
    · exact hx hn
    · simp at hn
  case de =>
    cases kind <;> simp only [reduceCtorEq] at hn
    split at hn
    · simp at hn
    · exact hx hn
  case da => exact hx hn
  case vote | slot | tw | te | dq => cases kind <;> simp at hn
  case rwSt | ptS | cp | tc => (repeat' split at hn) <;> simp at hn
  all_goals simp at hn


/-- A loader read of the given sites returns a 32-bit word. -/
@[expose] def ReadsWord (p : Params) (L : Launch) (X : Execution) (S : CollSched L) (g : Nat)
    (b0 : Bool) (P : Site → Prop) : Prop :=
  ∀ {k : Nat} {d : D} {e : Event},
    Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.loader b0, d⟩)) →
    RecvBefore L X S g k → X.get (g, k) = some e → P d.site →
    ∀ {a : Acc} {bs : List (Option Byte)}, e.kind = .rd a bs → ∀ {v : Value},
      rebuild 3 bs = .ok v → ∃ x, v = .bits 32 x

/-- The loader's `.local` stack reads (`ptP`, `ptR`, `lw`). -/
@[expose] def StackSite (s : Site) : Prop :=
  ∃ per v it, s = .ptP per v it ∨ s = .ptR per v it ∨ s = .lw per v it

/-- The loader's page-table reads. -/
@[expose] def PageSite (s : Site) : Prop := ∃ per it, s = .pgLd per it

theorem wOf_ld (b0 : Bool) : wOf b0 = 14 ∨ wOf b0 = 15 := by cases b0 <;> simp [wOf]

/-- **The loader warps keep their lanes** (given the launch words and that the lane's stack and
page-table reads return 32-bit words). -/
theorem keepsAtRU (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hI : InputWords p X) (hU : UsedK p X)
    (hS : Follows L S (.loader b0) (ldColl p L X) (ldTotal p L)) (hg : g < L.threads)
    (hr : Role.ofWarp (Thread.warp L g) = .loader b0)
    (hst : ReadsWord p L X S g b0 StackSite) (hpg : ReadsWord p L X S g b0 PageSite) :
    KeepsAtR p L X S g (.loader b0) := by
  intro k d e hσ hrb he hw hn
  change succ p L g (wOf b0) d e = some none at hn
  refine succ_ne (wOf_ld b0) hw ?_ hn
  intro hrs a bs v hk hv
  have hub : ∀ f, e.kind ≠ .ub f := by rw [hk]; intro f h; cases h
  obtain ⟨hF, hev⟩ := fits_at hp hX hI hU hS hg hr hσ hrb he hub
  have hcta : ctaW L g = Epilogue.ctaW L g := TraceSoft.cta_eq hp hg false
  have hE := lexpect hp hI hU hS hg hr hcta he hF (colls_eq X g k) hev (fun hc => by
    rw [show isColl e = false by simp [isColl, hk]] at hc; cases hc)
  rcases d with ⟨site, vv, kk⟩
  obtain ⟨pc, kind⟩ := e
  simp only at hk
  subst hk
  cases site <;> simp only [ReadSite] at hrs
  case word sk =>
    obtain ⟨-, hFit, -, -, -⟩ := (lfits_off (by simp) (by simp [bc])).mp hF
    have hE' := lexp_off (by simp) hE
    simp only [Fits, toE, siteE] at hFit
    obtain ⟨r, n0, v0, hP, hR, hns, -⟩ := hFit
    simp only [Expect, toE, siteE] at hE'
    rw [hE' r n0 v0 hP hR hns] at hv
    cases hv; exact ⟨_, rfl⟩
  case q0 | q1 =>
    have hE' := lexp_off (by simp) hE
    simp only [Expect, toE, siteE] at hE'
    rw [hE'] at hv
    cases hv; exact ⟨_, rfl⟩
  case uk =>
    simp only [LExpect] at hE
    rw [hE] at hv
    cases hv; exact ⟨_, rfl⟩
  case pgLd per it => exact hpg hσ hrb he ⟨per, it, rfl⟩ rfl hv
  case ptP per v' it => exact hst hσ hrb he ⟨per, v', it, .inl rfl⟩ rfl hv
  case ptR per v' it => exact hst hσ hrb he ⟨per, v', it, .inr (.inl rfl)⟩ rfl hv
  case lw per v' h => exact hst hσ hrb he ⟨per, v', h, .inr (.inr rfl)⟩ rfl hv


/-- **The loader warps keep their lanes**, given that the lane's `.local` stack reads and
page-table reads return 32-bit words (`Rd.stack_read_word`; the page words). -/
theorem keepsAtRW (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hS : Follows L S (.loader b0) (ldColl p L X) (ldTotal p L)) (hg : g < L.threads)
    (hr : Role.ofWarp (Thread.warp L g) = .loader b0)
    (hst : ReadsWord p L X S g b0 StackSite) (hpg : ReadsWord p L X S g b0 PageSite) :
    KeepsAtR p L X S g (.loader b0) :=
  keepsAtRU hp hX (Local.inputWords hp hX)
    (fun g k pc b bs hb he => Local.usedKWords hp hX g k pc b bs hb he) hS hg hr hst hpg

end Ledger

/-! ## The page-table rows -/

section Rows
open PTX.Kernels.TmlFa4Fwd.Proof.Loader
variable {m : Mem0}

theorem word_of_sv {x : BitVec 64} (hx : x.toNat < 2 ^ 32) (h0 : 0 ≤ sv x) :
    x = W (sv x).toNat := by
  have h := sv_spec x
  apply BitVec.eq_of_toNat_eq
  rw [toNat_W (by omega)]
  omega

theorem trunc32_lt (y : BitVec 64) : (truncBits 32 y).toNat < 2 ^ 32 := by
  simp only [truncBits, BitVec.toNat_ofNat]; omega

/-- A lane's row within its block of 64 rows. -/
theorem lane_W (hp : Pre p L m) (g : Nat) :
    ∃ l, l < 64 ∧ add32 (andi (shru (tidW L g) 3) 7) (andi (shl (tidW L g) 3) 56) = W l ∧
      or32 (andi (shru (tidW L g) 3) 7) (andi (shl (tidW L g) 3) 56) = W l := by
  have ht := TraceLoader.tid_lt hp g
  have h1 : andi (shru (tidW L g) 3) 7 = W (g % L.block / 8 % 8) := by
    show andi (shru (W (g % L.block)) 3) 7 = _
    rw [shru_int (by omega) (by decide) (by decide),
      show (7 : Int) = ((7 : Nat) : Int) from rfl,
      TraceLoader.andi_Wn (by norm_num; omega) (by norm_num)]
    congr 1
    have := Nat.and_two_pow_sub_one_eq_mod (g % L.block / 2 ^ (3 : Int).toNat) 3
    norm_num at this ⊢
    exact this
  have h2 : andi (shl (tidW L g) 3) 56 = W (8 * (g % L.block % 8)) := by
    show andi (shl (W (g % L.block)) ((3 : Nat) : Int)) ((56 : Nat) : Int) = _
    rw [shl_W (k := 3) (by norm_num) (by norm_num; omega), TraceLoader.andi_Wn (by norm_num; omega)
      (by norm_num), show g % L.block * 2 ^ 3 = g % L.block * 8 by norm_num,
      TraceLoader.tab56 _ ht]
  refine ⟨g % L.block / 8 % 8 + 8 * (g % L.block % 8), by omega, ?_, ?_⟩
  · rw [h1, h2, add32_W (by omega)]
  · rw [h1, h2, TraceLoader.or32_Wn (by omega) (by omega)]
    congr 1
    have := Nat.two_pow_add_eq_or_of_lt (i := 3) (b := g % L.block / 8 % 8) (by omega)
      (g % L.block % 8)
    rw [Nat.or_comm]
    norm_num at this ⊢
    omega

theorem or_lane {l n : Nat} (hl : l < 64) (hn : n * 128 < 2 ^ 32) :
    or32 (W l) (W (n * 128)) = W (l + n * 128) := by
  rw [TraceLoader.or32_Wn (by omega) hn]
  congr 1
  have := Nat.two_pow_add_eq_or_of_lt (i := 7) (b := l) (by omega) n
  rw [Nat.or_comm, show n * 128 = 2 ^ 7 * n by omega, ← this]
  omega

theorem it_W (it : Fin 2) : shl (i32 ((it.val : Nat) : Int)) 6 = W (it.val * 64) := by
  rw [i32_W (by omega), show (6 : Int) = ((6 : Nat) : Int) from rfl,
    shl_W (by norm_num) (by have := it.isLt; norm_num; omega)]
  norm_num

theorem cdivS_W {k : Nat} (hk : k < 2 ^ 31) : cdivS (W k) = W (k / 128) := by
  have h1 : shrs (W k) 31 = W 0 := by
    have := toNat_shrs_W hk (k := 31) (by decide)
    rw [show k / 2 ^ 31 = 0 by omega] at this
    exact this
  have h2 : shru (W 0) 25 = W 0 := by decide
  have h3 : add32 (W k) (W 0) = W k := by rw [add32_W (by omega)]; rfl
  have h4 := toNat_shrs_W hk (k := 7) (by decide)
  simp only [cdivS, h1, h2, h3]
  exact h4

theorem sv_min32_le (x y : BitVec 64) : sv (min32 x y) ≤ sv x := by
  simp only [min32]
  split <;> rename_i h
  · rw [sv_r32]
  · simp only [PTX.compare] at h
    rw [sv_r32]
    rw [show toSigned 32 (r32 x) = sv x from sv_r32 x,
      show toSigned 32 (r32 y) = sv y from sv_r32 y] at h
    simp only [decide_eq_true_eq] at h
    omega

/-- **The tile's blocks are at most the used length's blocks plus one.** -/
theorem r28_le (v : V) {k : Nat} (hu : v.ukw = W k) (hk : k < 2 ^ 31 - 256) :
    sv (setup p L g v).r28 ≤ (k / 128 : Nat) + 1 := by
  have h1 := sv_min32_le
    (add32 (cdivS v.ukw) (sel (cdivP v.ukw) (i32 1) (i32 0)))
    (add32 (cdivS (addi (add32 (add32 (shl v.co.row 8) v.ukw) (sub32 v.sc.c0 v.sc.c1)) 256))
      (sel (cdivP (addi (add32 (add32 (shl v.co.row 8) v.ukw) (sub32 v.sc.c0 v.sc.c1)) 256))
        (i32 1) (i32 0)))
  have h2 : sv (add32 (cdivS v.ukw) (sel (cdivP v.ukw) (i32 1) (i32 0))) ≤
      (k / 128 : Nat) + 1 := by
    rw [hu, cdivS_W (by omega)]
    cases cdivP (W k)
    · rw [show sel false (i32 1) (i32 0) = W 0 from rfl, add32_W (by omega), sv_W (by omega)]
      omega
    · rw [show sel true (i32 1) (i32 0) = W 1 from rfl, add32_W (by omega), sv_W (by omega)]
      push_cast; omega
  simp only [setup]
  exact le_trans h1 h2


theorem setup_r35 (v : V) : (setup p L g v).r35 =
    or32 (add32 (andi (shru (tidW L g) 3) 7) (andi (shl (tidW L g) 3) 56))
      (sel (scmpi .gt .s (setup p L g v).r28 0) (shl (addi (setup p L g v).r28 (-1)) 7)
        (i32 0)) := by
  simp only [setup]

/-- **The first block's rows are below `2 ^ 31`.** -/
theorem row0_prime (hp : Pre p L m) {v v0 : V} (hsu : v.su = setup p L g v0) {k : Nat}
    (hu : v0.ukw = W k) (hk : k + 256 < 2 ^ 31) (it : Fin 2) :
    (row0 p L g v .prime it).toNat < 2 ^ 31 := by
  have hB := r28_le (p := p) (L := L) (g := g) v0 hu (by omega)
  have hB' := r28_gt p L g v0
  obtain ⟨l, hl, hadd, -⟩ := lane_W hp g
  have hit := it.isLt
  show (add32 v.su.r35 (shl (i32 ((it.val : Nat) : Int)) 6)).toNat < 2 ^ 31
  rw [hsu, setup_r35, hadd, it_W]
  generalize (setup p L g v0).r28 = b at hB hB'
  rw [scmpi_gt_s _ (by decide) (by decide)]
  by_cases hc : (0 : Int) < sv b
  · simp only [hc, decide_true, sel, ↓reduceIte]
    have h1 := sv_addi_neg1 b (by omega)
    rw [word_of_sv (x := addi b (-1)) (trunc32_lt (r32 b + i32 (-1))) (by omega),
      show (7 : Int) = ((7 : Nat) : Int) from rfl,
      shl_W (by norm_num) (by norm_num; omega), show (2 : Nat) ^ 7 = 128 by norm_num,
      or_lane hl (by omega), add32_W (by omega), toNat_W (by omega)]
    omega
  · simp only [hc, decide_false, Bool.false_eq_true, sel, ↓reduceIte]
    rw [show i32 0 = W (0 * 128) from rfl, or_lane hl (by omega), add32_W (by omega),
      toNat_W (by omega)]
    omega

/-- **A later block's rows are below `2 ^ 31`.** -/
theorem row0_later (hp : Pre p L m) {v v0 : V} (hsu : v.su = setup p L g v0) {k r : Nat}
    (hu : v0.ukw = W k) (hk : k + 256 < 2 ^ 31) (h56 : v.r56 = addi v.su.r28 (-2))
    (hr : v.rnd = W r) (hr2 : (r : Int) + 2 ≤ sv v.su.r28) {per : Per} (hper : per ≠ .prime)
    (it : Fin 2) : (row0 p L g v per it).toNat < 2 ^ 31 := by
  have hB := r28_le (p := p) (L := L) (g := g) v0 hu (by omega)
  rw [← hsu] at hB
  obtain ⟨l, hl, hadd, hor⟩ := lane_W hp g
  have hit := it.isLt
  have hs56 : sv v.r56 = sv v.su.r28 - 2 := by
    have h := sv_spec v.su.r28
    simp only [sv] at hr2 h ⊢
    rw [h56]; exact Math.toSigned_addi _ _ (by omega) (by omega)
  have hsr : sv v.rnd = r := by rw [hr]; exact sv_W (by omega)
  have hsub : sv (sub32 v.r56 v.rnd) = sv v.su.r28 - 2 - r := by
    have h := sv_spec v.su.r28
    simp only [sv] at hs56 hsr hr2 hB h ⊢
    rw [Math.toSigned_sub32 _ _ (by omega) (by omega)]
    omega
  have hw : sub32 v.r56 v.rnd = W (sv v.su.r28 - 2 - r).toNat := by
    rw [word_of_sv (x := sub32 v.r56 v.rnd) (trunc32_lt (r32 v.r56 - r32 v.rnd)) (by omega), hsub]
  have hsh : shl (sub32 v.r56 v.rnd) 7 = W ((sv v.su.r28 - 2 - r).toNat * 128) := by
    rw [hw, show (7 : Int) = ((7 : Nat) : Int) from rfl, shl_W (by norm_num) (by norm_num; omega)]
    norm_num
  cases per
  · exact absurd rfl hper
  · show (add32 (add32 (or32 (andi (shru (tidW L g) 3) 7) (andi (shl (tidW L g) 3) 56))
      (shl (sub32 v.r56 v.rnd) 7)) (shl (i32 ((it.val : Nat) : Int)) 6)).toNat < 2 ^ 31
    rw [hor, hsh, it_W, add32_W (by omega), add32_W (by omega), toNat_W (by omega)]
    omega
  · show (add32 (or32 (or32 (andi (shru (tidW L g) 3) 7) (andi (shl (tidW L g) 3) 56))
      (shl (sub32 v.r56 v.rnd) 7)) (shl (i32 ((it.val : Nat) : Int)) 6)).toNat < 2 ^ 31
    rw [hor, hsh, it_W, or_lane hl (by omega), add32_W (by omega), toNat_W (by omega)]
    omega

end Rows

/-! ## The page-table loads' facts -/

section PgFacts
open PTX.Kernels.TmlFa4Fwd.Proof.Loader
variable {m : Mem0} {X : Execution} {S : CollSched L} {b0 : Bool}

theorem chosen_ref {m : Mem0} (hp : Pre p L m) {d : D} {ns nv : Nat}
    (hF : Fits p L g (toE d) ns nv) (hs : siteE (decide (d.v.qp = i32 0)) d.site = .ready 0) :
    chosen d.v.sc = chosen1 p (g / L.block) ∧ ∃ i, chosen d.v.sc = W i ∧ i + 1 ≤ p.batch := by
  have hce : Epilogue.chosen (toE d) = chosen d.v.sc := rfl
  have hF' := hF
  simp only [Fits, toE, hs] at hF'
  obtain ⟨R, bal, hC, -, -⟩ := hF'
  obtain ⟨i, hi, hib⟩ := chosen_W hp hC
  obtain ⟨⟨hPk, -, hgx, -, hbal, -⟩, -⟩ := hC
  obtain ⟨rfl, rfl, -⟩ := picked_eq hp hPk
  refine ⟨?_, i, hce ▸ hi, hib⟩
  simp only [chosen, chosen1, chosenV, bal1, endR1]
  rw [show d.v.sc.bal = _ from hbal, show d.v.sc.gx = _ from hgx]

theorem wRn_le_sv {b : BitVec 64} (h2 : 2 ≤ sv b) : (wRn b : Int) ≤ sv b - 1 := by
  have h := sv_addi_neg1 b (by omega)
  unfold wRn
  omega

theorem chosen_vRef : chosen (vRef p L g).sc = chosen1 p (g / L.block) := by
  simp only [vRef, schedRef, chosen, chosen1, chosenV, bal1, endR1]

theorem setup_rd11 (v : V) : (setup p L g v).rd11 = ptRow p v := by
  simp only [setup, ptRow]

theorem ukv_W {m : Mem0} (hp : Pre p L m) {i : Nat} (hi : i < p.batch) :
    Mma.ukv p (W i) = W (p.kLength i) := by
  have := batch_lt hp
  simp only [Mma.ukv, r32_W (show i < 2 ^ 32 by omega), toNat_W (show i < 2 ^ 64 by omega)]

/-- **At a page-table load** the chosen request, the tile's page-table row, the used-K word and
the row's range are the reference ones (for `Rd.page_read`). -/
theorem pg_facts (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hI : InputWords p X) (hU : UsedK p X)
    (hS : Follows L S (.loader b0) (ldColl p L X) (ldTotal p L)) (hg : g < L.threads)
    (hr : Role.ofWarp (Thread.warp L g) = .loader b0) {k : Nat} {d : D}
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.loader b0, d⟩)))
    (hrb : RecvBefore L X S g k) (hk : k < (X.tr g).length) {per : Per} {it : Fin 2}
    (hs : d.site = .pgLd per it) :
    ∃ b, b < p.batch ∧ chosen d.v.sc = W b ∧ (per = .prime → d.v.su.rd11 = ptRow p d.v) ∧
      d.v.ukw = W (p.kLength b) ∧ (row0 p L g d.v per it).toNat < 2 ^ 31 := by
  have hF := linv hp hX hI hU hS hg hr k d hk.le hσ hk hrb
  have hb : (bc d.site).isSome = true := by rw [hs]; rfl
  obtain ⟨-, f2, f3, ⟨r1, r2⟩, f5, f6⟩ := (lfits_blk hb).mp hF
  obtain ⟨hch1, i, hi, hib⟩ := chosen_ref hp f2 (siteE_blk _ hb)
  have hvu : (vRef p L g).ukw = W (p.kLength i) := by
    show Mma.ukv p (chosen1 p (g / L.block)) = _
    rw [← hch1, hi, ukv_W hp (by omega)]
  have hkl := (hp.lengths i (by omega)).2.2
  refine ⟨i, by omega, hi, fun _ => ?_, by rw [f6, ← hch1, hi, ukv_W hp (by omega)], ?_⟩
  · rw [f3, setup_rd11]
    simp only [ptRow]
    rw [chosen_vRef, hch1]
  · cases per
    · exact row0_prime hp f3 hvu hkl it
    · rw [hs] at r2
      simp only [RoundsB, bc] at r2
      obtain ⟨r, h1, h2, h3, -⟩ := r2
      have h4 := wRn_le_sv h2
      have h5 : (r : Int) + 2 ≤ sv d.v.su.r28 := by omega
      exact row0_later hp f3 hvu hkl (f5 (by rw [hs]; simp [bc])) h1 h5 (by simp) it
    · rw [hs] at r2
      simp only [RoundsB, bc] at r2
      obtain ⟨r, h1, -, h3, -⟩ := r2
      have h28 := r28_gt p L g (vRef p L g)
      rw [← f3] at h28
      have := sv_addi_neg1 d.v.su.r28 h28
      exact row0_later hp f3 hvu hkl (f5 (by rw [hs]; simp [bc])) h1 (by omega) (by simp) it

/-- A page-table read returns the launch's page word (`Rd.page_read` with `Local.pageWords`). -/
@[expose] def PageRead (p : Params) (L : Launch) (X : Execution) (g : Nat) (b0 : Bool) : Prop :=
  ∀ {k : Nat} {d : D},
    Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.loader b0, d⟩)) →
    ∀ {e : Event}, X.get (g, k) = some e → ∀ {per : Per} {it : Fin 2}, d.site = .pgLd per it →
    ∀ {b : Nat}, b < p.batch → chosen d.v.sc = W b →
    (per = .prime → d.v.su.rd11 = ptRow p d.v) → d.v.ukw = W (p.kLength b) →
    (row0 p L g d.v per it).toNat < 2 ^ 31 → ∀ {a : Acc} {bs : List (Option Byte)},
    e.kind = .rd a bs →
    rebuild 3 bs = .ok (.bits 32 (BitVec.ofNat 64 (p.page b ((row0 p L g d.v per it).toNat / 16))))

theorem pageSite_word (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hS : Follows L S (.loader b0) (ldColl p L X) (ldTotal p L)) (hg : g < L.threads)
    (hr : Role.ofWarp (Thread.warp L g) = .loader b0) (hpr : PageRead p L X g b0) :
    ReadsWord p L X S g b0 PageSite := by
  intro k d e hσ hrb he hs a bs hk v hv
  obtain ⟨per, it, hs⟩ := hs
  have hlen := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨b, hb, hch, hrd, hu, hr0⟩ := pg_facts hp hX (Local.inputWords hp hX)
    (fun g k pc b bs hb he => Local.usedKWords hp hX g k pc b bs hb he) hS hg hr hσ hrb hlen hs
  rw [hpr hσ he hs hb hch hrd hu hr0 hk] at hv
  cases hv; exact ⟨_, rfl⟩


/-- **The loader warps keep their lanes**, given that the lane's `.local` stack reads return
32-bit words (`Rd.stack_read_word`) and the page-table reads the page words (`Rd.page_read` with
`Local.pageWords`). -/
theorem keepsAtR' (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hS : Follows L S (.loader b0) (ldColl p L X) (ldTotal p L)) (hg : g < L.threads)
    (hr : Role.ofWarp (Thread.warp L g) = .loader b0)
    (hst : ReadsWord p L X S g b0 StackSite) (hpr : PageRead p L X g b0) :
    KeepsAtR p L X S g (.loader b0) :=
  keepsAtRW hp hX hS hg hr hst (pageSite_word hp hX hS hg hr hpr)


/-- **The loader warps keep their lanes.** -/
theorem keepsAtR (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hS : Follows L S (.loader b0) (ldColl p L X) (ldTotal p L)) (hg : g < L.threads)
    (hr : Role.ofWarp (Thread.warp L g) = .loader b0) : KeepsAtR p L X S g (.loader b0) :=
  keepsAtR' hp hX hS hg hr
    (by
      intro k d e hσ _ he hs a bs hk v hv
      exact Rd.stack_read_word hp hX hσ he hs hk hv)
    (by
      intro k d hσ e he per it hs b hb hch hrd hu hr0 a bs hk
      exact Rd.page_read hp hX (Local.pageWords hp hX) hσ he hs hb hch hrd hu hr0 hk)

end PgFacts

/-! ## The round counter before the warm rounds -/

section Rnd
open PTX.Kernels.TmlFa4Fwd.Proof.Loader
variable {m : Mem0} {X : Execution}

/-- The sites of the first pass, the request's reads and the first block (where the round
counter is still the initial zero). -/
@[expose] def pre1 : Site → Prop
  | .setmax | .q0 | .q1 | .uk => True
  | .word k | .down k | .up k _ | .total k => k.late = false
  | .vote l | .pre l | .tiles l => l = false
  | s => bc s = some .prime

theorem scan_rnd {d d' : D} {e : Event} (hs : ScanSite d.site)
    (hn : succ p L g w d e = some (some d')) :
    d'.v.rnd = d.v.rnd ∧ (pre1 d'.site → pre1 d.site) := by
  rcases d with ⟨s, v, kk⟩
  obtain ⟨pc, kind⟩ := e
  cases s <;> simp only [ScanSite] at hs
  all_goals (cases kind <;> simp only [succ, reduceCtorEq] at hn)
  all_goals (try (split at hn))
  all_goals (try simp only [word32] at hn)
  all_goals (try (split at hn))
  all_goals simp only [Option.some.injEq, reduceCtorEq] at hn
  all_goals (try subst hn)
  all_goals simp only [scAt, D.mk', afterTotal, loopHead, scanExit, D.ite]
  all_goals (repeat' split)
  all_goals simp_all [pre1, bc, Epilogue.Scan.late, loopOf, scanLate]

theorem not_pre1_pgEnter (d : D) (per : Per) (it : Fin 2) (hper : per ≠ .prime) :
    ¬ pre1 (pgEnter p L g d per it).site := by
  unfold pgEnter D.iteS
  split <;> cases per <;> simp_all [pre1, bc]

theorem not_pre1_passStart (d : D) : ¬ pre1 (passStart p L g true d).site := by
  simp only [passStart, D.ite, scAt, D.mk', ↓reduceIte]
  split <;> simp [pre1, Epilogue.Scan.late]

theorem not_pre1_afterTail (d : D) : ¬ pre1 (afterTail p L g d).site := by
  rw [afterTail_eq]
  cases scmp .ge .s (warmRounds d.v) d.v.su.r31
  · rw [iteS_neg rfl (pgEnter_k _ _ _)]; exact not_pre1_pgEnter _ _ _ (by simp)
  · rw [iteS_pos rfl (passStart_k _ _)]; exact not_pre1_passStart _

theorem not_pre1_afterWarm (d : D) : ¬ pre1 (afterWarm p L g w d).site := by
  rw [afterWarm_eq]
  cases (not14 w || !(scmpi .gt .s d.v.su.r28 10 && scmpi .lt .s d.v.su.r29 0))
  · rw [iteS_neg rfl rfl]; simp [pre1, bc]
  · rw [iteS_pos rfl (afterTail_k _)]; exact not_pre1_afterTail _

theorem not_pre1_end {d d' : D} {e : Event} (hb : (bc d.site).isSome = true)
    (hx : blkEnd d.site = true) (hn : succ p L g w d e = some (some d')) :
    ¬ pre1 d'.site ∨ (d'.v.rnd = d.v.rnd ∧ bc d'.site = bc d.site) := by
  rcases d with ⟨s, v, kk⟩
  cases s <;> simp only [blkEnd, decide_eq_true_eq, Bool.false_eq_true] at hx
  case arrive per b =>
    subst hx
    simp only [succ, Option.some.injEq] at hn
    subst hn
    left
    cases per
    · show ¬ pre1 (afterPrime p L g w _).site
      rw [afterPrime_eq]
      cases scmpi .lt .s v.su.r28 2
      · rw [iteS_neg rfl (pgEnter_k _ _ _)]; exact not_pre1_pgEnter _ _ _ (by simp)
      · rw [iteS_pos rfl (afterWarm_k _)]; exact not_pre1_afterWarm _
    · show ¬ pre1 (warmEnd p L g w _).site
      rw [warmEnd_eq]
      cases scmp .ne .b (addi v.rnd 1) (warmRounds v)
      · rw [iteS_neg rfl (afterWarm_k _)]; exact not_pre1_afterWarm _
      · rw [iteS_pos rfl (pgEnter_k _ _ _)]; exact not_pre1_pgEnter _ _ _ (by simp)
    · show ¬ pre1 (steadyEnd p L g _).site
      rw [steadyEnd_eq]
      cases scmp .lt .s (addi v.rnd 1) v.su.r31
      · rw [iteS_neg rfl (passStart_k _ _)]; exact not_pre1_passStart _
      · rw [iteS_pos rfl (pgEnter_k _ _ _)]; exact not_pre1_pgEnter _ _ _ (by simp)
  case te t i =>
    obtain ⟨ht, hi⟩ := hx
    have : t = 6 := Fin.ext ht
    subst this
    have : i = 2 := Fin.ext hi
    subst this
    obtain ⟨pc, kind⟩ := e
    cases kind <;> simp only [succ, reduceCtorEq] at hn
    simp only [Option.some.injEq] at hn
    split at hn
    · simp only [teElected, six_ne, ↓reduceIte] at hn
      subst hn
      right; exact ⟨rfl, rfl⟩
    · simp only [teNext] at hn
      subst hn
      left
      simp only [six_ne, ↓reduceIte]
      exact not_pre1_afterTail _
  case tc t c =>
    obtain ⟨ht, hc⟩ := hx
    have : t = 6 := Fin.ext ht
    subst this
    have : c = 1 := Fin.ext hc
    subst this
    simp only [succ, Option.some.injEq, Fin.isValue, Fin.val_one, one_ne_zero,
      ↓reduceIte] at hn
    subst hn
    left; exact not_pre1_afterTail _

/-- **A step into a first-pass or first-block site comes from one and keeps the round.** -/
theorem rnd_step {d d' : D} {e : Event} (hn : succ p L g w d e = some (some d'))
    (h' : pre1 d'.site) : pre1 d.site ∧ d'.v.rnd = d.v.rnd := by
  by_cases hs : ScanSite d.site
  · obtain ⟨h1, h2⟩ := scan_rnd hs hn; exact ⟨h2 h', h1⟩
  cases hb : (bc d.site).isSome
  · rcases d with ⟨site, v, kk⟩
    obtain ⟨pc, kind⟩ := e
    cases site <;> simp only [ScanSite, not_true_eq_false] at hs <;>
      simp only [bc, Option.isSome, Bool.true_eq_false] at hb
    case setmax =>
      simp only [succ, Option.some.injEq] at hn; subst hn
      refine ⟨trivial, ?_⟩
      simp only [passStart, D.ite, scAt, D.mk', Bool.false_eq_true, ↓reduceIte]
      split <;> rfl
    case uk =>
      cases kind <;> simp only [succ, reduceCtorEq] at hn
      split at hn <;> simp only [word32, reduceCtorEq] at hn
      split at hn <;> simp only [Option.some.injEq, reduceCtorEq] at hn
      subst hn
      exact ⟨trivial, (pgEnter_props _ _ _).2.2.1⟩
    case tiles l =>
      cases kind <;> simp only [succ, reduceCtorEq] at hn
      split at hn <;> try simp at hn
      cases l
      · simp only [Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff,
          Option.some.injEq, exists_eq_right] at hn
        refine ⟨rfl, ?_⟩
        simp only [afterTiles] at hn
        split at hn <;> try (simp at hn; done)
        split at hn <;> try (simp at hn; done)
        simp only [Option.some.injEq] at hn
        subst hn
        simp only [D.ite]; split <;> rfl
      · simp only [↓reduceIte, Option.some.injEq] at hn
        subst hn
        simp [pre1, bc] at h'
    all_goals exfalso
    all_goals (try simp only [succ, dwNext, toExit, D.ite, D.mk'] at hn)
    all_goals (repeat' split at hn)
    all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
    all_goals (try subst hn)
    all_goals simp [pre1, bc] at h'
  · have hblk : ∀ {d1 d2 : D}, (bc d1.site).isSome = true → bc d2.site = bc d1.site →
        pre1 d2.site → pre1 d1.site := by
      intro d1 d2 h1 h2 h3
      have e : ∀ {s : Site}, (bc s).isSome = true → (pre1 s ↔ bc s = some .prime) := by
        intro s hs; cases s <;> simp_all [pre1, bc]
      exact (e h1).mpr (h2 ▸ (e (h2 ▸ h1)).mp h3)
    cases hx : blkEnd d.site
    · obtain ⟨-, -, h3, h4, -⟩ := blk_step hb hx hn
      exact ⟨hblk hb h4 h', h3⟩
    · rcases not_pre1_end hb hx hn with h | ⟨h3, h4⟩
      · exact absurd h' h
      · exact ⟨hblk hb h4 h', h3⟩

/-- **The round counter is zero in the first pass and the first block.** -/
theorem rinv {b0 : Bool} :
    ∀ k (d : D), k ≤ (X.tr g).length →
      Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.loader b0, d⟩)) →
      pre1 d.site → d.v.rnd = 0 := by
  refine Thread.lift (R := Thread.roleCtl p L) (i := .loader b0)
    (fun d _ => pre1 d.site → d.v.rnd = 0) ?_ ?_
  · intro k s e _ _ _ _
    rfl
  · intro k d e d' _ hP _ hn h'
    obtain ⟨h1, h2⟩ := rnd_step hn h'
    rw [h2]; exact hP h1

end Rnd

/-! ## The loader's body facts -/

section Body
open PTX.Kernels.TmlFa4Fwd.Proof.Loader
variable {m : Mem0} {X : Execution} {S : CollSched L} {b0 : Bool}

theorem two_le_of {x : BitVec 64} {r : Nat} (h3 : (r : Int) < sv (addi x (-1)))
    (h5 : sv (addi x (-1)) = sv x - 1) : 2 ≤ sv x := by omega

/-- The block of a period. -/
@[expose] def blkOf : Per → Blk
  | .prime => .prime
  | .warm => .warm
  | .steady => .steady

theorem perOf_bc {s : Site} {per : Per} (h : perOf s = some per) :
    bc s = some (blkOf per) ∧ inBlk s ≤ 2 ∧
      ∀ v, s = .slot per v → inBlk s = if v then 1 else 0 := by
  cases s <;> simp only [perOf, reduceCtorEq, Option.some.injEq] at h <;> subst h <;>
    rename_i a <;> cases a <;> simp [bc, blkOf, inBlk] <;> split <;> simp

theorem r32_W' {n : Nat} (h : n < 2 ^ 32) : (r32 (W n)).toNat = n := by
  rw [r32_W h, toNat_W (by omega)]

/-- **The loader's body facts** (`BodyAt`): at its K/V-loop states the tile's setup and the
chosen request are the reference ones, the round is in range, and at a slot wait the lane's
collectives are the first pass's and 32 per earlier packet. -/
theorem body_at (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hS : Follows L S (.loader b0) (ldColl p L X) (ldTotal p L)) (hg : g < L.threads)
    (hr : Role.ofWarp (Thread.warp L g) = .loader b0) : BodyAt p L X S g b0 := by
  intro k d hk hσ hrb hper
  have hU : UsedK p X := fun g k pc b bs hb he => Local.usedKWords hp hX g k pc b bs hb he
  have hF := linv hp hX (Local.inputWords hp hX) hU hS hg hr k d hk.le hσ hk hrb
  obtain ⟨per, hpe⟩ := Option.ne_none_iff_exists'.mp hper
  obtain ⟨hbc, hib, hsl⟩ := perOf_bc hpe
  have hb : (bc d.site).isSome = true := by rw [hbc]; rfl
  obtain ⟨-, f2, f3, ⟨r1, r2⟩, -, -⟩ := (lfits_blk hb).mp hF
  have h28 := r28_gt p L g (vRef p L g)
  rw [← f3] at h28
  rw [hbc] at r2
  refine ⟨f3, (chosen_ref hp f2 (siteE_blk _ hb)).1, ?_, ?_⟩
  · unfold RndOk
    rw [hpe]
    cases per
    · have h0 := rinv (p := p) (L := L) (X := X) (g := g) k d hk.le hσ (by
        rcases d with ⟨site, v, kk⟩
        simp only at hbc ⊢
        cases site <;> simp_all [pre1, bc, blkOf])
      rw [h0]; rfl
    · simp only [RoundsB, blkOf] at r2
      obtain ⟨r, h1, h2, h3, -⟩ := r2
      rw [h1, warmRounds_eq r1, r32_W' (by have := wRn_le d.v.su.r28; omega),
        r32_W' (by have := wRn_le d.v.su.r28; omega)]
      exact h3
    · simp only [RoundsB, blkOf] at r2
      obtain ⟨r, h1, h2, h3, -⟩ := r2
      have hs := sv_spec (addi d.v.su.r28 (-1))
      have hw : d.v.su.r31 = W (sv (addi d.v.su.r28 (-1))).toNat := by
        rw [r1]; exact word_of_sv (x := addi d.v.su.r28 (-1))
          (trunc32_lt (r32 d.v.su.r28 + i32 (-1))) (by omega)
      rw [h1, warmRounds_eq r1, hw]
      have h9 := wRn_le d.v.su.r28
      generalize wRn d.v.su.r28 = wr at h2 h9 ⊢
      generalize sv (addi d.v.su.r28 (-1)) = sw at h3 hs ⊢
      rw [r32_W' (by omega), r32_W' (by omega), r32_W' (by omega)]
      omega
  · intro per' v hs
    rw [hs] at hpe hsl
    simp only [perOf, Option.some.injEq] at hpe
    subst hpe
    have hi := hsl v rfl
    have hpk : pktSh d.site = 0 := by rw [hs]; rfl
    rw [hpk, Nat.sub_zero] at f2
    have hF' := f2
    simp only [Fits, toE, siteE_blk _ hb] at hF'
    obtain ⟨R, bal, ⟨⟨hPk, -⟩, hns, hnv⟩, -⟩ := hF'
    obtain ⟨rfl, rfl, -⟩ := picked_eq hp hPk
    have hv : votes p (g / L.block) false = true := by simp [votes, hPk.2.2.1]
    have hpl : passLen p (g / L.block) false =
        7 * (endR p (g / L.block) false + 1) + 1 +
          selN (balv p (g / L.block) false (endR p (g / L.block) false)) := by
      simp only [passLen, hv, ↓reduceIte]; omega
    have r2' : RoundsB (some (blkOf per')) (if v then 1 else 0) d.v (cmc X g k) := by
      rw [← hi]
      rw [hs] at r2; exact r2
    have hnc : cmc X g k = donePk per' v (r32 d.v.rnd).toNat := by
      cases per'
      · simp only [RoundsB, blkOf] at r2'
        rw [r2']; cases v <;> simp [donePk]
      · simp only [RoundsB, blkOf] at r2'
        obtain ⟨r, h1, -, h3, h4⟩ := r2'
        rw [h4, h1, r32_W' (by have := wRn_le d.v.su.r28; omega)]
        cases v <;> simp [donePk]
      · simp only [RoundsB, blkOf] at r2'
        obtain ⟨r, h1, h2, h3, h4⟩ := r2'
        have h5 := sv_addi_neg1 d.v.su.r28 h28
        have hs := sv_spec (addi d.v.su.r28 (-1))
        rw [w0_of (two_le_of h3 h5)] at h4
        rw [h4, h1]
        generalize wRn d.v.su.r28 = wr at h2 h4 ⊢
        generalize sv (addi d.v.su.r28 (-1)) = sw at h3 hs h5
        rw [r32_W' (by omega)]
        cases v <;> simp only [donePk, reduceCtorEq, ↓reduceIte, Bool.false_eq_true] <;> omega
    rw [colls_eq, hpl, hnc.symm]
    have hle : 32 * cmc X g k ≤ shc X g k := by
      obtain ⟨f1, -⟩ := (lfits_blk hb).mp hF
      rw [hpk] at f1; omega
    omega

end Body

/-! ## The drain's Q parity -/

section Drain
open PTX.Kernels.TmlFa4Fwd.Proof.Loader
variable {m : Mem0} {X : Execution} {S : CollSched L} {b0 : Bool}

/-- The return of a pass picks a tile exactly after the second pass. -/
theorem exit_picks (hp : Pre p L m) {d : Epilogue.D} {l : Bool} {ns nv : Nat}
    (hF : Fits p L g d ns nv) (hs : d.site = .exit l) : picks p (g / L.block) = l := by
  simp only [Fits, hs] at hF
  obtain ⟨n0, v0, hP, R, hE, h⟩ := hF
  obtain ⟨-, h2⟩ := passStart_pos hp hP
  cases l
  · obtain rfl := endR_eq hp hE
    rcases h with ⟨hgx, -, -⟩ | ⟨bal, hB, hgx, -, -, hnp⟩
    · have hv : votes p (g / L.block) false = false := by simp [votes, hgx]
      simp [picks, hv]
    · cases hk : picks p (g / L.block)
      · rfl
      · exfalso
        apply hnp rfl
        obtain rfl := hB.unique (balOf_balv _)
        simp only [picks, Bool.and_eq_true] at hk
        exact ⟨end_endR hp, balOf_balv _, hgx, hk.2⟩
  · exact h2 rfl

/-- **At the drain's waits the Q parity is reset exactly when the first pass picked a tile.** -/
theorem drainPick (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hS : Follows L S (.loader b0) (ldColl p L X) (ldTotal p L)) (hg : g < L.threads)
    (hr : Role.ofWarp (Thread.warp L g) = .loader b0) :
    ∀ k (d : D), k < (X.tr g).length →
      Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.loader b0, d⟩)) →
      RecvBefore L X S g k → ((∃ i, d.site = .dw i) ∨ d.site = .dq) →
      (d.v.qp = 0 ↔ picks p (g / L.block) = true) := by
  intro k d hk hσ hrb hs
  have hU : UsedK p X := fun g k pc b bs hb he => Local.usedKWords hp hX g k pc b bs hb he
  have hF := linv hp hX (Local.inputWords hp hX) hU hS hg hr k d hk.le hσ hk hrb
  have h0 : d.site ≠ .setmax ∧ (bc d.site).isSome = false ∧
      (toE d).site = .exit (decide (d.v.qp = i32 0)) := by
    rcases hs with ⟨i, hs⟩ | hs <;> rw [toE, hs] <;> simp [bc, siteE]
  obtain ⟨-, hFit, -, -, -⟩ := (lfits_off h0.1 h0.2.1).mp hF
  have := exit_picks hp hFit h0.2.2
  rw [this, show i32 0 = (0 : BitVec 64) by decide]
  simp

end Drain

end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceScanLd
