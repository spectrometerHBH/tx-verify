-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Loader.Machine
public import Kernels.InklingRelDecode.Proof.Lib.Word32
public import Kernels.InklingRelDecode.Proof.Lib.RescaleSkip
public import Kernels.InklingRelDecode.Proof.Iface.Objects
import Kernels.InklingRelDecode.Proof.Common.Export.V5Ops
import Kernels.InklingRelDecode.Proof.Lib.TcOperands
import Lemmas.V5.Core.Values
import Kernels.InklingRelDecode.Proof.Cert.Shard4
import Tactics.KernelRfl
public import Kernels.InklingRelDecode.Proof.Lib.Frame5
public import Lemmas.V5.Machine
public import Lemmas.V5.Progress.Warp
public import Kernels.InklingRelDecode.Proof.Contracts
import Mathlib.Tactic.FinCases
public import Kernels.InklingRelDecode.Proof.Lib.Strict5
public import Kernels.InklingRelDecode.Proof.Lib.WarpVisits
import Lemmas.V5.Arith
import Lemmas.V5.Core.Tmpl
import Lemmas.V5.Core.Exec

/-! ## Loader.Ledger -/

section

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Loader
open PTX PTX.Proof

/-- Elections completed in the current iteration, including elections the lane lost. -/
@[expose] def Site.elections : Site → Nat
  | .warpBar p | .elect p => p.val
  | .copy p _ => p.val + 1
  | .page true => 2
  | _ => 0

/-- The last election of the iteration crosses the loop back edge at the last copy
or, for a non-elected lane, directly at the election. -/
@[expose] def completedPairs (p : Fin 4) : Nat := if p.val = 3 then 4 else 0

theorem elections_finishPair (d : D) (p : Fin 4) :
    completedPairs p + (finishPair d p).site.elections = p.val + 1 := by
  fin_cases p <;> try rfl
  change 4 + (if _ then Site.endBar else .poll).elections = 4
  split <;> rfl

theorem elections_after_elect {L : Launch} {g mk inst lead : Nat} (d : D) (p : Fin 4)
    (nextD : D) (hn : next L g { d with site := .elect p }
      ⟨(Site.elect p).pc, .elect mk inst lead⟩ = some (some nextD)) :
    (if laneOf L g ≠ lead then completedPairs p else 0) + nextD.site.elections = p.val + 1 := by
  by_cases hl : laneOf L g = lead
  · simp [next, hl] at hn
    subst nextD
    simp [hl, Site.elections]
  · simp [next, hl] at hn
    subst nextD
    simpa [hl] using elections_finishPair {d with site := .elect p} p

end PTX.Kernels.InklingRelDecode.Proof.Loader

end
end

/-! ## Loader.Measure -/

section

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Loader
open PTX PTX.Proof

noncomputable section

/-- At a poll, the 32-bit counter can wrap before reaching the limit. The distance
in the register's arithmetic decreases even across that wrap. -/
@[expose] def iterationsLeft (i n : Value) : Nat :=
  ((bits n).toNat + 2 ^ 32 - (bits i).toNat) % 2 ^ 32

theorem bits_lt (v : Value) : (bits v).toNat < 2 ^ 32 := by
  simp only [bits, Ref.Loader.bits, truncBits, BitVec.toNat_ofNat]
  omega

theorem iterationsLeft_inc (i n : Value) (h : bits i ≠ bits n) :
    iterationsLeft (.bits 32 (truncBits 32 (bits i + 1))) n + 1 = iterationsLeft i n := by
  have hi := bits_lt i
  have hn := bits_lt n
  have hne : (bits i).toNat ≠ (bits n).toNat := fun he => h (BitVec.eq_of_toNat_eq he)
  have hinc : (bits (.bits 32 (truncBits 32 (bits i + 1)))).toNat =
      ((bits i).toNat + 1) % 2 ^ 32 := by
    generalize bits i = x
    change (truncBits 32 (truncBits 32 (x + 1))).toNat = _
    simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add,
      show (1 : BitVec 64).toNat = 1 by rfl]
    omega
  simp only [iterationsLeft, hinc]
  omega

/-- Positions within an iteration. A failed poll is the only self edge. -/
@[expose] def Site.position : Site → Nat
  | .poll => 0 | .readyBar => 1 | .arrive => 2 | .page false => 3 | .page true => 12
  | .warpBar p => 4 + 4 * p.val + p.val / 2
  | .elect p => 5 + 4 * p.val + p.val / 2
  | .copy p s => 6 + 4 * p.val + p.val / 2 + (if s then 1 else 0)
  | _ => 0

theorem position_bound (s : Site) : s.position < 21 := by
  cases s with
  | warpBar p | elect p => fin_cases p <;> decide
  | copy p b => fin_cases p <;> cases b <;> decide
  | page b => cases b <;> decide
  | _ => decide

@[expose] def measure (d : D) : Nat :=
  match d.site with
  | .dec => 22 * 2 ^ 32 + 6 | .first => 22 * 2 ^ 32 + 5
  | .second => 22 * 2 ^ 32 + 4 | .beginBar => 22 * 2 ^ 32 + 3
  | .endBar => 2 | .inc => 1 | .dispatch => 0
  | s => 22 * iterationsLeft d.counter d.limit + (21 - s.position)

end
end PTX.Kernels.InklingRelDecode.Proof.Loader

end
end

/-! ## Loader.Nc -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Loader
open PTX

/-- No event payload stops an active Loader fragment. -/
public theorem no_stop {L g d e} (live : d.site ≠ .dispatch) :
    next L g d e ≠ some none := by
  intro stop
  cases hs : d.site <;> simp only [next,hs] at stop
  all_goals try unfold readResult at stop
  all_goals repeat' first
    | contradiction | (solve | cases stop) | (solve | simp [hs] at live) | split at stop
  all_goals rename_i bs _; cases h : (rebuild 3 bs).toOption <;> simp [h] at stop

end PTX.Kernels.InklingRelDecode.Proof.Loader

end

/-! ## Loader.Ref -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Loader
open PTX PTX.Proof

/-- The four packet pairs all execute at the same counter. -/
@[expose] def Site.inLoop : Site → Bool
  | .poll | .readyBar | .arrive | .page _ | .warpBar _ | .elect _ | .copy .. => true
  | _ => false

/-- Reference interpretation of the counter and limit. Before the pair load has returned
both elements, only the words already read have an interpretation. -/
@[expose] def Ref (lo hi : Nat) (d : D) : Prop :=
  match d.site with
  | .dec | .first => True
  | .second => d.counter = V5.Core.b32 lo
  | .beginBar => d.counter = V5.Core.b32 lo ∧ d.limit = V5.Core.b32 hi
  | .endBar | .inc | .dispatch => d.limit = V5.Core.b32 hi
  | _ => ∃ j, lo ≤ j ∧ j < hi ∧ d.counter = V5.Core.b32 j ∧ d.limit = V5.Core.b32 hi

theorem ref_init (lo hi : Nat) : Ref lo hi {} := trivial

theorem ref_loop {lo hi : Nat} {d : D} (hr : Ref lo hi d) (hl : d.site.inLoop) :
    ∃ j, lo ≤ j ∧ j < hi ∧ d.counter = V5.Core.b32 j ∧ d.limit = V5.Core.b32 hi := by
  cases d with
  | mk s i n a b => cases s <;> first | exact hr | cases hl

theorem bits_b32 {j : Nat} (hj : j < 2 ^ 32) : bits (V5.Core.b32 j) = BitVec.ofNat 64 j :=
  Word32.r32_W hj

theorem ref_counter_lt {lo hi : Nat} {d : D} (hr : Ref lo hi d) (hl : d.site.inLoop)
    (hh : hi < 2 ^ 31) : (bits d.counter).toNat < 2 ^ 31 := by
  obtain ⟨j, _, hj, hw, _⟩ := ref_loop hr hl
  rw [hw, bits_b32 (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- In the loop the native loader reads the counter word as the legacy tables do. -/
theorem bits_counter5 {lo hi : Nat} {d : D} (hr : Ref lo hi d) (hl : d.site.inLoop) :
    Ref.Loader.bits d.counter = bits d.counter := by
  obtain ⟨j, -, -, hw, -⟩ := ref_loop hr hl
  rw [hw]
  rfl

end PTX.Kernels.InklingRelDecode.Proof.Loader

end
end

/-! ## Loader.Ring -/

section

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Loader
open PTX PTX.Proof Word32

/-- The multiply-high quotient at the head of the loop agrees with natural division
on each in-bounds block number. -/
theorem quotient_eq {i : BitVec 64} (hi : i.toNat < 2 ^ 31) :
    quotient i = BitVec.ofNat 64 (i.toNat / 3) := by
  have ri : r32 i = i := by
    apply BitVec.eq_of_toNat_eq
    simp only [r32, truncBits, BitVec.toNat_ofNat]
    omega
  have si : toSigned 32 i = (i.toNat : Int) := by
    simp only [toSigned]
    split <;> omega
  have q : (i.toNat : Int) * 1431655766 / 2 ^ 32 = (i.toNat / 3 : Nat) := by omega
  unfold quotient
  rw [ri, si, q]
  let y := BitVec.ofNat 64 (i.toNat / 3)
  have yN : y.toNat = i.toNat / 3 := Nat.mod_eq_of_lt (by omega)
  have ry : r32 y = y := by
    apply BitVec.eq_of_toNat_eq
    rw [show (r32 y).toNat = (y.toNat % 2 ^ 32) % 2 ^ 64 by rfl, yN]
    clear ri si q
    omega
  change add32 (r32 y) (shru (r32 y) 31) = y
  rw [ry]
  have hy : shru y 31 = 0 := by
    change (if (i32 31).toNat ≥ 32 then 0 else r32 y >>> (i32 31).toNat) = 0
    rw [ite_eq_right_of_eq_false _ _ (by decide), show (i32 31).toNat = 31 by rfl, ry]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, yN, Nat.shiftRight_eq_div_pow]
    change i.toNat / 3 / 2 ^ 31 = 0
    omega
  rw [hy]
  change r32 (r32 y + r32 0) = y
  rw [ry, show r32 0 = 0 by rfl, add_zero, ry]

end PTX.Kernels.InklingRelDecode.Proof.Loader

end
end

/-! ## Loader.TileRing -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Loader
open PTX PTX.Proof Word32

private def third (s : Int) := if s<0 then -((-s)/3) else s/3

private theorem corrected (h : Int) (lo : -2^31 ≤ h) (hi : h < 2^31) :
    (((h%2^64).toNat%2^32 + (h%2^64).toNat%2^32/2^31%2^32)%2^32 : Nat) =
      ((if h<0 then h+1 else h)%2^32).toNat := by
  have pos : 0 ≤ h % 2^64 := Int.emod_nonneg _ (by norm_num)
  have cast := Int.toNat_of_nonneg pos
  generalize (h%2^64).toNat = n at cast ⊢
  split <;> omega

private theorem quotient_signed (i : BitVec 64) :
    ((quotient i).toNat : Int) = third (toSigned 32 (r32 i)) % 2^32 := by
  let s := toSigned 32 (r32 i)
  have small : -2^31 ≤ s ∧ s<2^31 := by
    dsimp [s,toSigned,r32,truncBits]
    split <;> omega
  let h := s*1431655766/2^32
  have range : -2^31 ≤ h ∧ h<2^31 := by dsimp [h]; omega
  have eq : (if h<0 then h+1 else h)=third s := by
    dsimp [h,third]; split <;> split <;> omega
  change ((add32 (r32 (BitVec.ofInt 64 h)) (shru (r32 (BitVec.ofInt 64 h)) 31)).toNat : Int) = _
  word_simp [add32,r32,shru,i32]
  have fix := corrected h range.1 range.2
  rw [eq] at fix
  simp only [Nat.reducePow,Int.reducePow] at fix
  rw [fix,Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
  rfl

/-- The tile displacement for an arbitrary returned counter. Signed division
allows a negative remainder before the launch count has been identified. -/
theorem tile_remainder (i : BitVec 64) :
    ∃ r : Int, -2 ≤ r ∧ r ≤ 2 ∧ (i.toNat<2^31 → r = ((i.toNat%3 : Nat) : Int)) ∧
      ((mad32 (quotient i) (i32 (-98304)) (shl i 15)).toNat : Int) = 32768*r%2^32 := by
  let s := toSigned 32 (r32 i)
  let r := s-3*third s
  have bounds : -2 ≤ r ∧ r ≤ 2 := by dsimp [r,third]; split <;> omega
  have small : i.toNat<2^31 → r = ((i.toNat%3 : Nat) : Int) := by
    intro h
    have hs : s = (i.toNat : Int) := by
      dsimp [s,toSigned,r32,truncBits]
      simp only [BitVec.toNat_ofNat]
      split <;> omega
    dsimp only [r]
    rw [hs]
    dsimp [third]
    split <;> omega
  refine ⟨r,bounds.1,bounds.2,small,?_⟩
  have hq := quotient_signed i
  have natWord (w : BitVec 64) : w=BitVec.ofNat 64 w.toNat := by simp
  dsimp only [r,s]
  rw [natWord (quotient i)]
  generalize (quotient i).toNat = q at hq ⊢
  rw [natWord i] at hq ⊢
  generalize i.toNat = n at hq ⊢
  word_simp [mad32,r32,shl,i32,toSigned] at hq ⊢
  push_cast at hq ⊢
  split at hq <;> split <;> omega

/-- An 8192-byte transfer at any of the loader offsets ends below the query
tile or begins past the publication area after unsigned address wraparound. -/
theorem tile_separate (L : Launch) (i : BitVec 64) (off : Nat) (hoff : off≤122880)
    (room : L.sharedBase+213340 ≤ 2^18) :
    let tile := add32 (r32 (BitVec.ofNat 64 L.sharedBase))
      (mad32 (quotient i) (i32 (-98304)) (shl i 15))
    let dst := (addi tile (off : Int)).toNat
    dst+8192 ≤ L.sharedBase+196608 ∨ L.sharedBase+213340 ≤ dst := by
  dsimp only
  obtain ⟨r,lo,hi,_,disp⟩ := tile_remainder i
  generalize mad32 (quotient i) (i32 (-98304)) (shl i 15) = delta at disp ⊢
  have word : delta=BitVec.ofNat 64 delta.toNat := by simp
  rw [word]
  word_simp [addi,add32,i32,r32]
  rw [Int.emod_eq_of_lt (by omega : 0 ≤ (off : Int))
    (by omega : (off : Int) < 18446744073709551616)]
  simp only [Int.toNat_natCast]
  omega

/-- For a counter below `2^31` the tile is slot `i % 3` of the ring, at any loader offset. -/
theorem tile_slot (L : Launch) (i : BitVec 64) (off : Nat) (hoff : off≤122880)
    (room : L.sharedBase+213340 ≤ 2^18) (small : i.toNat<2^31) :
    let tile := add32 (r32 (BitVec.ofNat 64 L.sharedBase))
      (mad32 (quotient i) (i32 (-98304)) (shl i 15))
    (addi tile (off : Int)).toNat = L.sharedBase+32768*(i.toNat%3)+off := by
  dsimp only
  obtain ⟨r,lo,hi,eq,disp⟩ := tile_remainder i
  have hr := eq small
  generalize mad32 (quotient i) (i32 (-98304)) (shl i 15) = delta at disp ⊢
  have word : delta=BitVec.ofNat 64 delta.toNat := by simp
  rw [word]
  word_simp [addi,add32,i32,r32]
  rw [Int.emod_eq_of_lt (by omega : 0 ≤ (off : Int))
    (by omega : (off : Int) < 18446744073709551616)]
  simp only [Int.toNat_natCast]
  omega

end PTX.Kernels.InklingRelDecode.Proof.Loader

end
end

/-! ## Loader.Time -/

section

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Loader
open PTX

noncomputable section

/-- Iteration times leave room for the MMA and softmax sites of the same block. -/
@[expose] def slotTime (block : Nat) := Lib.Slots.frame block

@[expose] def time (d : D) : Nat :=
  match d.site with
  | .dec => Lib.Slots.enter | .first => 287 | .second => 288 | .beginBar => Lib.Slots.reuse
  | .endBar => Lib.Slots.finish + 276
  | .inc => Lib.Slots.finish + 280
  | .dispatch => Lib.Slots.finish + 284
  | s => slotTime (bits d.counter).toNat + s.position

theorem poll_time (i n a b : Value) :
    time ⟨.poll,i,n,a,b⟩ = slotTime (bits i).toNat := rfl

theorem ready_times (i n a b : Value) (p : Fin 4) (s : Bool) :
    time ⟨.arrive,i,n,a,b⟩ = Lib.Slots.readyArrival (bits i).toNat ∧
    time ⟨.copy p s,i,n,a,b⟩ = Lib.Slots.readyCopy (bits i).toNat p s := ⟨rfl,rfl⟩

theorem time_bounds (d : D) : 2 ≤ time d ∧ time d ≤ Lib.Slots.finish + 284 := by
  obtain ⟨s,i,n,a,b⟩ := d
  have hi := bits_lt i
  have hs := position_bound s
  cases s <;> simp only [time, slotTime, Lib.Slots.frame, Lib.Slots.stride, Lib.Slots.finish,
    Lib.Slots.enter, Lib.Slots.reuse] <;> omega

/-- The complete loader band precedes the MMA band 100 ticks after the start of a slot. -/
theorem before_mma (s : Site) (i : Nat) : slotTime i + s.position < slotTime i + 100 := by
  have h := position_bound s
  omega

end
end PTX.Kernels.InklingRelDecode.Proof.Loader

end
end

/-! ## Loader.RefNext -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Loader
open PTX PTX.Proof Word32

/-- The two observed load responses that introduce reference words. No page data
enters the counter reference. -/
@[expose] def PairResponse (lo hi : Nat) (s : Site) (e : Event) : Prop :=
  match s, e.kind with
  | .first, .rd _ bs => bs = (V5.Core.b32 lo).toBytes.map some
  | .second, .rd _ bs => bs = (V5.Core.b32 hi).toBytes.map some
  | _, _ => True

private theorem pair_succ {lo hi j : Nat} (hlo : lo ≤ j) (hj : j < hi) (hh : hi < 2 ^ 31)
    (s : Site) (p : Fin 4) (a b : Value) :
    Ref lo hi (finishPair ⟨s,V5.Core.b32 j,V5.Core.b32 hi,a,b⟩ p) := by
  have H : ∃ m, lo ≤ m ∧ m < hi ∧ V5.Core.b32 j = V5.Core.b32 m ∧
      V5.Core.b32 hi = V5.Core.b32 hi :=
    ⟨j, hlo, hj, rfl, rfl⟩
  fin_cases p
  · exact H
  · exact H
  · exact H
  · change Ref lo hi ⟨if _ then .endBar else .poll, _, _, _, _⟩
    rw [bits_b32 (by omega : j < 2 ^ 32), bits_b32 (by omega : hi < 2 ^ 32)]
    have inc : truncBits 32 (BitVec.ofNat 64 j + 1) = BitVec.ofNat 64 (j+1) := by
      change r32 (BitVec.ofNat 64 j + BitVec.ofNat 64 1) = _
      rw [← BitVec.ofNat_add]
      exact r32_W (by omega)
    rw [inc]
    split
    · rfl
    · rename_i h
      exact ⟨j+1, by omega, by
        by_contra! hle
        exact h (congrArg (BitVec.ofNat 64) (by omega)), rfl, rfl⟩

theorem read_next {f : Value → D} {e : Event} {d : D}
    (hn : readResult e f = some (some d)) :
    ∃ ac bs v, e.kind = .rd ac bs ∧ rebuild 3 bs = .ok v ∧ d = f v := by
  cases e with
  | mk pc ek =>
    cases ek <;> simp only [readResult] at hn
    all_goals try contradiction
    rename_i ac bs
    cases hv : rebuild 3 bs with
    | error f => rw [hv] at hn; contradiction
    | ok v =>
      rw [hv] at hn
      obtain rfl := Option.some.inj (Option.some.inj hn)
      exact ⟨ac, bs, v, rfl, hv, rfl⟩

theorem ref_next {L : Launch} {g lo hi : Nat} {d d' : D} {e : Event}
    (hh : hi < 2 ^ 31) (hlo : lo ≤ hi) (hr : Ref lo hi d)
    (hpair : PairResponse lo hi d.site e) (hn : next L g d e = some (some d')) :
    Ref lo hi d' := by
  obtain ⟨s,i,n,a,b⟩ := d
  cases s with
  | dec | endBar | inc =>
    simp only [next, Option.some.injEq] at hn
    subst d'
    exact hr
  | dispatch => cases hn
  | first | second =>
    obtain ⟨ac, bs, v, he, hv, rfl⟩ := read_next hn
    simp only [PairResponse, he] at hpair
    rw [hpair, V5.Core.rebuild_b32] at hv
    cases hv
    first | rfl | exact ⟨hr, rfl⟩
  | beginBar =>
    obtain ⟨rfl, rfl⟩ := hr
    simp only [next, Option.some.injEq] at hn
    subst d'
    rw [bits_b32 (by omega : hi < 2 ^ 32), bits_b32 (by omega : lo < 2 ^ 32),
      toSigned_W hh, toSigned_W (by omega)]
    split
    · rfl
    · exact ⟨lo, le_rfl, by omega, rfl, rfl⟩
  | poll =>
    simp only [next] at hn
    split at hn
    · split at hn <;> cases hn <;> exact hr
    · contradiction
  | readyBar =>
    simp only [next] at hn
    split at hn <;> cases hn <;> exact hr
  | arrive | warpBar =>
    cases hn
    exact hr
  | page upper =>
    cases upper <;> obtain ⟨_, _, _, _, _, rfl⟩ := read_next hn <;> exact hr
  | elect p =>
    obtain ⟨j,hj,hlt,rfl,rfl⟩ := hr
    simp only [next] at hn
    split at hn
    · split at hn
      · cases hn
        exact ⟨j,hj,hlt,rfl,rfl⟩
      · cases hn
        exact pair_succ hj hlt hh _ p a b
    · contradiction
  | copy p upper =>
    cases upper with
    | false => cases hn; exact hr
    | true =>
      obtain ⟨j,hj,hlt,rfl,rfl⟩ := hr
      cases hn
      exact pair_succ hj hlt hh _ p a b

end PTX.Kernels.InklingRelDecode.Proof.Loader

end
end

/-! ## Loader.Shape -/

section

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Loader
open PTX PTX.Proof Word32

noncomputable section

/-- Barrier displacement before the empty-ring base is added. -/
@[expose] def slotBytes (x : BitVec 64) : BitVec 64 :=
  mad32 (quotient x) (i32 (-24)) (shl x 3)

@[expose] def emptyWord (L : Launch) (x : BitVec 64) : BitVec 64 :=
  addi (add32 (r32 (BitVec.ofNat 64 L.sharedBase)) (slotBytes x)) 213248

@[expose] def pollParity (x : BitVec 64) : BitVec 64 := andi (not32 (quotient x)) 1

@[expose] def readyWord (L : Launch) (x : BitVec 64) : BitVec 64 :=
  addi (add32 (r32 (BitVec.ofNat 64 L.sharedBase)) (slotBytes x)) 213216

/-! ### The native loader's words are the legacy expressions -/

/-- The 32-bit word of a `V5.Core.b32` counter is the same under both readings. -/
theorem bits5_b32 {j : Nat} (hj : j < 2 ^ 32) :
    Ref.Loader.bits (V5.Core.b32 j) = BitVec.ofNat 64 j :=
  r32_W hj

theorem qW_eq (x : BitVec 64) : Ref.Loader.qW x = quotient x := by
  have h : toSigned 32 (truncBits 32 (Ref.Loader.imm 1431655766)) = 1431655766 := by decide
  simp only [Ref.Loader.qW, Ref.Loader.mulHiW, Ref.Loader.addW, Ref.Loader.shrUW, quotient, h]
  rfl

theorem shlW_eq (x : BitVec 64) {k : Nat} (hk : k < 32) : Ref.Loader.shlW x k = shl x k := by
  have : (i32 (k : Int)).toNat = k := by simp [i32, truncBits]; omega
  simp only [shl, this, Ref.Loader.shlW]
  simp [hk]

theorem barW_eq (L : Launch) (x : BitVec 64) :
    Ref.Loader.barW L x = add32 (r32 (BitVec.ofNat 64 L.sharedBase)) (slotBytes x) := by
  rw [Ref.Loader.barW, Ref.Loader.sh3W, shlW_eq _ (by decide), qW_eq]
  rfl

theorem emptyW_eq (L : Launch) (x : BitVec 64) : Ref.Loader.emptyW L x = emptyWord L x := by
  simp only [Ref.Loader.emptyW, Ref.Loader.addW, emptyWord, addi, Ref.Loader.imm,
    V5.Core.truncBits_idem, barW_eq]

theorem fullW_eq (L : Launch) (x : BitVec 64) : Ref.Loader.fullW L x = readyWord L x := by
  simp only [Ref.Loader.fullW, Ref.Loader.addW, readyWord, addi, Ref.Loader.imm,
    V5.Core.truncBits_idem, barW_eq]

theorem parW_eq (x : BitVec 64) : Ref.Loader.parW x = pollParity x := by
  simp only [Ref.Loader.parW, Ref.Loader.andW, Ref.Loader.notW, qW_eq, pollParity, andi, not32,
    Ref.Loader.imm, V5.Core.truncBits_idem]

/-- The barrier address expression reduces to the slot number even when the intermediate
shift or the product by -24 wraps. -/
theorem slotBytes_eq (x : BitVec 64) (hi : x.toNat < 2 ^ 31) :
    slotBytes x = BitVec.ofNat 64 (8 * (x.toNat % 3)) := by
  unfold slotBytes
  rw [quotient_eq hi]
  have he : x = BitVec.ofNat 64 x.toNat := by simp
  generalize x.toNat = n at hi he ⊢
  rw [he]
  word_simp [mad32, shl, i32, r32]
  omega

private theorem empty_word_nat {L : Launch} (x : BitVec 64)
    (hs : L.sharedBase + 213340 ≤ 2 ^ 18) (hi : x.toNat < 2 ^ 31) :
    (emptyWord L x).toNat = L.sharedBase + Iface.kvEmpty ⟨x.toNat % 3, by omega⟩ := by
  unfold emptyWord
  rw [slotBytes_eq x hi]
  word_simp [addi, add32, r32, i32, Iface.kvEmpty]
  omega

theorem parity_eq (x : BitVec 64) (hi : x.toNat < 2 ^ 31) :
    (r32 (pollParity x)).toNat % 2 = 1 - x.toNat / 3 % 2 := by
  unfold pollParity
  rw [quotient_eq hi]
  generalize x.toNat = n at hi ⊢
  change (r32 (r32 (not32 (BitVec.ofNat 64 (n / 3))) &&& BitVec.ofNat 64 1)).toNat % 2 = _
  simp only [not32, r32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_and,
    BitVec.toNat_not, Nat.reducePow, Nat.reduceMod, Nat.and_one_is_mod]
  omega

/-- The event at the empty-ring poll from its two operand registers. -/
theorem poll_regs {Q : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {x : BitVec 64}
    {t : TState} {ins : Instr} {e : Event} {o : Option TState} (hp : Pre Q L mem0)
    (hi : x.toNat < 2 ^ 31) (h578 : t.regs 578 = some (.bits 32 (emptyWord L x)))
    (h579 : t.regs 579 = some (.bits 32 (pollParity x))) (hc : kernel.code[2374]? = some ins)
    (hf : Fires 2374 (eventTmpl Assumptions.all L g t ins.op) e o) :
    ∃ ok, e.kind = .wait ⟨.shared, g / L.block, L.sharedBase +
        Iface.kvEmpty ⟨x.toNat % 3, by omega⟩⟩ (1 - x.toNat / 3 % 2) ok true .cta := by
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_mbarWait_2)
  have ha := hp.sharedAlignment
  have hrange := hp.sharedRange
  let a := L.sharedBase + Iface.kvEmpty ⟨x.toNat % 3, by omega⟩
  have hv : (emptyWord L x).toNat = a := empty_word_nat x hrange hi
  have hr : t.regs 578 = some (V5.Core.b32 a) := by
    rw [h578, ← hv]
    simp [V5.Core.b32]
  have hab : a < 2 ^ 32 := by
    dsimp [a, Iface.kvEmpty]
    change L.sharedBase + 213340 ≤ 2 ^ 18 at hrange
    omega
  have hal : a % 8 = 0 := by
    dsimp [a, Iface.kvEmpty]
    omega
  have hw := Proof.Export.V5Ops.fires_wait_exact (by rfl) (V5.Core.mbarLoc_b32 hr hab hal)
    (NoUb5.readBits_bits h579) hf
  rw [show truncBits 32 (pollParity x) = r32 (pollParity x) from rfl, parity_eq x hi] at hw
  exact hw

/-- In the reachable counter range the poll cannot fault, and its slot and phase are determined by
the loop iteration, at the native loader state. -/
theorem poll_slot5 {Q : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {R : Nat → Option Value}
    {i n a b : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hp : Pre Q L mem0) (hi : (Ref.Loader.bits i).toNat < 2 ^ 31)
    (ht : Ref.Loader.AtD Q L g R ⟨.poll,i,n,a,b⟩ t) (hc : kernel.code[2374]? = some ins)
    (hf : Fires 2374 (eventTmpl Assumptions.all L g t ins.op) e o) :
    ∃ ok, e.kind = .wait ⟨.shared, g / L.block, L.sharedBase +
        Iface.kvEmpty ⟨(Ref.Loader.bits i).toNat % 3, by omega⟩⟩
      (1 - (Ref.Loader.bits i).toNat / 3 % 2) ok true .cta := by
  obtain ⟨-, -, -, -, -, -, -, -, he, hq⟩ := ht
  rw [show Ref.Loader.rEmpty = 578 by kernel_rfl, emptyW_eq] at he
  rw [show Ref.Loader.rPar = 579 by kernel_rfl, parW_eq] at hq
  exact poll_regs hp hi he hq hc hf

theorem ready_location {Q : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {x : BitVec 64}
    {t : TState} (hp : Pre Q L mem0) (hi : x.toNat < 2 ^ 31)
    (hr : t.regs 580 = some (.bits 32 (readyWord L x))) :
    mbarLoc L g t 580 0 = .ok (Iface.kvReadyLoc L (g / L.block)
      ⟨x.toNat % 3, by omega⟩) := by
  have room := hp.sharedRange
  change L.sharedBase + 213340 ≤ 2 ^ 18 at room
  have hb : (r32 (r32 (readyWord L x) + BitVec.ofInt 64 0)).toNat =
      L.sharedBase + (213216 + 8 * (x.toNat % 3)) := by
    unfold readyWord
    rw [slotBytes_eq x hi]
    word_simp [r32, add32, addi, i32]
    omega
  have hal := hp.sharedAlignment
  simp only [mbarLoc, effAddr, sharedEffAddr, readBits, readReg, hr, bind, Except.bind, pure,
    Except.pure]
  change (if (r32 (r32 (readyWord L x) + BitVec.ofInt 64 0)).toNat % 8 = 0 then _ else _) = _
  rw [hb, ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
  rfl

/-- The ready barrier register of the native loader at any site that carries it. -/
theorem full_reg5 {L : Launch} {d : D} {t : TState} (h : Ref.Loader.FullReg L d t) :
    t.regs 580 = some (.bits 32 (readyWord L (Ref.Loader.bits d.counter))) := by
  unfold Ref.Loader.FullReg at h
  rwa [show Ref.Loader.rFull = 580 by kernel_rfl, fullW_eq] at h

/-- The page registers of every pair carry the ready barrier. -/
theorem pair_full {Q : Params} {L : Launch} {g : Nat} {d : D} {p : Fin 4} {t : TState}
    (h : Ref.Loader.PairRegs Q L g d p t) : Ref.Loader.FullReg L d t := by
  unfold Ref.Loader.PairRegs at h
  split at h
  · exact h.1
  · exact h.1

/-- The lane-zero producer credits the ready barrier with one arrival and eight boxes'
worth of bytes. -/
theorem arrive_regs {Q : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {x : BitVec 64}
    {t : TState} {ins : Instr} {e : Event} {o : Option TState} (hp : Pre Q L mem0)
    (hi : x.toNat < 2 ^ 31) (hr : t.regs 580 = some (.bits 32 (readyWord L x)))
    (hc : kernel.code[2378]? = some ins)
    (hf : Fires 2378 (eventTmpl Assumptions.all L g t ins.op) e o) :
    e.kind = .arrive (Iface.kvReadyLoc L (g / L.block) ⟨x.toNat % 3, by omega⟩)
      65536 1 true .cta := by
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_mbarArrive_4)
  exact Proof.Export.V5Ops.fires_arrive_exact (by rfl) (ready_location hp hi hr)
    (by rfl) (by rfl) hf

/-- The lane-zero producer's arrival, at the native loader state. -/
theorem arrive_slot5 {Q : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {R : Nat → Option Value}
    {i n a b : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hp : Pre Q L mem0) (hi : (Ref.Loader.bits i).toNat < 2 ^ 31)
    (ht : Ref.Loader.AtD Q L g R ⟨.arrive,i,n,a,b⟩ t) (hc : kernel.code[2378]? = some ins)
    (hf : Fires 2378 (eventTmpl Assumptions.all L g t ins.op) e o) :
    e.kind = .arrive (Iface.kvReadyLoc L (g / L.block)
      ⟨(Ref.Loader.bits i).toNat % 3, by omega⟩) 65536 1 true .cta := by
  obtain ⟨-, -, -, -, -, -, -, hr, -⟩ := ht
  have h580 := full_reg5 hr
  exact arrive_regs (x := Ref.Loader.bits i) hp hi h580 hc hf

end
end PTX.Kernels.InklingRelDecode.Proof.Loader

end
end

/-! ## Loader.ElectBalance -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Loader
open PTX

/-- Elections still owed for the current successful empty-ring poll. -/
@[expose] def owed : Site → Nat
  | .readyBar | .arrive | .page false => 4
  | .page true => 2
  | .warpBar p | .elect p => 4-p.val
  | .copy p _ => 3-p.val
  | _ => 0

theorem finish_owed (d : D) (p : Fin 4) : owed (finishPair d p).site = 3-p.val := by
  fin_cases p <;> try rfl
  change owed (if _ then .endBar else .poll) = 0
  split <;> rfl

theorem canElect_off (s : Site) (h : ∀ p, s≠.elect p) : Lib.canElect s.pc=false := by
  cases s <;> first | decide +kernel | (rename_i p; exact (h p rfl).elim) |
    (rename_i p; revert p; decide +kernel) | (rename_i p b; revert p b; decide +kernel)

theorem owed_next {L g d dn ev} (src : Lib.CollectiveAt d.site.pc ev)
    (hn : next L g d ev=some (some dn)) :
    (isElectEv ev).toNat + owed dn.site = owed d.site + 4*(V5.okPollAt 2374 ev).toNat := by
  obtain ⟨s,i,n,a,b⟩ := d
  have pc : ev.pc=s.pc := src.pc_eq
  by_cases poll : s=.poll
  · subst s
    have noVote := src.election (by decide +kernel : Lib.canElect 2374=false)
    obtain ⟨p,k⟩ := ev
    cases pc
    cases k with
    | wait l q ok ac sc => cases ok <;> cases hn <;> rfl
    | _ => cases hn
  have off : V5.okPollAt 2374 ev=false := by
    have ne : s.pc≠2374 := by
      cases s <;> try contradiction
      all_goals first | decide | (rename_i j; fin_cases j <;> decide) |
        (rename_i j b; fin_cases j <;> cases b <;> decide)
    cases ev with
    | mk p k =>
      cases k <;> try rfl
      rename_i ok _ _
      cases ok <;> simp_all [V5.okPollAt]
  rw [off]
  by_cases el : ∃ j, s=.elect j
  · obtain ⟨j,rfl⟩ := el
    obtain ⟨p,k⟩ := ev
    cases k with
    | elect mask inst l =>
      simp only [next] at hn
      split at hn <;> cases hn
      · change 1+(3-j.val)=4-j.val+0; omega
      · rw [finish_owed]; change 1+(3-j.val)=4-j.val+0; omega
    | _ => cases hn
  have vote := src.election (canElect_off s fun j eq => el ⟨j,eq⟩)
  rw [vote]
  simp only [Bool.toNat_false,Nat.zero_add,Nat.mul_zero,Nat.add_zero]
  cases s with
  | poll => contradiction
  | elect j => exact (el ⟨j,rfl⟩).elim
  | first | second => obtain ⟨_,_,_,_,_,rfl⟩ := read_next hn; rfl
  | page u => cases u <;> obtain ⟨_,_,_,_,_,rfl⟩ := read_next hn <;> rfl
  | copy j u => cases u <;> cases hn; · rfl
                exact finish_owed _ j
  | beginBar | readyBar => simp only [next] at hn; split at hn <;> cases hn <;> rfl
  | dispatch => cases hn
  | _ => cases hn; rfl

/-- The sites at a warp collective: the barriers and the elections. -/
@[expose] def Site.coll : Site → Bool
  | .readyBar | .warpBar _ | .elect _ => true
  | _ => false

/-- Warp collectives still owed for the current successful empty-ring poll. -/
@[expose] def remain : Site → Nat
  | .readyBar => 9
  | .elect p => 7 - 2 * p.val
  | s => 2 * owed s

theorem remain_next {L g d dn ev} (src : Lib.CollectiveAt d.site.pc ev)
    (hc : V5.Progress.isWarpColl ev = d.site.coll) (hn : next L g d ev = some (some dn)) :
    (V5.Progress.isWarpColl ev).toNat + remain dn.site =
      remain d.site + 9 * (V5.okPollAt 2374 ev).toNat := by
  have o := owed_next src hn
  rw [hc]
  obtain ⟨s, i, n, a, b⟩ := d
  have quiet : (∀ p, s ≠ .elect p) → (isElectEv ev).toNat = 0 := fun h => by
    rw [src.election (canElect_off s h)]; rfl
  have fin (j : Fin 4) : remain (finishPair ⟨s, i, n, a, b⟩ j).site = 2 * (3 - j.val) := by
    fin_cases j <;> try rfl
    change remain (if _ then .endBar else .poll) = _
    split <;> rfl
  cases s with
  | poll =>
    obtain ⟨p, k⟩ := ev
    cases src.pc_eq
    cases k with
    | wait l q ok ac sc => cases ok <;> cases hn <;> rfl
    | _ => cases hn
  | elect j =>
    obtain ⟨p, k⟩ := ev
    cases k with
    | elect mask inst l =>
      simp only [next] at hn
      simp only [isElectEv, Bool.toNat_true] at o
      have := j.isLt
      split at hn <;> cases hn
      · simp only [Site.coll, remain, owed, Bool.toNat_true] at o ⊢
        omega
      · rw [fin, finish_owed] at *
        simp only [Site.coll, remain, owed, Bool.toNat_true] at o ⊢
        omega
    | _ => cases hn
  | dispatch => cases hn
  | first | second =>
    rw [quiet fun p h => by cases h] at o
    obtain ⟨_, _, _, _, _, rfl⟩ := read_next hn
    simp only [Site.coll, remain, owed, Bool.toNat_false] at o ⊢
    omega
  | page u =>
    rw [quiet fun p h => by cases h] at o
    cases u <;> obtain ⟨_, _, _, _, _, rfl⟩ := read_next hn <;>
      simp only [Site.coll, remain, owed, Bool.toNat_false] at o ⊢ <;> omega
  | beginBar | readyBar =>
    rw [quiet fun p h => by cases h] at o
    simp only [next] at hn
    split at hn <;> cases hn <;>
      simp only [Site.coll, remain, owed, Bool.toNat_true, Bool.toNat_false] at o ⊢ <;> omega
  | copy j u =>
    rw [quiet fun p h => by cases h] at o
    have := j.isLt
    cases u
    · cases hn
      simp only [Site.coll, remain, owed, Bool.toNat_false] at o ⊢
      omega
    · cases hn
      rw [fin, finish_owed] at *
      simp only [Site.coll, remain, owed, Bool.toNat_false] at o ⊢
      omega
  | warpBar j =>
    rw [quiet fun p h => by cases h] at o
    cases hn
    have := j.isLt
    simp only [Site.coll, remain, owed, Bool.toNat_true] at o ⊢
    omega
  | _ =>
    rw [quiet fun p h => by cases h] at o
    cases hn
    simp only [Site.coll, remain, owed, Bool.toNat_false] at o ⊢
    omega

end PTX.Kernels.InklingRelDecode.Proof.Loader

end
end

/-! ## Loader.Facts.Election -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Loader
open PTX

@[expose] def Site.won : Site → Bool | .copy .. => true | _ => false

private theorem finish_not_won (d : D) (p : Fin 4) : (finishPair d p).site.won = false := by
  fin_cases p <;> first | rfl | (simp only [finishPair]; split <;> rfl)

theorem predecessor_won {L g d e d'} (hz : next L g d e = some (some d'))
    (hw : d'.site.won = true) :
    d.site.won = true ∨ ∃ mask inst, e.kind = .elect mask inst (laneOf L g) := by
  obtain ⟨s,i,v,a,b⟩ := d
  cases s
  all_goals try exact .inl rfl
  case page upper => cases upper <;> obtain ⟨_,_,_,_,_,rfl⟩ := read_next hz <;> cases hw
  case first => obtain ⟨_,_,_,_,_,rfl⟩ := read_next hz; cases hw
  case second => obtain ⟨_,_,_,_,_,rfl⟩ := read_next hz; cases hw
  all_goals simp only [next] at hz
  all_goals repeat' split at hz
  all_goals try contradiction
  all_goals try (cases hz; done)
  all_goals try (obtain rfl := Option.some.inj (Option.some.inj hz))
  all_goals first
    | exact Or.inr (by rename_i h; rw [h]; exact ⟨_,_,by assumption⟩)
    | contradiction
    | exact (Bool.noConfusion ((finish_not_won _ _).symm.trans hw))

end PTX.Kernels.InklingRelDecode.Proof.Loader

end
end

/-! ## Loader.InvNext -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Loader
open PTX PTX.Proof

theorem inv_next {L g d dn ev} (move : next L g d ev=some (some dn)) :
    dn.site=.arrive → laneOf L g=0 := by
  obtain ⟨s,i,l,p,q⟩ := d
  cases s
  case' page b => cases b
  case' copy j b => cases b
  all_goals simp only [next,finishPair] at move
  all_goals repeat' split at move
  all_goals try contradiction
  all_goals first | (obtain ⟨_,_,_,_,_,rfl⟩ := read_next move; nofun) |
    (cases move; all_goals simp_all)

end PTX.Kernels.InklingRelDecode.Proof.Loader

end
end

/-! ## Loader.MeasureNext -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Loader
open PTX PTX.Proof

private theorem last_left {lo hi : Nat} {i n a b : Value} {s : Site}
    (hh : hi < 2 ^ 31) (hr : Ref lo hi ⟨s,i,n,a,b⟩) (hs : s.inLoop) :
    iterationsLeft (.bits 32 (truncBits 32 (bits i + 1))) n + 1 = iterationsLeft i n := by
  apply iterationsLeft_inc
  obtain ⟨j, _, hj, rfl, rfl⟩ := ref_loop (d := ⟨s,i,n,a,b⟩) hr hs
  rw [bits_b32 (by omega : j < 2 ^ 32), bits_b32 (by omega : hi < 2 ^ 32)]
  intro eq
  have hn := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : hi < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] at hn
  omega

private theorem finish_decreases {lo hi : Nat} (hh : hi < 2 ^ 31) {s : Site} {i n a b : Value}
    (hr : Ref lo hi ⟨s,i,n,a,b⟩) (p : Fin 4) (hs : s = .elect p ∨ s = .copy p true) :
    measure (finishPair ⟨s,i,n,a,b⟩ p) < measure ⟨s,i,n,a,b⟩ := by
  obtain rfl | rfl := hs
  all_goals
    have dec := last_left hh hr (by rfl)
    fin_cases p
    all_goals by_cases h : truncBits 32 (bits i + 1) = bits n <;>
      norm_num [finishPair, measure, Site.position, h] <;> omega

/-- Every continuing transition decreases the local bound, apart from a failed poll,
which leaves the loader state unchanged. -/
theorem measure_next {L : Launch} {g lo hi : Nat} {d d' : D} {e : Event} (hh : hi < 2 ^ 31)
    (hr : Ref lo hi d) (hn : next L g d e = some (some d')) :
    measure d' < measure d ∨
      (d' = d ∧ d.site = .poll ∧ ∃ m q ac sc, e.kind = .wait m q false ac sc) := by
  obtain ⟨s,i,n,a,b⟩ := d
  cases s with
  | dispatch => cases hn
  | endBar | inc | dec => cases hn; exact .inl (by simp [measure])
  | first | second =>
    obtain ⟨_, _, _, _, _, rfl⟩ := read_next hn
    exact .inl (by simp [measure])
  | beginBar =>
    cases hn
    left
    have hlt : iterationsLeft i n < 2 ^ 32 := Nat.mod_lt _ (by decide)
    split <;> simp only [measure, Site.position] <;> omega
  | poll =>
    simp only [next] at hn
    split at hn
    · rename_i m q ok ac sc hk
      cases ok <;> cases hn
      · exact .inr ⟨rfl,rfl,_,_,_,_,hk⟩
      · exact .inl (by dsimp [measure, Site.position]; omega)
    · contradiction
  | readyBar =>
    simp only [next] at hn
    split at hn <;> cases hn <;> left <;> dsimp [measure, Site.position] <;> omega
  | arrive => cases hn; left; dsimp [measure, Site.position]; omega
  | page upper =>
    cases upper <;> obtain ⟨_,_,_,_,_,rfl⟩ := read_next hn <;> left <;>
      dsimp [measure, Site.position] <;> omega
  | warpBar p =>
    cases hn
    fin_cases p <;> left <;> dsimp [measure, Site.position] <;> omega
  | elect p =>
    simp only [next] at hn
    split at hn
    · split at hn
      · cases hn
        fin_cases p <;> left <;> dsimp [measure, Site.position] <;> omega
      · cases hn
        exact .inl (finish_decreases hh hr p (.inl rfl))
    · contradiction
  | copy p upper =>
    cases upper <;> cases hn
    · fin_cases p <;> left <;> dsimp [measure, Site.position] <;> omega
    · exact .inl (finish_decreases hh hr p (.inr rfl))

theorem measure_count {L : Launch} {g lo hi : Nat} {d d' : D} {e : Event}
    (hh : hi < 2 ^ 31) (hr : Ref lo hi d) (hn : next L g d e = some (some d')) :
    measure d' + (if e.counts then 1 else 0) ≤ measure d := by
  rcases measure_next hh hr hn with h | ⟨rfl, _, m, q, ac, sc, hk⟩
  · split <;> omega
  · cases e with
    | mk pc kind => cases hk; exact le_rfl

theorem measure_bound (d : D) : measure d ≤ 22 * 2 ^ 32 + 6 := by
  obtain ⟨s,i,n,a,b⟩ := d
  have hi : iterationsLeft i n < 2 ^ 32 := Nat.mod_lt _ (by decide)
  cases s <;> simp only [measure] <;> omega

end PTX.Kernels.InklingRelDecode.Proof.Loader

end
end

/-! ## Loader.PageRef -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Loader
open PTX PTX.Proof

/-- The block-table words of the current iteration that the loop has already loaded. -/
@[expose] def Site.pages : Site → Nat
  | .warpBar p | .elect p | .copy p _ => if p.val < 2 then 1 else 2
  | .page upper => upper.toNat
  | _ => 0

/-- Every word the loop has loaded satisfies `P`, read with the loop counter of its iteration
(`P δ counter word`: the word of the block table for the slab `2 (splits j + x) + δ`). -/
@[expose] def PageRef (P : Nat → Value → Value → Prop) (d : D) : Prop :=
  (1 ≤ d.site.pages → P 0 d.counter d.page0) ∧ (2 ≤ d.site.pages → P 1 d.counter d.page1)

/-- A block-table load returns a word satisfying `P` at the loop counter. -/
@[expose] def PageResponse (P : Nat → Value → Value → Prop) (d : D) (e : Event) : Prop :=
  match d.site, e.kind with
  | .page u, .rd _ bs => ∀ v, rebuild 3 bs = .ok v → P u.toNat d.counter v
  | _, _ => True

theorem pageRef_init (P : Nat → Value → Value → Prop) : PageRef P {} := ⟨nofun, nofun⟩

private theorem finish_pages (d : D) (p : Fin 4) :
    (finishPair d p).page0 = d.page0 ∧ (finishPair d p).page1 = d.page1 ∧
      (finishPair d p).site.pages ≤ (Site.elect p).pages ∧
      ((finishPair d p).counter = d.counter ∨ (finishPair d p).site.pages = 0) := by
  fin_cases p <;> simp [finishPair, Site.pages]
  split_ifs <;> simp

private theorem next_pages {L : Launch} {g : Nat} {d d' : D} {e : Event}
    (hn : next L g d e = some (some d')) (hs : ∀ u, d.site ≠ .page u) :
    d'.page0 = d.page0 ∧ d'.page1 = d.page1 ∧ d'.site.pages ≤ d.site.pages ∧
      (d'.counter = d.counter ∨ d'.site.pages = 0) := by
  obtain ⟨s,i,n,a,b⟩ := d
  cases s with
  | page u => exact absurd rfl (hs u)
  | first | second =>
    obtain ⟨_, _, v, _, _, rfl⟩ := read_next hn
    simp [Site.pages]
  | elect p =>
    simp only [next] at hn
    split at hn
    · split at hn
      · cases hn; simp [Site.pages]
      · cases hn; exact finish_pages _ p
    · cases hn
  | copy p u =>
    cases u
    · simp only [next] at hn; cases hn; simp [Site.pages]
    · simp only [next] at hn; cases hn; exact finish_pages _ p
  | poll =>
    simp only [next] at hn
    split at hn
    · split at hn <;> cases hn <;> simp [Site.pages]
    · cases hn
  | dispatch => cases hn
  | _ =>
    simp only [next] at hn
    first | (split at hn <;> cases hn <;> simp [Site.pages]) | (cases hn; simp [Site.pages])

theorem pageRef_next {P : Nat → Value → Value → Prop} {L : Launch} {g : Nat} {d d' : D}
    {e : Event} (hr : PageRef P d) (hresp : PageResponse P d e)
    (hn : next L g d e = some (some d')) : PageRef P d' := by
  by_cases hp : ∃ u, d.site = .page u
  · obtain ⟨u, hu⟩ := hp
    obtain ⟨s,i,n,a,b⟩ := d
    change s = _ at hu
    subst hu
    cases u
    · obtain ⟨_, bs, v, he, hv, rfl⟩ := read_next hn
      have pv : P 0 i v := by
        have h := hresp
        simp only [PageResponse, he] at h
        exact h v hv
      exact ⟨fun _ => pv, nofun⟩
    · obtain ⟨_, bs, v, he, hv, rfl⟩ := read_next hn
      have pv : P 1 i v := by
        have h := hresp
        simp only [PageResponse, he] at h
        exact h v hv
      exact ⟨fun _ => hr.1 (by simp [Site.pages]), fun _ => pv⟩
  · push Not at hp
    obtain ⟨e0, e1, le, hc⟩ := next_pages hn hp
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := hr.1 (h.trans le)
      rcases hc with hc | hc
      · rw [e0, hc]; exact this
      · omega
    · have := hr.2 (h.trans le)
      rcases hc with hc | hc
      · rw [e1, hc]; exact this
      · omega

end PTX.Kernels.InklingRelDecode.Proof.Loader

end
end

/-! ## Loader.PollCount -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Loader
open PTX PTX.Proof

/-- Successful empty polls preceding the next event. A packet is issued after its poll. -/
@[expose] noncomputable def polls (lo hi : Nat) (d : D) : Nat :=
  match d.site with
  | .dec | .first | .second | .beginBar => 0
  | .endBar | .inc | .dispatch => hi - lo
  | .poll => (bits d.counter).toNat - lo
  | _ => (bits d.counter).toNat - lo + 1

private theorem inc_bits {j : Nat} (hj : j + 1 < 2 ^ 32) :
    (bits (.bits 32 (truncBits 32 (bits (V5.Core.b32 j) + 1)))).toNat = j + 1 := by
  rw [bits_b32 (by omega)]
  change (Word32.r32 (Word32.r32 (BitVec.ofNat 64 j + BitVec.ofNat 64 1))).toNat = _
  rw [← BitVec.ofNat_add, Word32.r32_W hj, Word32.r32_W hj]
  simp only [BitVec.toNat_ofNat]
  omega

private theorem finish_polls {lo hi j : Nat} (hj : lo ≤ j) (hl : j < hi) (hh : hi < 2 ^ 31)
    (s : Site) (p : Fin 4) (a b : Value) :
    polls lo hi (finishPair ⟨s,V5.Core.b32 j,V5.Core.b32 hi,a,b⟩ p) = j - lo + 1 := by
  have hw : (bits (V5.Core.b32 j)).toNat = j := by
    rw [bits_b32 (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  fin_cases p <;> simp only [finishPair, polls, hw]
  split_ifs
  · rename_i he
    have hinc := inc_bits (j := j) (by omega)
    rw [he, bits_b32 (by omega : hi < 2^32)] at hinc
    change (bits (V5.Core.b32 hi)).toNat = j + 1 at hinc
    rw [bits_b32 (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hinc
    change hi - lo = j - lo + 1
    omega
  · change (bits (.bits 32 (truncBits 32 (bits (V5.Core.b32 j) + 1)))).toNat - lo = _
    rw [inc_bits (by omega)]
    omega

theorem polls_next {L : Launch} {g lo hi : Nat} {d d' : D} {e : Event}
    (hh : hi < 2 ^ 31) (hlo : lo ≤ hi) (hr : Ref lo hi d)
    (hn : next L g d e = some (some d')) (hc : e.pc = d.site.pc) :
    polls lo hi d' = polls lo hi d + (if V5.okPollAt 2374 e then 1 else 0) := by
  have outside {s : Site} (h : e.pc = s.pc) (hn : s ≠ .poll) : V5.okPollAt 2374 e = false := by
    have hp : s.pc ≠ 2374 := by
      cases s <;> try contradiction
      all_goals first | decide | (rename_i p; fin_cases p <;> decide) |
        (rename_i p b; fin_cases p <;> cases b <;> decide)
    cases e with
    | mk pc ek =>
      cases ek <;> try rfl
      rename_i ok _ _
      cases ok <;> simp_all [V5.okPollAt]
  obtain ⟨s,i,n,a,b⟩ := d
  by_cases hs : s = .poll
  · subst s
    obtain ⟨j,hle,hlt,rfl,rfl⟩ := hr
    simp only [next] at hn
    split at hn <;> try contradiction
    rename_i ok _ _ he
    cases e with
    | mk pc ek =>
      subst hc
      change ek = _ at he
      subst ek
      cases ok <;> cases hn <;> simp [polls, V5.okPollAt, Site.pc]
  simp only [outside hc hs, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  cases s with
  | dec | first | second | beginBar | endBar | inc =>
    first | (obtain ⟨_,_,_,_,_,rfl⟩ := read_next hn; rfl) | (cases hn; rfl) |
      (obtain ⟨rfl,rfl⟩ := hr
       simp only [next, Option.some.injEq] at hn
       subst d'
       rw [bits_b32 (by omega : hi < 2^32), bits_b32 (by omega : lo < 2^32),
         Word32.toSigned_W hh, Word32.toSigned_W (by omega)]
       split <;> simp [polls, bits_b32 (by omega : lo < 2^32), BitVec.toNat_ofNat] <;> omega)
  | poll => contradiction
  | dispatch => cases hn
  | page b => cases b <;> obtain ⟨_,_,_,_,_,rfl⟩ := read_next hn <;> rfl
  | readyBar => simp only [next] at hn; split at hn <;> cases hn <;> rfl
  | arrive | warpBar => cases hn; rfl
  | copy p u =>
    cases u
    · cases hn; rfl
    · cases hn
      obtain ⟨j,hj,hl,rfl,rfl⟩ := hr
      rw [finish_polls hj hl hh]
      change _ = (bits (V5.Core.b32 j)).toNat - lo + 1
      rw [bits_b32 (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  | elect p =>
    simp only [next] at hn
    split at hn <;> try contradiction
    split at hn <;> cases hn
    · rfl
    · obtain ⟨j,hj,hl,rfl,rfl⟩ := hr
      rw [finish_polls hj hl hh]
      change _ = (bits (V5.Core.b32 j)).toNat - lo + 1
      rw [bits_b32 (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

end PTX.Kernels.InklingRelDecode.Proof.Loader

end
end

/-! ## Loader.Producer -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Loader
open PTX PTX.Proof

/-- The arrival is issued by lane zero. Each of the eight copy instructions is
issued by the election winner for its pair. -/

@[expose] def Issue.site : Issue → Site
  | .arrival => .arrive
  | .copy p b => .copy p b

@[expose] def Issue.slot (op : Issue) (r : Nat) := slotTime r + op.site.position

@[expose] def Issue.before (op : Issue) (r : Nat) (d : D) :=
  match d.site with
  | .dec | .first | .second | .beginBar => True
  | .endBar | .inc | .dispatch => False
  | s => (bits d.counter).toNat < r ∨
      ((bits d.counter).toNat=r ∧ s.position≤op.site.position)

theorem Issue.early {op : Issue} {r d} (h : op.before r d) : time d ≤ op.slot r := by
  obtain ⟨s,i,n,a,b⟩ := d
  have pos := position_bound s
  cases s <;> simp only [before,time,slot,slotTime,Lib.Slots.enter,Lib.Slots.reuse,
    Lib.Slots.frame,Lib.Slots.stride] at * <;> omega

theorem Issue.at_slot {op : Issue} {r d} (early : op.before r d) (hit : time d=op.slot r) :
    d.site=op.site ∧ (bits d.counter).toNat=r := by
  have uniquePos (s : Site) :
      s.position=op.site.position → s=op.site := by
    clear early hit
    cases op with
    | arrival => cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)
    | copy p b => revert p b; cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)
  obtain ⟨s,i,n,a,b⟩ := d
  have pos := position_bound s
  have target := position_bound op.site
  by_cases loop : s.inLoop
  · have h : time ⟨s,i,n,a,b⟩=slotTime (bits i).toNat+s.position := by
      cases s <;> first | rfl | cases loop
    rw [h] at hit
    simp only [slot,slotTime,Lib.Slots.frame,Lib.Slots.stride] at hit
    change s=op.site ∧ (bits i).toNat=r
    exact ⟨uniquePos s (by omega),by omega⟩
  · cases s <;> simp only [Site.inLoop] at loop <;> try contradiction
    all_goals simp only [before,time,slot,slotTime,Lib.Slots.frame,Lib.Slots.stride,
      Lib.Slots.enter,Lib.Slots.reuse] at early hit; omega

private theorem finish_earlier {op : Issue} {r j hi s a b} (p : Fin 4)
    (jj : j<r) (rh : r<hi) (lim : hi<2^31) :
    op.before r (finishPair ⟨s,V5.Core.b32 j,V5.Core.b32 hi,a,b⟩ p) := by
  have num : (bits (V5.Core.b32 j)).toNat=j := by
    rw [bits_b32 (by omega),BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  fin_cases p
  all_goals dsimp only [finishPair]
  all_goals try (apply Or.inl; change (bits (V5.Core.b32 j)).toNat<r; rwa [num])
  rw [bits_b32 (by omega : j<2^32),bits_b32 (by omega : hi<2^32)]
  have inc : truncBits 32 (BitVec.ofNat 64 j + 1) = BitVec.ofNat 64 (j+1) := by
    change Word32.r32 (BitVec.ofNat 64 j + BitVec.ofNat 64 1)=_
    rw [←BitVec.ofNat_add]
    exact Word32.r32_W (by omega)
  have diff : BitVec.ofNat 64 (j+1) ≠ BitVec.ofNat 64 hi := by
    intro eq
    have h := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : j+1<2^64),
      Nat.mod_eq_of_lt (by omega : hi<2^64)] at h
    omega
  rw [inc,ite_eq_right_iff.mpr (fun eq => (diff eq).elim)]
  change (bits (V5.Core.b32 (j+1))).toNat<r ∨ ((bits (V5.Core.b32 (j+1))).toNat=r ∧ 0≤_)
  rw [bits_b32 (by omega),BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

@[expose] def Issue.producer (op : Issue) (L : Launch) (g : Nat) (e : Event) : Prop :=
  match op with
  | .arrival => laneOf L g=0
  | .copy .. => ∀ mask inst lead, e.kind=.elect mask inst lead → laneOf L g=lead

private def arriveNext (zero : Bool) := if zero then Site.arrive else Site.page false

private def afterPair (p : Fin 4) : Site :=
  match p.val with
  | 0 => .warpBar 1
  | 1 => .page true
  | 2 => .warpBar 3
  | _ => .poll

/-- The twelve positions at which a packet can branch are finite. Crossing a
producer position in its own iteration requires executing its instruction. -/
private def edgeOk (op : Issue) (s t : Site) :=
  s.position≤op.site.position → s≠op.site → t.position≤op.site.position

private theorem packet_edges (op : Issue) :
    edgeOk op .poll .readyBar ∧ edgeOk op .arrive (.page false) ∧
    (∀ p, edgeOk op (.warpBar p) (.elect p)) ∧
    (∀ p, edgeOk op (.elect p) (.copy p false)) ∧
    (∀ p, edgeOk op (.copy p false) (.copy p true)) ∧
    (∀ b, edgeOk op (.page b) (.warpBar (if b then 2 else 0))) ∧
    (∀ zero, (op=.arrival → zero=true) → edgeOk op .readyBar (arriveNext zero)) ∧
    (∀ p, edgeOk op (.copy p true) (afterPair p)) ∧
    (op=.arrival → ∀ p, edgeOk op (.elect p) (afterPair p)) := by
  unfold edgeOk
  cases op with
  | arrival => (repeat' apply And.intro) <;> decide
  | copy p b => (repeat' apply And.intro) <;> revert p b <;> decide +kernel

private theorem advance {op : Issue} {r d} {s : Site} (old : d.site.inLoop)
    (dest : s.inLoop) (before : op.before r d)
    (miss : d.site=op.site → (bits d.counter).toNat≠r)
    (edge : edgeOk op d.site s) : op.before r {d with site := s} := by
  have eq (d : D) (loop : d.site.inLoop) : op.before r d ↔
      (bits d.counter).toNat<r ∨ ((bits d.counter).toNat=r ∧ d.site.position≤op.site.position) := by
    obtain ⟨s,i,n,a,b⟩ := d; cases s <;> first | rfl | cases loop
  apply (eq _ dest).mpr
  rcases (eq d old).mp before with lo|⟨pos,h⟩
  · exact .inl lo
  · exact .inr ⟨pos,edge h (fun site => miss site pos)⟩

private theorem finish_step {op : Issue} {d lo hi r} (p : Fin 4)
    (origin : d.site=.copy p true ∨ (d.site=.elect p ∧ op=.arrival))
    (ref : Ref lo hi d) (size : hi<2^31) (rh : r<hi) (before : op.before r d)
    (miss : d.site=op.site → (bits d.counter).toNat≠r) :
    op.before r (finishPair d p) := by
  obtain ⟨s,i,n,a,b⟩ := d
  change s=_ ∨ s=_ ∧ _ at origin
  have loop : s.inLoop := by rcases origin with rfl|⟨rfl,_⟩ <;> rfl
  obtain ⟨j,_,jh,rfl,rfl⟩ := ref_loop ref loop
  have num : (bits (V5.Core.b32 j)).toNat=j := by
    rw [bits_b32 (by omega),BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  by_cases lt : j<r
  · exact finish_earlier p lt rh size
  obtain ⟨_,_,_,_,_,_,_,last,skip⟩ := packet_edges op
  have edge : edgeOk op s (afterPair p) := by
    rcases origin with rfl|⟨rfl,arr⟩
    · exact last p
    · exact skip arr p
  have go := advance (d := ⟨s,V5.Core.b32 j,V5.Core.b32 hi,a,b⟩) loop
    (show (afterPair p).inLoop by fin_cases p <;> rfl) before miss edge
  fin_cases p
  · exact go
  · exact go
  · exact go
  · exfalso
    rcases origin with rfl|⟨rfl,rfl⟩
    · change _<r ∨ (_=r ∧ (Site.copy 3 true).position≤op.site.position) at before
      rw [num] at before
      have same : ∀ z : Issue, (Site.copy 3 true).position≤z.site.position →
          Site.copy 3 true=z.site := by
        intro z; cases z with
        | arrival => decide
        | copy p b => revert p b; decide
      exact miss (same _ (before.resolve_left lt).2) (num.trans (before.resolve_left lt).1)
    · change _<r ∨ (_=r ∧ (Site.elect 3).position≤Issue.arrival.site.position) at before
      rw [num] at before
      exact (by decide : ¬ (Site.elect 3).position≤Issue.arrival.site.position)
        (before.resolve_left lt).2

/-- Until the selected instruction fires in block r, the producer remains on
the early side of its slot. The instruction may be selected before the first election. -/
theorem Issue.before_next {op : Issue} {L g lo hi r d dn e} (run : next L g d e=some (some dn))
    (ref : Ref lo hi d) (lim : hi<2^31) (lr : lo≤r) (rh : r<hi) (h : op.before r d)
    (producer : op.producer L g e) (miss : d.site=op.site → (bits d.counter).toNat≠r) :
    op.before r dn := by
  obtain ⟨poll,arr,bar,vote,copy,page,ready,_,_⟩ := packet_edges op
  obtain ⟨s,i,n,a,b⟩ := d
  cases s with
  | dec => cases run; trivial
  | first | second =>
    obtain ⟨_,_,v,_,_,rfl⟩ := read_next run
    trivial
  | page upper =>
    cases upper
    all_goals obtain ⟨_,_,v,_,_,rfl⟩ := read_next run
    · exact advance (by rfl) (by rfl) h miss (page false)
    · exact advance (by rfl) (by rfl) h miss (page true)
  | beginBar =>
    obtain ⟨rfl,rfl⟩ := ref
    simp only [next] at run
    rw [bits_b32 (by omega),bits_b32 (by omega),Word32.toSigned_W lim,
      Word32.toSigned_W (by omega : lo<2^31)] at run
    simp only [show ¬(hi : Int)≤lo by omega,↓reduceIte] at run
    cases run
    change (bits (V5.Core.b32 lo)).toNat<r ∨ ((bits (V5.Core.b32 lo)).toNat=r ∧ 0≤_)
    rw [bits_b32 (by omega),BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  | poll =>
    simp only [next] at run
    split at run <;> try contradiction
    cases run
    split
    · exact advance (by rfl) (by rfl) h miss poll
    · exact h
  | readyBar =>
    cases run
    have zero : op=.arrival → decide (laneOf L g=0)=true := by
      rintro rfl; exact decide_eq_true producer
    have edge := ready _ zero
    by_cases z : laneOf L g=0 <;> simp only [z,decide_true,decide_false,arriveNext,
      Bool.false_eq_true,↓reduceIte] at edge ⊢ <;> exact advance (by rfl) (by rfl) h miss edge
  | arrive => cases run; exact advance (by rfl) (by rfl) h miss arr
  | warpBar p => cases run; exact advance (by rfl) (by rfl) h miss (bar p)
  | elect p =>
    simp only [next] at run
    split at run <;> try contradiction
    rename_i mask inst lead kind
    split at run
    · cases run; exact advance (by rfl) (by rfl) h miss (vote p)
    · rename_i lose
      cases run
      have arrival : op=.arrival := by
        cases op with
        | arrival => rfl
        | copy => exact False.elim (lose (producer mask inst lead kind))
      exact finish_step p (.inr ⟨rfl,arrival⟩) ref lim rh h miss
  | copy p b' =>
    cases b' <;> cases run
    · exact advance (by rfl) (by rfl) h miss (copy p)
    · exact finish_step p (.inl rfl) ref lim rh h miss
  | inc | endBar | dispatch => exact False.elim h

end PTX.Kernels.InklingRelDecode.Proof.Loader

end
end

/-! ## Loader.Publication -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Loader
open PTX

/-- Barrier-1 count relative to the start of the current dispatch round. -/
@[expose] def publicationPhase : Site → Nat
  | .dec | .first | .second | .beginBar => 1
  | .inc | .dispatch => 3
  | _ => 2

private theorem site_hit_Publication (s : Site)
    : s.pc ∈ Lib.barOneSites ↔ s = .beginBar ∨ s = .endBar := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

theorem publication_next {L g d ev dn} (hn : next L g d ev = some (some dn)) :
    publicationPhase dn.site = publicationPhase d.site +
      (if d.site.pc ∈ Lib.barOneSites then 1 else 0) := by
  simp only [site_hit_Publication]
  obtain ⟨s,c,l,p,q⟩ := d
  cases s
  case first | second =>
    obtain ⟨_,_,_,_,_,rfl⟩ := read_next hn
    rfl
  case page b =>
    cases b <;> obtain ⟨_,_,_,_,_,rfl⟩ := read_next hn <;> rfl
  case copy j b =>
    cases b <;> simp only [next,finishPair] at hn
    all_goals repeat' split at hn
    all_goals cases hn
    all_goals rfl
  all_goals simp only [next,finishPair] at hn
  all_goals repeat' split at hn
  all_goals cases hn
  all_goals rfl

end PTX.Kernels.InklingRelDecode.Proof.Loader

end
end

/-! ## Loader.Requests -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Loader
open PTX

/-- Requests relative to the start of the current dispatch round, which has made the head's. -/
@[expose] def requestPhase : Site → Nat
  | .dec => 1
  | .inc => 2
  | .dispatch => 3
  | _ => 2

private theorem site_hit_Requests (s : Site) :
    s.pc ∈ Lib.requestPcs ↔ s = .dec ∨ s = .inc ∨ s = .dispatch := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

theorem request_next {L g d ev dn} (step : next L g d ev = some (some dn)) :
    requestPhase dn.site = requestPhase d.site +
      (if d.site.pc ∈ Lib.requestPcs then 1 else 0) := by
  simp only [site_hit_Requests]
  obtain ⟨s,c,l,p,q⟩ := d
  cases s
  case first | second =>
    obtain ⟨_,_,_,_,_,rfl⟩ := read_next step
    rfl
  case page b =>
    cases b <;> obtain ⟨_,_,_,_,_,rfl⟩ := read_next step <;> rfl
  case copy j b =>
    cases b <;> simp only [next,finishPair] at step
    all_goals repeat' split at step
    all_goals cases step
    all_goals rfl
  all_goals simp only [next,finishPair] at step
  all_goals repeat' split at step
  all_goals cases step
  all_goals rfl

end PTX.Kernels.InklingRelDecode.Proof.Loader

end
end

/-! ## Loader.CopyShape -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Loader
open PTX PTX.Proof

theorem copy_instr (p : Fin 4) (half : Bool) :
    let pc := (Site.copy p half).pc
    ∃ guard dst coords, kernel.code[pc]? = some ⟨guard,
      .cpTensor false false dst 0 (.reg 1949) coords 580 0 none .tile⟩ := by
  fin_cases p <;> cases half
  · exact ⟨_, _, _, (code_at% 2389)⟩
  · exact ⟨_, _, _, (code_at% 2391)⟩
  · exact ⟨_, _, _, (code_at% 2394)⟩
  · exact ⟨_, _, _, (code_at% 2396)⟩
  · exact ⟨_, _, _, (code_at% 2404)⟩
  · exact ⟨_, _, _, (code_at% 2406)⟩
  · exact ⟨_, _, _, (code_at% 2410)⟩
  · exact ⟨_, _, _, (code_at% 2412)⟩

theorem copy_site (s : Site) :
    s.pc ∈ [2389, 2391, 2394, 2396, 2404, 2406, 2410, 2412] → ∃ p half, s=.copy p half := by
  cases s <;> first | exact fun _ => ⟨_,_,rfl⟩ |
    (repeat' first | decide +kernel | (rename_i j; revert j))

/-- All eight issue sites debit the same ready slot by the descriptor's full byte count. -/
theorem copy_regs {Q : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {x : BitVec 64}
    {p : Fin 4} {half : Bool} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    {addr : Nat} {sp : TensorCopy.Spec} (hp : Pre Q L mem0) (hi : x.toNat < 2 ^ 31)
    (hptr : t.regs 1949 = some (.ptr 64 true (.param (param "1")) 0))
    (h580 : t.regs 580 = some (.bits 32 (readyWord L x)))
    (hc : kernel.code[(Site.copy p half).pc]? = some ins)
    (hf : Fires (Site.copy p half).pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (he : e.kind = .tensorIssue addr sp) :
    addr = Q.kvMap ∧ sp.mbar = Iface.kvReadyLoc L (g / L.block) ⟨x.toNat % 3, by omega⟩ ∧
      TensorTransfer.bytes sp.descriptor = 8192 := by
  obtain ⟨guard, dst, coords, hop⟩ := copy_instr p half
  obtain rfl := Option.some.inj (hc.symm.trans hop)
  have hbar := ready_location (g := g) hp hi h580
  obtain ⟨hm, hb, desc, hd, _, hs, _⟩ := tensorLoadCopy_ok (Lib.fires_tensor_copy hf he)
  obtain ⟨decl, hobj⟩ := Lib.tensor_map_param hptr hm
  obtain ⟨_, ha⟩ := Prod.mk.inj (Option.some.inj (hobj.symm.trans hp.paramKv))
  refine ⟨ha, (Except.ok.inj ((show mbarLoc L g t 580 0 = .ok sp.mbar from hb).symm.trans hbar)),
    ?_⟩
  rw [ha] at hd
  have hmaps := Option.some.inj (hd.symm.trans hp.mapKvBind)
  rw [hs]
  exact (congrArg (fun m : (o : Nat) × TensorDescriptor.Descriptor o =>
    TensorTransfer.bytes m.2) hmaps).trans (by
    simp [TensorTransfer.bytes, mapKv, TensorTile.count, TensorTile.rows, TensorTile.rowsOf,
      TensorTile.step, TensorDescriptor.Format.bytes])

/-- `copy_regs` for the native loader state. -/
theorem copy_slot5 {Q : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {R : Nat → Option Value}
    {i n a b : Value} {p : Fin 4} {half : Bool} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} {addr : Nat} {sp : TensorCopy.Spec} (hp : Pre Q L mem0)
    (hi : (Ref.Loader.bits i).toNat < 2 ^ 31)
    (hptr : t.regs 1949 = some (.ptr 64 true (.param (param "1")) 0))
    (ht : Ref.Loader.AtD Q L g R ⟨.copy p half,i,n,a,b⟩ t)
    (hc : kernel.code[(Site.copy p half).pc]? = some ins)
    (hf : Fires (Site.copy p half).pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (he : e.kind = .tensorIssue addr sp) :
    addr = Q.kvMap ∧ sp.mbar = Iface.kvReadyLoc L (g / L.block)
      ⟨(Ref.Loader.bits i).toNat % 3, by omega⟩ ∧ TensorTransfer.bytes sp.descriptor = 8192 := by
  obtain ⟨-, -, -, -, -, -, hpr, -⟩ := ht
  have h580 := full_reg5 (pair_full hpr)
  exact copy_regs (x := Ref.Loader.bits i) hp hi hptr h580 hc hf he

end PTX.Kernels.InklingRelDecode.Proof.Loader

end
end

/-! ## Loader.CopyPend -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Loader
open PTX

/-- Whether an event is a tensor copy issue. -/
@[expose]
def tensorEv (e : Event) : Bool := match e.kind with | .tensorIssue .. => true | _ => false

/-- Whether an event is an election won by `lane`. -/
@[expose] def winnerEv (lane : Nat) (e : Event) : Bool :=
  match e.kind with | .elect _ _ lead => lead == lane | _ => false

@[expose] def Site.isCopy : Site → Bool | .copy .. => true | _ => false

/-- Copies still owed to the election the lane has won. -/
@[expose] def Site.pend : Site → Nat | .copy _ false => 2 | .copy _ true => 1 | _ => 0

theorem winner_off (l : Nat) (e : Event) (h : isElectEv e = false) :
    winnerEv l e = false := by
  obtain ⟨p,k⟩ := e
  cases k <;> first | rfl | exact absurd h (by simp [isElectEv])

private theorem finish_pend (d : D) (p : Fin 4) : (finishPair d p).site.pend = 0 := by
  fin_cases p <;> try rfl
  change (if _ then Site.endBar else .poll).pend = 0
  split <;> rfl

/-- Each won election owes two copies, one per issue. -/
theorem pend_next {L g d dn ev} (hn : next L g d ev = some (some dn))
    (el : (¬ ∃ p, d.site = .elect p) → isElectEv ev = false)
    (tn : d.site.isCopy = true → tensorEv ev = true)
    (nt : d.site.isCopy = false → tensorEv ev = false) :
    (tensorEv ev).toNat + dn.site.pend =
      d.site.pend + 2 * (winnerEv (laneOf L g) ev).toNat := by
  obtain ⟨s,i,n,a,b⟩ := d
  by_cases ise : ∃ p, s = .elect p
  · obtain ⟨p,rfl⟩ := ise
    obtain ⟨pc,k⟩ := ev
    cases k with
    | elect mask inst lead =>
      simp only [next] at hn
      split at hn
      · rename_i hl
        cases hn
        simp [tensorEv, winnerEv, Site.pend, ← hl]
      · rename_i hl
        cases hn
        rw [finish_pend]
        simp [tensorEv, winnerEv, Site.pend, Ne.symm hl]
    | _ => cases hn
  · have noel := winner_off (laneOf L g) ev (el ise)
    rw [noel]
    by_cases hc : s.isCopy = true
    · have t1 := tn hc
      obtain ⟨p,u,rfl⟩ : ∃ p u, s = .copy p u := by
        cases s <;> first | exact ⟨_,_,rfl⟩ | exact absurd hc (by simp [Site.isCopy])
      rw [t1]
      cases u <;> cases hn
      · rfl
      · rw [finish_pend]; rfl
    · have hc' : s.isCopy = false := by simpa using hc
      rw [nt hc']
      have z : s.pend = 0 := by
        cases s <;> first | rfl | exact absurd hc' (by simp [Site.isCopy])
      rw [z]
      cases s with
      | copy => simp [Site.isCopy] at hc'
      | elect p => exact (ise ⟨p,rfl⟩).elim
      | poll =>
        simp only [next] at hn
        split at hn <;> try contradiction
        split at hn <;> cases hn <;> rfl
      | first | second => obtain ⟨_,_,_,_,_,rfl⟩ := read_next hn; rfl
      | page u => cases u <;> obtain ⟨_,_,_,_,_,rfl⟩ := read_next hn <;> rfl
      | beginBar | readyBar =>
        simp only [next] at hn; split at hn <;> cases hn <;> rfl
      | dispatch => cases hn
      | _ => cases hn; rfl

/-- A site at a tensor-load position is one of the eight copies. -/
theorem site_of_copyPc (s : Site) (h : s.pc ∈ [2389,2391,2394,2396,2404,2406,2410,2412]) :
    ∃ p u, s = .copy p u := by
  cases s <;> first | exact ⟨_,_,rfl⟩ | (repeat' first | exact absurd h (by decide) |
    (rename_i j; revert j; decide +kernel))

theorem copy_place (p : Fin 4) (u : Bool) :
    owed (.copy p u) = 3 - p.val ∧ (Site.copy p u).pend = (if u then 1 else 2) ∧
      (Site.copy p u).pc = [2389,2394,2404,2410][p.val]! + (if u then 2 else 0) :=
  ⟨rfl, by cases u <;> rfl, rfl⟩

end PTX.Kernels.InklingRelDecode.Proof.Loader

end
end

/-! ## Loader.PreElect -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Loader
open PTX

/-- Before any election an active Loader is no later than its first election.
A split with no recurrent block may already have finished at this point. -/
theorem pre_elect_time {lo hi : Nat} {d : D} (work : lo<hi) (limit : hi<2^31)
    (ref : Ref lo hi d) (bal : owed d.site=4*polls lo hi d) :
    time d ≤ Lib.Slots.frame lo + 5 ∧ d.site ≠ .inc := by
  obtain ⟨s,i,n,a,b⟩ := d
  have low (loop : s.inLoop) : lo ≤ (bits i).toNat := by
    obtain ⟨j,start,stop,word,_⟩ := ref_loop ref loop
    change i = V5.Core.b32 j at word
    rw [word]
    rwa [bits_b32 (by omega),BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  cases s
  case' page u => cases u
  case' warpBar p => fin_cases p
  case' elect p => fin_cases p
  case' copy p u => fin_cases p <;> cases u
  all_goals simp only [owed,polls] at bal
  all_goals try omega
  all_goals constructor
  all_goals try solve | intro h; cases h
  all_goals try solve | simp [time,Lib.Slots.frame,Lib.Slots.enter,Lib.Slots.reuse]; omega
  all_goals have le := low rfl
  all_goals have eq : (bits i).toNat=lo := by omega
  all_goals simp [time,slotTime,eq,Site.position]

private theorem pair_not_dispatch (d : D) (p : Fin 4) : (finishPair d p).site ≠ .dispatch := by
  fin_cases p <;> try solve | intro h; cases h
  change (if _ then Site.endBar else .poll) ≠ _
  split <;> exact nofun

theorem before_dispatch {L g d sn e} (step : next L g d e=some (some sn))
    (back : sn.site=.dispatch) : d.site=.inc := by
  obtain ⟨s,i,n,a,b⟩ := d
  cases s
  case inc => rfl
  case first | second => obtain ⟨_,_,_,_,_,rfl⟩ := read_next step; cases back
  case page u => cases u <;> obtain ⟨_,_,_,_,_,rfl⟩ := read_next step <;> cases back
  case copy p u =>
    cases u <;> cases step
    · cases back
    · exact (pair_not_dispatch _ p back).elim
  case elect p =>
    simp only [next] at step
    split at step <;> try contradiction
    split at step <;> cases step
    · cases back
    · exact (pair_not_dispatch _ p back).elim
  all_goals simp only [next] at step
  all_goals repeat' split at step
  all_goals cases step
  all_goals cases back

end PTX.Kernels.InklingRelDecode.Proof.Loader

end
end

/-! ## Loader.RegLedger -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Loader
open PTX

theorem reg_ledger (s : Site) :
    Lib.ledgerOk s.pc (publicationPhase s) (requestPhase s) = true := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

theorem request_group (s : Site) (h : s.pc ∈ Lib.requestPcs) : Lib.workerReq s.pc = true := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

end PTX.Kernels.InklingRelDecode.Proof.Loader

end
end

/-! ## Loader.CopyFoot -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Loader
open PTX PTX.Proof Word32

private def dstReg (p : Fin 4) (half : Bool) :=
  (if half then [585,589,594,596] else [582,587,592,595])[p.val]!

@[expose] def boxOffset (p : Fin 4) (half : Bool) :=
  (if half then [16384,114688,24576,122880] else [0,98304,8192,106496])[p.val]!

private theorem fetch (p : Fin 4) (half : Bool) :
    ∃ guard coords, kernel.code[(Site.copy p half).pc]? = some ⟨guard,
      .cpTensor false false (dstReg p half) 0 (.reg 1949) coords 580 0 none .tile⟩ := by
  fin_cases p <;> cases half
  · exact ⟨_,_,(code_at% 2389)⟩
  · exact ⟨_,_,(code_at% 2391)⟩
  · exact ⟨_,_,(code_at% 2394)⟩
  · exact ⟨_,_,(code_at% 2396)⟩
  · exact ⟨_,_,(code_at% 2404)⟩
  · exact ⟨_,_,(code_at% 2406)⟩
  · exact ⟨_,_,(code_at% 2410)⟩
  · exact ⟨_,_,(code_at% 2412)⟩

private noncomputable def tile (L : Launch) (x : BitVec 64) :=
  add32 (r32 (BitVec.ofNat 64 L.sharedBase)) (mad32 (quotient x) (i32 (-98304)) (shl x 15))

private theorem add_zero_tile (L : Launch) (x : BitVec 64) : addi (tile L x) 0 = tile L x := by
  have key (v : BitVec 64) : addi (r32 v) 0 = r32 v := by
    have hz : i32 0 = 0 := rfl
    simp only [addi, hz, add_zero, r32, V5.Core.truncBits_idem]
  exact key _

private theorem dst_reg (p : Fin 4) (half : Bool) : Ref.Loader.rDst p half = dstReg p half := by
  fin_cases p <;> cases half <;> kernel_rfl

private theorem tileW_eq (L : Launch) (x : BitVec 64) : Ref.Loader.tileW L x = tile L x := by
  rw [Ref.Loader.tileW, Ref.Loader.sh15W, shlW_eq _ (by decide), qW_eq]
  rfl

private theorem register (L : Launch) (x : BitVec 64) (p : Fin 4) (half : Bool) :
    Ref.Loader.dstW L x p half = addi (tile L x) (boxOffset p half : Int) := by
  have h (k : Nat) : Ref.Loader.addW (tile L x) (Ref.Loader.imm k) = addi (tile L x) k := by
    simp only [Ref.Loader.addW, Ref.Loader.imm, V5.Core.truncBits_idem, addi]
  have hb : ∀ p half, Ref.Loader.boxOff p half = boxOffset p half := by decide
  unfold Ref.Loader.dstW
  rw [hb, tileW_eq]
  split
  · rename_i h0
    rw [h0]
    exact (add_zero_tile L x).symm
  · exact h _

private theorem boxOffset_split (p : Fin 4) (half : Bool) :
    boxOffset p half ≤ 24576 ∨ 98304 ≤ boxOffset p half := by
  fin_cases p <;> cases half <;> decide

/-- Each of the eight transfers misses the count and role words for every
possible signed counter and every source coordinate. -/
theorem copy_footprint {Q L m g R i n a b p half t ins e o addr sp}
    (hp : Pre Q L m) (ptr : t.regs 1949 = some (.ptr 64 true (.param (param "1")) 0))
    (ht : Ref.Loader.AtD Q L g R ⟨.copy p half,i,n,a,b⟩ t)
    (hc : kernel.code[(Site.copy p half).pc]? = some ins)
    (hf : Fires (Site.copy p half).pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (he : e.kind=.tensorIssue addr sp) :
    (⟨sp.outer,sp.descriptor⟩ : (n : Nat) × TensorDescriptor.Descriptor n) =
      ⟨1,mapKv Q.kvBase Q.slotStride Q.rows Q.kvClass⟩ ∧
    (∀ {x y z l}, TensorCopy.writeLoc sp x y z=some l →
      l.addr<L.sharedBase+196608 ∨ L.sharedBase+213340≤l.addr) ∧
    ((Ref.Loader.bits i).toNat<2^31 → ∀ {x y z l}, TensorCopy.writeLoc sp x y z=some l →
      l.cta=g/L.block ∧ Iface.InSlot L ((Ref.Loader.bits i).toNat%3) l.addr ∧
        L.sharedBase+32768*((Ref.Loader.bits i).toNat%3)+boxOffset p half ≤ l.addr ∧
        l.addr < L.sharedBase+32768*((Ref.Loader.bits i).toNat%3)+boxOffset p half+8192) ∧
    ((Ref.Loader.bits i).toNat<2^31 → sp.sharedBase =
      ⟨.shared,g/L.block,L.sharedBase+32768*((Ref.Loader.bits i).toNat%3)+boxOffset p half⟩) := by
  obtain ⟨guard,coords,get⟩ := fetch p half
  obtain rfl := Option.some.inj (hc.symm.trans get)
  obtain ⟨-, -, -, -, -, -, -, -, dest⟩ := ht
  have bound : boxOffset p half ≤ 122880 := by fin_cases p <;> cases half <;> decide
  rw [dst_reg, register] at dest
  let dst := addi (tile L (Ref.Loader.bits i)) (boxOffset p half : Int)
  have dword : dst = BitVec.ofNat 64 dst.toNat := by simp
  change t.regs _=some (.bits 32 dst) at dest
  rw [dword] at dest
  have low : dst.toNat<2^32 := by
    change (truncBits 32 _).toNat<2^32
    simp only [truncBits,BitVec.toNat_ofNat]; omega
  have issue := Lib.fires_tensor_copy hf he
  have location := Except.ok.inj ((Lib.tensor_copy_box issue).1.symm.trans
    (V5.Core.sharedEffAddr_b32
      (L := L) (g := g) (a := dst.toNat) dest low))
  obtain ⟨map,_,_,bind,_,spec,_⟩ := tensorLoadCopy_ok issue
  obtain ⟨_,obj⟩ := Lib.tensor_map_param ptr map
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj (obj.symm.trans hp.paramKv))
  have descriptor : (⟨sp.outer,sp.descriptor⟩ : (n : Nat) × TensorDescriptor.Descriptor n) =
      ⟨1,mapKv Q.kvBase Q.slotStride Q.rows Q.kvClass⟩ := by
    rw [spec]
    exact Option.some.inj (bind.symm.trans hp.mapKvBind)
  refine ⟨descriptor,?_,?_,?_⟩
  · intro x y z l byte
    obtain ⟨_,_,lo,hi⟩ := Lib.map_foot (Q := Q) descriptor byte
    rw [location] at lo hi
    have apart := tile_separate L (Ref.Loader.bits i) _ bound hp.sharedRange
    change dst.toNat+8192≤_ ∨ _≤dst.toNat at apart
    dsimp only at lo hi
    omega
  · intro small x y z l byte
    obtain ⟨_,cta,lo,hi⟩ := Lib.map_foot (Q := Q) descriptor byte
    rw [location] at lo hi cta
    have where_ := tile_slot L (Ref.Loader.bits i) _ bound hp.sharedRange small
    change dst.toNat=_ at where_
    dsimp only at lo hi cta
    refine ⟨cta,?_,by omega,by omega⟩
    have split := boxOffset_split p half
    unfold Iface.InSlot
    omega
  · intro small
    rw [location]
    exact congrArg (Loc.mk .shared (g/L.block))
      (tile_slot L (Ref.Loader.bits i) _ bound hp.sharedRange small)

end PTX.Kernels.InklingRelDecode.Proof.Loader

end
end

/-! ## Loader.PageAddr -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Loader
open PTX PTX.Proof Word32

private theorem shl7_W {a : Nat} (h : a * 128 < 2 ^ 32) : shl (W a) 7 = W (128 * a) := by
  have hi : (i32 (7 : Int)).toNat = 7 := by decide
  simp only [shl]
  rw [hi]
  split_ifs with h8
  · exact absurd h8 (by decide)
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, r32, W, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft]
  rw [Nat.shiftLeft_eq]
  have ha : a < 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show a % 2 ^ 32 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt ha]
  omega

private theorem wide_W {a c : Nat} (ha : a < 2 ^ 31) (hc : 4 * a + c < 2 ^ 64) :
    wide (W a) (W c) = W (4 * a + c) := by
  have h1 : toSigned 32 (r32 (W a)) = a := by rw [r32_W (by omega)]; exact toSigned_W ha
  simp only [wide, intOf, ite_true, h1]
  have hc64 : c % 2 ^ 64 = c := Nat.mod_eq_of_lt (by omega)
  have h2 : toSigned 64 (truncBits 64 (W c)) = c ∨
      toSigned 64 (truncBits 64 (W c)) = c - 2 ^ 64 := by
    simp only [toSigned, truncBits, W, BitVec.toNat_ofNat, hc64]
    split_ifs <;> simp_all
  apply BitVec.eq_of_toNat_eq
  rcases h2 with h2 | h2 <;> rw [h2] <;>
    simp only [intBits, truncBits, W, BitVec.toNat_ofNat, BitVec.toNat_ofInt] <;> omega

private theorem page_word {sp j x z sb bt B : Nat} (hs : sp * j + x < B) (hB : B * 128 < 2 ^ 31)
    (hsp : sp < 2 ^ 32) (hj : j < 2 ^ 32) (_hx : x < 2 ^ 32) (hz : z < 2 ^ 32) (hsb : sb < 2 ^ 32)
    (hzs : sb * z < 2 ^ 31) (hbt : bt + 4 * (sb * z) + 8 * (sp * j + x) + 8 ≤ 2 ^ 64) :
    wide (shrs (shl (mad32 (W sp) (W j) (W x)) 7) 6)
      (wide (mul32 (W sb) (W z)) (W bt)) = W (bt + 4 * (sb * z) + 8 * (sp * j + x)) := by
  have hn : sp * j + x < 2 ^ 24 := by omega
  rw [mad32_W hsp hj (by omega), shl7_W (by omega), mul32_W hsb hz (by omega)]
  have hsh : shrs (W (128 * (sp * j + x))) ((6 : Nat) : Int) = W (2 * (sp * j + x)) := by
    rw [toNat_shrs_W (by omega) (by omega)]
    congr 2
    omega
  rw [show (6 : Int) = ((6 : Nat) : Int) from rfl, hsh]
  rw [wide_W hzs (by omega), wide_W (by omega) (by omega)]
  congr 1
  omega

private theorem page_site (s : Site) :
    s.pc = 2382 ∨ s.pc = 2399 → s = .page false ∨ s = .page true := by
  cases s <;> decide +revert

private theorem page_loop : ∀ b, (Site.page b).inLoop = true := by decide

/-- The block-table word pair of loop index `j`: the address and the slab bounds. -/
theorem page_value {Q L m g j} (hp : Pre Q L m) (hg : g < L.threads)
    (hj : j < Lib.blocksOf Q L (g / L.block)) :
    ∃ A, wide (shrs (shl (mad32 (bits (V5.Core.b32 (Q.splits % 2 ^ 32))) (bits (V5.Core.b32 j))
        (r32 (BitVec.ofNat 64 ((L.ctaidOf (g / L.block)).get .x)))) 7) 6)
      (wide (mul32 (bits (V5.Core.b32 (Q.strideBt % 2 ^ 32)))
        (r32 (BitVec.ofNat 64 ((L.ctaidOf (g / L.block)).get .z)))) (BitVec.ofNat 64 Q.btBase))
        = BitVec.ofNat 64 A ∧
      A = Q.btBase + 4 * (Q.strideBt * (L.ctaidOf (g / L.block)).get .z) +
        8 * (Q.splits * j + (L.ctaidOf (g / L.block)).get .x) ∧
      Q.splits * j + (L.ctaidOf (g / L.block)).get .x <
        Q.blocks ((L.ctaidOf (g / L.block)).get .z) ∧
      ∀ δ < 2, ∀ kk < 4, Q.reads (A + 4 * δ + kk) ∧ A + 4 * δ + kk < 2 ^ 64 := by
  obtain ⟨hx, -, hz⟩ := Lib.coordinate_bounds hp hg
  generalize hxx : (L.ctaidOf (g / L.block)).get .x = x at hx ⊢
  generalize hzz : (L.ctaidOf (g / L.block)).get .z = z at hz ⊢
  have hnum : j < Q.numIters z x := by rw [← hxx, ← hzz]; exact hj
  have hsp := hp.splitsRange
  have hsc := hp.scalarsRange
  have hseq := hp.seqRange z hz
  have hb := hp.bRange
  have hlt : Q.splits * j + x < Q.blocks z := by
    unfold Params.numIters at hnum
    have := (Nat.le_div_iff_mul_le hp.splitsPos).mp hnum
    rw [Nat.succ_mul, Nat.mul_comm j] at this
    omega
  have hB : Q.blocks z * 128 < 2 ^ 31 := by unfold Params.blocks; omega
  have hidx := hp.btIndexRange z hz 0 (by omega)
  rw [Nat.add_zero, Nat.mul_comm] at hidx
  have hjr : j < 2 ^ 31 := by
    have := Lib.iter_range hp hg
    rw [hxx, hzz] at this
    omega
  have hbound : ∀ δ < 2, ∀ kk < 4, Q.reads (Q.btBase + 4 * (Q.strideBt * z) + 8 * (Q.splits * j + x)
      + 4 * δ + kk) := by
    intro δ hδ kk hk
    right; right; right; right; right
    refine ⟨z, hz, 2 * (Q.splits * j + x) + δ, by omega, kk, hk, ?_⟩
    rw [Nat.mul_comm Q.strideBt z]
    omega
  have hrange := fun δ hδ kk hk => hp.readsRange _ (hbound δ hδ kk hk)
  have last := hrange 1 (by omega) 3 (by omega)
  refine ⟨Q.btBase + 4 * (Q.strideBt * z) + 8 * (Q.splits * j + x), ?_, rfl, hlt,
    fun δ hδ kk hk => ⟨hbound δ hδ kk hk, hrange δ hδ kk hk⟩⟩
  have e1 : Q.splits % 2 ^ 32 = Q.splits := Nat.mod_eq_of_lt (by omega)
  have e2 : Q.strideBt % 2 ^ 32 = Q.strideBt := Nat.mod_eq_of_lt (by omega)
  rw [e1, e2, bits_b32 (j := Q.splits) (by omega), bits_b32 (j := j) (by omega),
    bits_b32 (j := Q.strideBt) (by omega), r32_W (n := x) (by omega),
    r32_W (n := z) (by omega)]
  exact page_word hlt hB (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)


private theorem addr0_wide (Q : Params) (L : Launch) (g : Nat) (i : BitVec 64) :
    Ref.Loader.addr0W Q L g i =
      wide (shrs (shl (mad32 (bits (V5.Core.b32 (Q.splits % 2 ^ 32))) i
        (r32 (BitVec.ofNat 64 ((L.ctaidOf (g / L.block)).get .x)))) 7) 6)
      (wide (mul32 (bits (V5.Core.b32 (Q.strideBt % 2 ^ 32)))
        (r32 (BitVec.ofNat 64 ((L.ctaidOf (g / L.block)).get .z))))
        (BitVec.ofNat 64 Q.btBase)) := by
  rw [bits_b32 (Nat.mod_lt _ (by decide)), bits_b32 (Nat.mod_lt _ (by decide))]
  have h7 : (i32 (7 : Int)).toNat = 7 := by decide
  have h6 : (i32 (6 : Int)).toNat = 6 := by decide
  have h4 : intOf .s 32 (truncBits 32 (Ref.Loader.imm 4)) = 4 := by decide
  simp only [Ref.Loader.addr0W, Ref.Loader.madWideW, Ref.Loader.shrSW, Ref.Loader.slabW,
    Ref.Loader.shlW, Ref.Loader.madW, Ref.Loader.btReqW, Ref.Loader.mulW, Ref.Loader.inW,
    Ref.Loader.ctaW, wide, shrs, shl, h7, h6, h4]
  simp

/-- `page_acc` for the native loader state. -/
theorem page_acc5 {Q L m g R0 a bs lo hi} {d : D} {t : TState} {ins o}
    (hp : Pre Q L m) (hg : g < L.threads) (hat : Ref.Loader.AtD Q L g R0 d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (fire : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) ⟨d.site.pc, .rd a bs⟩ o)
    (hh : hi = Lib.blocksOf Q L (g / L.block)) (hr : Ref lo hi d)
    (site : d.site.pc = 2382 ∨ d.site.pc = 2399) :
    ∃ j s, d.counter = V5.Core.b32 j ∧ j < 2 ^ 31 ∧
      s = 2 * (Q.splits * j + (L.ctaidOf (g / L.block)).get .x) +
        (if d.site.pc = 2382 then 0 else 1) ∧
      s < 2 * Q.blocks ((L.ctaidOf (g / L.block)).get .z) ∧
      a = Lib.globalWordAcc
        (Q.btBase + 4 * (Q.strideBt * (L.ctaidOf (g / L.block)).get .z + s)) := by
  obtain ⟨s, i, n, a', b'⟩ := d
  have hs : s = .page false ∨ s = .page true := page_site s site
  obtain ⟨-, sub, -, -, -, regs⟩ := hat
  have hsub : t.sub = 0 := by
    rcases hs with rfl | rfl <;> exact sub
  obtain ⟨j, -, hjl, hcnt, -⟩ := ref_loop hr (by rcases hs with rfl | rfl <;> exact page_loop _)
  change i = V5.Core.b32 j at hcnt
  have hj31 : j < 2 ^ 31 := by
    have := Lib.iter_range hp hg
    have e : hi = Q.numIters ((L.ctaidOf (g / L.block)).get .z)
      ((L.ctaidOf (g / L.block)).get .x) := hh
    omega
  subst hcnt
  obtain ⟨A, hA, hAe, hlt, hok⟩ := page_value (j := j) hp hg (hh ▸ hjl)
  have hbits : Ref.Loader.bits (V5.Core.b32 j) = bits (V5.Core.b32 j) := rfl
  have word : Ref.Loader.addr0W Q L g (Ref.Loader.bits (V5.Core.b32 j)) = BitVec.ofNat 64 A := by
    rw [hbits, addr0_wide, ← hA]
  have conv (δ : Nat) : A + 4 * δ = Q.btBase + 4 * (Q.strideBt *
      (L.ctaidOf (g / L.block)).get .z + (2 * (Q.splits * j + (L.ctaidOf (g / L.block)).get .x)
      + δ)) := by rw [hAe]; ring
  rcases hs with rfl | rfl
  · have reg : t.regs 2053 = some (.bits 64 (BitVec.ofNat 64 A)) := by
      rw [← word, show 2053 = Ref.Loader.rAddr0 by decide +kernel]
      exact regs.2.2.2
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_load_205)
    rcases Lib.fires_global_word_load hsub reg fire with ⟨_, h⟩ | ⟨_, h⟩
    · have eq := (Kind.rd.inj h).1
      have := (hok 0 (by decide) 3 (by decide)).2
      refine ⟨j, 2 * (Q.splits * j + (L.ctaidOf (g / L.block)).get .x) + 0, rfl, hj31,
        by simp [Site.pc], by omega, ?_⟩
      rw [← conv 0, eq]
      simp only [Nat.mul_zero, Nat.add_zero] at this ⊢
      simp [truncBits, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (show A < 18446744073709551616 by omega)]
    · cases h
  · have reg : t.regs 2054 = some (.bits 64 (Ref.Loader.add64W (BitVec.ofNat 64 A)
        (BitVec.ofInt 64 4))) := by
      rw [← word, show 2054 = Ref.Loader.rAddr1 by decide +kernel]
      exact regs.2.2.1
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_load_206)
    rcases Lib.fires_global_word_load hsub reg fire with ⟨_, h⟩ | ⟨_, h⟩
    · have eq := (Kind.rd.inj h).1
      have := (hok 1 (by decide) 3 (by decide)).2
      refine ⟨j, 2 * (Q.splits * j + (L.ctaidOf (g / L.block)).get .x) + 1, rfl, hj31,
        by simp [Site.pc], by omega, ?_⟩
      rw [← conv 1, eq]
      simp only [Ref.Loader.add64W, truncBits, BitVec.toNat_ofNat]
      simp
      rw [Nat.mod_eq_of_lt (show A + 4 < 18446744073709551616 by omega)]
    · cases h

end PTX.Kernels.InklingRelDecode.Proof.Loader

end
end

/-! ## Loader.Safe -/

section

public section

/-! # The sites of the loader are not undefined behaviour: templates and no death. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Loader
open PTX PTX.Proof Word32

noncomputable section
set_option maxRecDepth 100000

variable {A : List Assumption} {Q : Params} {L : Launch} {m : Mem0} {g : Nat} {w : Value}
  {rest : Nat → Value} {t : TState}

theorem b32_trunc (x : BitVec 64) :
    Value.bits 32 (truncBits 32 x) = V5.Core.b32 (truncBits 32 x).toNat := by
  unfold V5.Core.b32
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat]
  omega

theorem trunc_lt (x : BitVec 64) : (truncBits 32 x).toNat < 2 ^ 32 := by
  simp only [truncBits, BitVec.toNat_ofNat]; omega

theorem col_al0 {c0 : BitVec 64} (h : c0.toNat % 8 = 0) (c : BitVec 64) :
    (mul32 c0 c).toNat % 8 = 0 := by
  simp only [mul32, r32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_mul]
  have hF : c0.toNat % 2 ^ 32 % 2 ^ 64 % 8 = 0 := by omega
  have hP : c0.toNat % 2 ^ 32 % 2 ^ 64 * (c.toNat % 2 ^ 32 % 2 ^ 64) % 8 = 0 := by
    rw [Nat.mul_mod, hF]; simp
  generalize c0.toNat % 2 ^ 32 % 2 ^ 64 * (c.toNat % 2 ^ 32 % 2 ^ 64) = P at *
  omega

theorem col_al8 {c0 : BitVec 64} (h : c0.toNat % 8 = 0) (c : BitVec 64) (k : Nat)
    (hk : k % 8 = 0) : (addi (mul32 c0 c) k).toNat % 8 = 0 := by
  simp only [addi, mul32, r32, i32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add,
    BitVec.toNat_mul, BitVec.toNat_ofInt]
  have hF : c0.toNat % 2 ^ 32 % 2 ^ 64 % 8 = 0 := by omega
  have hP : c0.toNat % 2 ^ 32 % 2 ^ 64 * (c.toNat % 2 ^ 32 % 2 ^ 64) % 8 = 0 := by
    rw [Nat.mul_mod, hF]; simp
  generalize c0.toNat % 2 ^ 32 % 2 ^ 64 * (c.toNat % 2 ^ 32 % 2 ^ 64) = P at *
  omega


/-- The tile of the ring at a counter. -/
@[expose] def tileOf (L : Launch) (i : BitVec 64) :=
  add32 (r32 (BitVec.ofNat 64 L.sharedBase)) (mad32 (quotient i) (i32 (-98304)) (shl i 15))


/-- **A loader copy is not undefined behaviour**: its destination is the tile at offset `off` of
the slot of a counter below `2 ^ 31`, its column a multiple of 8. -/
theorem copy_ok_at (hp : Pre Q L m) (hg : g < L.threads) {i : Value}
    (small : (bits i).toNat < 2 ^ 31) {dr cr rr off : Nat} {D C R : BitVec 64}
    (hoff : off ≤ 122880 ∧ off % 128 = 0)
    (hD : D.toNat = L.sharedBase + 32768 * ((bits i).toNat % 3) + off)
    (hmap : t.regs 1949 = some (.ptr 64 true (.param (param "1")) 0))
    (hd : t.regs dr = some (.bits 32 D))
    (hc : t.regs cr = some (.bits 32 C)) (hCl : C.toNat < 2 ^ 32) (hC8 : C.toNat % 8 = 0)
    (hr : t.regs rr = some (.bits 32 R)) (hRl : R.toNat < 2 ^ 32)
    (hb : t.regs 580 = some (.bits 32 (readyWord L (bits i)))) (f : Fault) :
    eventTmpl Assumptions.all L g t (.cpTensor false false dr 0 (.reg 1949) [.reg cr, .reg rr] 580
      0 none .tile none) ≠ .ub f := by
  have hcta : g / L.block < L.grid := by
    rw [Launch.threads] at hg
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hg)
  have hsa := hp.sharedAlignment
  have hsr := hp.sharedRange
  have loc := ready_location (g := g) hp small hb
  have hbv (x : BitVec 64) : Value.bits 32 x = V5.Core.b32 x.toNat := by
    unfold V5.Core.b32
    congr 1
    simp
  rw [hbv] at hd hc hr
  exact Lib.cp_ok hp hcta hmap hd hc hr (by change L.sharedBase + 213340 ≤ 2 ^ 18 at hsr; omega)
    hCl hRl (by omega) hC8 (by rw [loc]; rfl) f

theorem addi_zero (v : BitVec 64) : addi (r32 v) ((0 : Nat) : Int) = r32 v := by
  have hz : i32 0 = 0 := rfl
  simp only [Nat.cast_zero, addi, hz, add_zero, r32,
    V5.Arith.truncBits_truncBits (show (32 : Nat) ≤ 32 by decide)]

/-! ### The native copy operands -/

private theorem tileW_eq5 (L : Launch) (x : BitVec 64) : Ref.Loader.tileW L x = tileOf L x := by
  rw [Ref.Loader.tileW, Ref.Loader.sh15W, shlW_eq _ (by decide), qW_eq]
  rfl

private theorem dstW_eq5 (L : Launch) (x : BitVec 64) (p : Fin 4) (s : Bool) :
    Ref.Loader.dstW L x p s = addi (tileOf L x) (Ref.Loader.boxOff p s : Int) := by
  unfold Ref.Loader.dstW
  rw [tileW_eq5]
  split
  · rename_i h0
    rw [h0]
    exact (addi_zero _).symm
  · simp only [Ref.Loader.addW, Ref.Loader.imm, V5.Core.truncBits_idem, addi]

private def dstReg5 (p : Fin 4) (s : Bool) : Nat :=
  (if s then [585, 589, 594, 596] else [582, 587, 592, 595])[p.val]!

private theorem dst_reg5 (p : Fin 4) (s : Bool) : Ref.Loader.rDst p s = dstReg5 p s := by
  fin_cases p <;> cases s <;> kernel_rfl

private theorem colK_al (hp : Pre Q L m) {k : Nat} (hk : k % 8 = 0) :
    (Ref.Loader.colK Q L g k).toNat % 8 = 0 ∧ (Ref.Loader.colK Q L g k).toNat < 2 ^ 32 := by
  have hH : (Ref.Loader.inW Q.headCols).toNat % 8 = 0 := by
    have := hp.headColsAlign
    simp only [Ref.Loader.inW, BitVec.toNat_ofNat]
    omega
  unfold Ref.Loader.colK
  split
  · exact ⟨col_al0 hH _, trunc_lt _⟩
  · have e : Ref.Loader.addW (Ref.Loader.colW Q L g) (Ref.Loader.imm k) =
        addi (Ref.Loader.colW Q L g) k := by
      simp only [Ref.Loader.addW, Ref.Loader.imm, V5.Core.truncBits_idem, addi]
    rw [e]
    exact ⟨col_al8 hH _ k hk, trunc_lt _⟩

private theorem boxOff_ok : ∀ p s, Ref.Loader.boxOff p s ≤ 122880 ∧
    Ref.Loader.boxOff p s % 128 = 0 := by
  decide

/-- A loader copy from the native operand registers. -/
private theorem copy_ok5 (hp : Pre Q L m) (hg : g < L.threads) {i : Value}
    (small : (bits i).toNat < 2 ^ 31) {p : Fin 4} {s : Bool} {dr cr rr k : Nat} {P : BitVec 64}
    (hk : k % 8 = 0) (hmap : t.regs 1949 = some (.ptr 64 true (.param (param "1")) 0))
    (hd : t.regs dr = some (.bits 32 (Ref.Loader.dstW L (bits i) p s)))
    (hc : t.regs cr = some (.bits 32 (Ref.Loader.colK Q L g k)))
    (hr : t.regs rr = some (.bits 32 (Ref.Loader.pageRowW Q L g P)))
    (hb : t.regs 580 = some (.bits 32 (readyWord L (bits i)))) (f : Fault) :
    eventTmpl Assumptions.all L g t (.cpTensor false false dr 0 (.reg 1949) [.reg cr, .reg rr] 580
      0 none .tile none) ≠ .ub f := by
  have ho := boxOff_ok p s
  obtain ⟨c8, cl⟩ := colK_al hp hk
  rw [dstW_eq5] at hd
  have h : (addi (tileOf L (bits i)) (Ref.Loader.boxOff p s)).toNat =
      L.sharedBase + 32768 * ((bits i).toNat % 3) + Ref.Loader.boxOff p s :=
    tile_slot L (bits i) _ ho.1 hp.sharedRange small
  exact copy_ok_at hp hg small ho h hmap hd hc cl c8 hr (trunc_lt _) hb f

/-- The eight copies of a loader packet, at the native loader state. -/
private theorem copy_safe5 {R0 : Nat → Option Value} (hp : Pre Q L m) (hg : g < L.threads)
    (hR : Ref.Loader.Entry Q L g R0) {p : Fin 4} {half : Bool} {i n a b : Value}
    (small : (bits i).toNat < 2 ^ 31) (hbits : Ref.Loader.bits i = bits i)
    (hat : Ref.Loader.AtD Q L g R0 ⟨.copy p half, i, n, a, b⟩ t) {ins : Instr}
    (hc : kernel.code[(Site.copy p half).pc]? = some ins) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  obtain ⟨-, -, -, -, hF, hl, hpair, -, hd⟩ := hat
  have hmap : t.regs 1949 = some (.ptr 64 true (.param (param "1")) 0) := by
    rw [hF 1949 (by decide +kernel)]
    have h := hR.map
    rwa [show Ref.Loader.rMap = 1949 by kernel_rfl] at h
  have hb := full_reg5 (pair_full hpair)
  change t.regs 580 = some (.bits 32 (readyWord L (Ref.Loader.bits i))) at hb
  rw [hbits] at hb
  change t.regs _ = some (.bits 32 (Ref.Loader.dstW L (Ref.Loader.bits i) p half)) at hd
  rw [hbits, dst_reg5] at hd
  obtain ⟨-, -, -, -, -, -, -, -, -, -, c0, c64, c128, c192⟩ := hl
  rw [show Ref.Loader.rCol = 583 by kernel_rfl] at c0
  rw [show Ref.Loader.rCol64 = 586 by kernel_rfl] at c64
  rw [show Ref.Loader.rCol128 = 588 by kernel_rfl] at c128
  rw [show Ref.Loader.rCol192 = 590 by kernel_rfl] at c192
  have row0 : p.val < 2 → ∃ P, t.regs 584 = some (.bits 32 (Ref.Loader.pageRowW Q L g P)) := by
    intro h
    unfold Ref.Loader.PairRegs at hpair
    rw [ite_eq_left_of_eq_true _ _ (eq_true h)] at hpair
    have r := hpair.2.2.1
    rw [show Ref.Loader.rRow0 = 584 by kernel_rfl] at r
    exact ⟨_, r⟩
  have row1 : ¬ p.val < 2 → ∃ P, t.regs 593 = some (.bits 32 (Ref.Loader.pageRowW Q L g P)) := by
    intro h
    unfold Ref.Loader.PairRegs at hpair
    rw [ite_eq_right_of_eq_false _ _ (eq_false h)] at hpair
    have r := hpair.2.1
    rw [show Ref.Loader.rRow1 = 593 by kernel_rfl] at r
    exact ⟨_, r⟩
  fin_cases p <;> cases half
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_bulkCopy_12)
    obtain ⟨_, r⟩ := row0 (by decide)
    exact copy_ok5 hp hg small (by decide) hmap hd c0 r hb f
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_bulkCopy_13)
    obtain ⟨_, r⟩ := row0 (by decide)
    exact copy_ok5 hp hg small (by decide) hmap hd c64 r hb f
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_bulkCopy_14)
    obtain ⟨_, r⟩ := row0 (by decide)
    exact copy_ok5 hp hg small (by decide) hmap hd c128 r hb f
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_bulkCopy_15)
    obtain ⟨_, r⟩ := row0 (by decide)
    exact copy_ok5 hp hg small (by decide) hmap hd c192 r hb f
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_bulkCopy_16)
    obtain ⟨_, r⟩ := row1 (by decide)
    exact copy_ok5 hp hg small (by decide) hmap hd c0 r hb f
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_bulkCopy_17)
    obtain ⟨_, r⟩ := row1 (by decide)
    exact copy_ok5 hp hg small (by decide) hmap hd c64 r hb f
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_bulkCopy_18)
    obtain ⟨_, r⟩ := row1 (by decide)
    exact copy_ok5 hp hg small (by decide) hmap hd c128 r hb f
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_bulkCopy_19)
    obtain ⟨_, r⟩ := row1 (by decide)
    exact copy_ok5 hp hg small (by decide) hmap hd c192 r hb f

/-! ### The native block-table loads -/

private theorem addr0_wide5 (Q : Params) (L : Launch) (g : Nat) (i : BitVec 64) :
    Ref.Loader.addr0W Q L g i =
      wide (shrs (shl (mad32 (bits (V5.Core.b32 (Q.splits % 2 ^ 32))) i
        (r32 (BitVec.ofNat 64 ((L.ctaidOf (g / L.block)).get .x)))) 7) 6)
      (wide (mul32 (bits (V5.Core.b32 (Q.strideBt % 2 ^ 32)))
        (r32 (BitVec.ofNat 64 ((L.ctaidOf (g / L.block)).get .z))))
        (BitVec.ofNat 64 Q.btBase)) := by
  rw [bits_b32 (Nat.mod_lt _ (by decide)), bits_b32 (Nat.mod_lt _ (by decide))]
  have h7 : (i32 (7 : Int)).toNat = 7 := by decide
  have h6 : (i32 (6 : Int)).toNat = 6 := by decide
  have h4 : intOf .s 32 (truncBits 32 (Ref.Loader.imm 4)) = 4 := by decide
  simp only [Ref.Loader.addr0W, Ref.Loader.madWideW, Ref.Loader.shrSW, Ref.Loader.slabW,
    Ref.Loader.shlW, Ref.Loader.madW, Ref.Loader.btReqW, Ref.Loader.mulW, Ref.Loader.inW,
    Ref.Loader.ctaW, wide, shrs, shl, h7, h6, h4]
  simp

/-- The native block-table load's address register holds a 4-aligned address. -/
private theorem page_pre5 {R0 : Nat → Option Value} {lo hi : Nat} {u : Bool} {i n a b : Value}
    (hp : Pre Q L m) (hg : g < L.threads)
    (hat : Ref.Loader.AtD Q L g R0 ⟨.page u, i, n, a, b⟩ t)
    (hh : hi = Lib.blocksOf Q L (g / L.block)) (hr : Ref lo hi ⟨.page u, i, n, a, b⟩) :
    t.sub = 0 ∧ ∃ r x, ((u = false ∧ r = 2053) ∨ (u = true ∧ r = 2054)) ∧
      t.regs r = some (.bits 64 x) ∧ x.toNat % 4 = 0 := by
  obtain ⟨j, -, hjl, hcnt, -⟩ := ref_loop hr (by cases u <;> rfl)
  change i = V5.Core.b32 j at hcnt
  subst hcnt
  obtain ⟨A, hA, hAe, -, hok⟩ := page_value (j := j) hp hg (hh ▸ hjl)
  have word : Ref.Loader.addr0W Q L g (Ref.Loader.bits (V5.Core.b32 j)) = BitVec.ofNat 64 A := by
    rw [show Ref.Loader.bits (V5.Core.b32 j) = bits (V5.Core.b32 j) from rfl, addr0_wide5, ← hA]
  have := hp.btAlign
  have last := (hok 1 (by decide) 3 (by decide)).2
  have hAl : A % 4 = 0 := by omega
  obtain ⟨-, sub, -, -, -, regs⟩ := hat
  cases u
  · refine ⟨sub, 2053, BitVec.ofNat 64 A, .inl ⟨rfl, rfl⟩, ?_, ?_⟩
    · rw [show 2053 = Ref.Loader.rAddr0 by decide +kernel, ← word]
      exact regs.2.2.2
    · simp only [BitVec.toNat_ofNat]
      omega
  · refine ⟨sub, 2054, Ref.Loader.add64W (BitVec.ofNat 64 A) (BitVec.ofInt 64 4),
      .inr ⟨rfl, rfl⟩, ?_, ?_⟩
    · rw [show 2054 = Ref.Loader.rAddr1 by decide +kernel, ← word]
      exact regs.2.2.1
    · simp only [Ref.Loader.add64W, truncBits, BitVec.toNat_add, BitVec.toNat_ofNat]
      have h44 : BitVec.toNat (BitVec.ofInt 64 4) = 4 := rfl
      omega

/-- A native block-table load of the loader is not undefined behaviour. -/
private theorem page_safe5 {R0 : Nat → Option Value} {lo hi : Nat} {u : Bool} {i n a b : Value}
    {ins : Instr} (hp : Pre Q L m) (hg : g < L.threads)
    (hat : Ref.Loader.AtD Q L g R0 ⟨.page u, i, n, a, b⟩ t)
    (hc : kernel.code[(Site.page u).pc]? = some ins)
    (hh : hi = Lib.blocksOf Q L (g / L.block)) (hr : Ref lo hi ⟨.page u, i, n, a, b⟩)
    (f : Fault) : eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  obtain ⟨hsub, r, x, hs, reg, hal⟩ := page_pre5 hp hg hat hh hr
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_load_205)
    refine V5.Core.not_ub_of_fires (pc := 2382) (fun f' hf => ?_) f
    have := Lib.fires_global_word_load_al hsub reg hf rfl
    simp only [truncBits, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt,
      Int.zero_emod, Int.toNat_zero] at this
    omega
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_load_206)
    refine V5.Core.not_ub_of_fires (pc := 2399) (fun f' hf => ?_) f
    have := Lib.fires_global_word_load_al hsub reg hf rfl
    simp only [truncBits, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt,
      Int.zero_emod, Int.toNat_zero] at this
    omega

/-- A non-undefined-behaviour event of a native block-table load is a read. -/
private theorem page_rd5 {R0 : Nat → Option Value} {lo hi : Nat} {u : Bool} {i n a b : Value}
    {ins : Instr} {o : Option TState} {v : Event} (hp : Pre Q L m) (hg : g < L.threads)
    (hat : Ref.Loader.AtD Q L g R0 ⟨.page u, i, n, a, b⟩ t)
    (hc : kernel.code[(Site.page u).pc]? = some ins)
    (hh : hi = Lib.blocksOf Q L (g / L.block)) (hr : Ref lo hi ⟨.page u, i, n, a, b⟩)
    (hf : Fires (Site.page u).pc (eventTmpl Assumptions.all L g t ins.op) v o)
    (hu : ∀ f, v.kind ≠ .ub f) : ∃ ac bs, v.kind = .rd ac bs := by
  obtain ⟨hsub, r, x, hs, reg, -⟩ := page_pre5 hp hg hat hh hr
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_load_205)
    rcases Lib.fires_global_word_load hsub reg hf with ⟨bs, h⟩ | ⟨f, h⟩
    · exact ⟨_, _, h⟩
    · exact absurd h (hu f)
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_load_206)
    rcases Lib.fires_global_word_load hsub reg hf with ⟨bs, h⟩ | ⟨f, h⟩
    · exact ⟨_, _, h⟩
    · exact absurd h (hu f)

/-- The native counter word of a loop site is below `2 ^ 31`. -/
private theorem small5 {lo hi : Nat} {d : D} (hr : Ref lo hi d) (hhi : hi < 2 ^ 31)
    (hl : d.site.inLoop) : (Ref.Loader.bits d.counter).toNat < 2 ^ 31 := by
  rw [bits_counter5 hr hl]
  exact ref_counter_lt hr hl hhi

/-- **The template of a site of the loader is not undefined behaviour**, at a state that holds
its facts and whose counter and limit follow the reference. -/
theorem safe_site {R0 : Nat → Option Value} (hp : Pre Q L m) (hg : g < L.threads)
    (hR : Ref.Loader.Entry Q L g R0) {lo hi : Nat}
    (hh : hi = Lib.blocksOf Q L (g / L.block)) (hhi : hi < 2 ^ 31) {d : D} {ins : Instr}
    (hr : Ref lo hi d) (hat : Ref.Loader.AtD Q L g R0 d t)
    (hc : kernel.code[d.site.pc]? = some ins) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  have hb : L.block % 32 = 0 := by rw [hp.block]
  obtain ⟨s, i, n, a, b⟩ := d
  cases s
  case dec =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_setMaxReg_5)
    exact V5.Core.plainOk_tmpl hb (by decide) f
  case first | second =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_load_204)
    have := hp.sharedAlignment
    have := hp.sharedRange
    refine NoUb5.ldSharedSym_ok (o := 0) rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_ f
    simp only [wrapAddr, truncBits, DType.width]
    simp
    omega
  case beginBar =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_bar_28)
    exact NoUb5.barSync_imm_ok (by decide) f
  case poll =>
    have hc' : kernel.code[2374]? = some ins := hc
    have small := small5 hr hhi rfl
    refine V5.Core.not_ub_of_fires (pc := 2374) (fun f' hf => ?_) f
    obtain ⟨_, h⟩ := poll_slot5 (e := ⟨2374, .ub f'⟩) hp small hat hc' hf
    cases h
  case readyBar =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_bar_29)
    exact NoUb5.warpBar_ok f
  case arrive =>
    have hc' : kernel.code[2378]? = some ins := hc
    have small := small5 hr hhi rfl
    refine V5.Core.not_ub_of_fires (pc := 2378) (fun f' hf => ?_) f
    have := arrive_slot5 (e := ⟨2378, .ub f'⟩) hp small hat hc' hf
    cases this
  case page u =>
    exact page_safe5 hp hg hat hc hh hr f
  case warpBar p =>
    fin_cases p
    · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_bar_30)
      exact NoUb5.warpBar_ok f
    · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_bar_31)
      exact NoUb5.warpBar_ok f
    · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_bar_32)
      exact NoUb5.warpBar_ok f
    · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_bar_33)
      exact NoUb5.warpBar_ok f
  case elect p =>
    fin_cases p
    · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_elect_24)
      exact NoUb5.elect_imm_ok f
    · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_elect_25)
      exact NoUb5.elect_imm_ok f
    · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_elect_26)
      exact NoUb5.elect_imm_ok f
    · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_elect_27)
      exact NoUb5.elect_imm_ok f
  case copy p u =>
    exact copy_safe5 hp hg hR (ref_counter_lt hr rfl hhi) (bits_counter5 hr rfl) hat hc f
  case endBar =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_bar_34)
    exact NoUb5.barSync_imm_ok (by decide) f
  case inc =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_setMaxReg_6)
    exact V5.Core.plainOk_tmpl hb (by decide) f
  case dispatch =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_setMaxReg_4)
    exact V5.Core.plainOk_tmpl hb (by decide) f


/-- **The loader dies only on the exit**: at a state of the reference, an event that is not
undefined behaviour has a successor (the words read are those of a 32-bit word, the poll waits,
the election elects). -/
theorem live_site {R0 : Nat → Option Value} (hp : Pre Q L m) (hg : g < L.threads) {lo hi : Nat}
    (hh : hi = Lib.blocksOf Q L (g / L.block)) (hhi : hi < 2 ^ 31) {d : D} {ins : Instr}
    {o : Option TState} {v : Event} (hr : Ref lo hi d)
    (hat : Ref.Loader.AtD Q L g R0 d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) v o)
    (hu : ∀ f, v.kind ≠ .ub f)
    (rebuilds : (d.site = .first ∨ d.site = .second ∨ ∃ u, d.site = .page u) →
      ∀ ac bs, v.kind = .rd ac bs → ∃ x, rebuild 3 bs = .ok x) :
    next L g d v ≠ none := by
  obtain ⟨s, i, n, a, b⟩ := d
  have rd (hq : ∃ ac bs, v.kind = .rd ac bs ∧ (rebuild 3 bs).toOption.isSome = true)
      (f : Value → D) : readResult v f ≠ none := by
    obtain ⟨ac, bs, hk, hs⟩ := hq
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs
    simp [readResult, hk, hx]
  cases s
  case first =>
    have hop := congrArg Instr.op (Option.some.inj (hc.symm.trans Cert.Shard4.code_load_204))
    exact rd (NoUb5.read_live hop rfl rfl rfl hf hu (rebuilds (.inl rfl))) _
  case second =>
    have hop := congrArg Instr.op (Option.some.inj (hc.symm.trans Cert.Shard4.code_load_204))
    exact rd (NoUb5.read_live hop rfl rfl rfl hf hu (rebuilds (.inr (.inl rfl)))) _
  case page u =>
    obtain ⟨ac, bs, hk⟩ := page_rd5 hp hg hat hc hh hr hf hu
    obtain ⟨x, hx⟩ := rebuilds (.inr (.inr ⟨u, rfl⟩)) ac bs hk
    cases u <;> exact rd ⟨ac, bs, hk, by rw [hx]; rfl⟩ _
  case poll =>
    have hc' : kernel.code[2374]? = some ins := hc
    obtain ⟨ok, h⟩ := poll_slot5 hp (small5 hr hhi rfl) hat hc' hf
    simp [next, h]
  case elect p =>
    have key (pc : Nat) (op : Op)
        (hel : ∀ {u}, Fires pc (eventTmpl Assumptions.all L g t op) v (some u) →
        ∃ mk inst ld, v.kind = .elect mk inst ld) (hop : op ≠ .ret ∧ op ≠ .exit)
        (hf' : Fires pc (eventTmpl Assumptions.all L g t op) v o) :
        ∃ mk inst ld, v.kind = .elect mk inst ld :=
      NoUb5.shape_cont (P := fun e => (∀ f, e.kind ≠ .ub f) →
        ∃ mk inst ld, e.kind = .elect mk inst ld) hf' hop (fun _ hf _ => hel hf)
        (fun f hu' => absurd rfl (hu' f)) hu
    have hel : ∀ {pc op},
        (∃ dst p ty mask, op = Op.warp ⟨.elect, ty, [dst, some p], [], some mask⟩) →
        ∀ {u}, Fires pc (eventTmpl Assumptions.all L g t op) v (some u) →
          ∃ mk inst ld, v.kind = .elect mk inst ld := by
      intro pc op hex u hf
      obtain ⟨dst, p, ty, mask, rfl⟩ := hex
      obtain ⟨mk, inst, ld, rfl, -⟩ := NoUb5.fires_elect hf
      exact ⟨mk, inst, ld, rfl⟩
    have shape : ∃ dst p ty mask, ins.op = Op.warp ⟨.elect, ty, [dst, some p], [], some mask⟩ := by
      fin_cases p
      · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_elect_24)
        exact ⟨_, _, _, _, rfl⟩
      · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_elect_25)
        exact ⟨_, _, _, _, rfl⟩
      · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_elect_26)
        exact ⟨_, _, _, _, rfl⟩
      · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_elect_27)
        exact ⟨_, _, _, _, rfl⟩
    obtain ⟨dst, q, ty, mask, hop⟩ := shape
    obtain ⟨mk, inst, ld, hk⟩ := key _ ins.op (hel ⟨dst, q, ty, mask, hop⟩)
      (by rw [hop]; exact ⟨nofun, nofun⟩) hf
    simp only [next, hk]
    split <;> simp [finishPair]
  case copy p u => cases u <;> simp [next]
  all_goals simp [next]

end
end PTX.Kernels.InklingRelDecode.Proof.Loader

end
end
