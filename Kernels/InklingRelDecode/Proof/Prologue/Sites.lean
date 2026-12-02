-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Contracts
public import Kernels.InklingRelDecode.Proof.Ref.Softmax
public import Kernels.InklingRelDecode.Spec
public import Lemmas.V5.Core.Exec
public import Kernels.InklingRelDecode.Proof.Lib.Word32
import Mathlib.Tactic.FinCases
public import Kernels.InklingRelDecode.Proof.Lib.Strict5
public import Kernels.InklingRelDecode.Proof.Iface.Objects
public import Kernels.InklingRelDecode.Proof.Lib.RescaleSkip
import Kernels.InklingRelDecode.Proof.Ref.PrologueKit
import Lemmas.V5.Core.Tmpl
import Kernels.InklingRelDecode.Proof.Common.Export.V5Ops
import Kernels.InklingRelDecode.Proof.Cert.Shard0
import Lemmas.V5.Cert.ShardLookup
import Mathlib.Tactic.IntervalCases
public import Kernels.InklingRelDecode.Proof.Lib.WarpVisits
public import Kernels.InklingRelDecode.Proof.Lib.Frame5
import Lemmas.Tensor.TensorMulticast
import Lemmas.V5.Core.Values
public import Lemmas.V5.Domain.Trace
public import Lemmas.V5.Machine

/-! ## Prologue.Sites -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Prologue
open PTX
/-- Each event in instruction order. A vector store has one site per element. -/
@[expose] def allSites : List Site :=
  [.sMax] ++ (List.finRange 3).map Site.ld ++
  (List.finRange 12).flatMap (fun i => [.el i,.init i]) ++ [.fnc0,.bar2] ++
  (List.finRange 3).flatMap (fun b =>
    [.pb b 0,.arr b,.lb b 0,.pb b 1,.psh b,.pel b 0,.ptc b 0,.pb b 2,.pel b 1,
     .ptc b 1,.lb b 1,.pb b 3,.pel b 2,.ptc b 2,.pb b 4,.pel b 3,.ptc b 3]) ++
  (List.finRange 64).map Site.ldq ++
  (List.finRange 8).flatMap (fun i => (List.finRange 4).map (Site.stq i)) ++
  [.fnc1,.st8,.st9 0,.st9 1,.bar18,.exit]

theorem sites_nodup : (allSites.map (fun s => (s.pc,s.sub))).Nodup := by decide +kernel

theorem Site.pc_range (s : Site) : 27 ≤ s.pc ∧ s.pc ≤ 574 := by
  cases s <;> repeat' first | apply And.intro <;> decide | (rename_i j; revert j)
  all_goals decide +kernel

end PTX.Kernels.InklingRelDecode.Proof.Prologue

end
end

/-! ## Prologue.Cnt -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Prologue

/-- Per-PC visit counts across initialization and the three preload blocks. -/
abbrev Cnt := Nat → Nat

@[expose] def bump (c : Cnt) (e : Event) (pc : Nat) := c pc + (e.pc == pc).toNat

end PTX.Kernels.InklingRelDecode.Proof.Prologue

end
end

/-! ## Prologue.Control.Route -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Prologue.Control
open PTX.V5.Core (b32)
open PTX PTX.Proof Loader.Word32

noncomputable section

/-- The tag on the left operand of sub.s32 survives a successful pointer subtraction. -/
@[expose] def subValue (a b : Value) : Value :=
  match a with
  | .ptr _ gen sp off =>
    .ptr 32 gen sp (BitVec.ofInt 64 ((off.toNat : Int)-toSigned 32 (Lib.word b)))
  | _ => .bits 32 (sub32 (Lib.word a) (Lib.word b))

@[expose] def qlen (d : D) := Lib.word (subValue d.last d.first)
@[expose] def past (d : D) := Lib.word (subValue d.seq (subValue d.last d.first))

/-- Signed division by 128 rounds toward zero. The instruction sequence biases a
negative numerator before the arithmetic shift. -/
@[expose] def div128 (x : BitVec 64) := shrs (add32 x (shru (shrs x 31) 25)) 7

@[expose] def iters (splits split : Nat) (blocks : BitVec 64) :=
  let denom := BitVec.ofNat 64 splits
  let num := add32 (add32 denom (not32 (BitVec.ofNat 64 split))) blocks
  intBits 32 ((intOf .s 32 (r32 num)).tdiv (intOf .s 32 (r32 denom)))

@[expose] def positive (x : BitVec 64) := if scmpi .gt .s x 0 then r32 x else 0

@[expose] def preload (splits split : Nat) (d : D) :=
  let all := positive (iters splits split (div128 (addi (Lib.word d.seq) 127)))
  let old := positive (iters splits split (div128 (past d)))
  (min32 old all).toNat

/-- Each 16-load group serves one of four rows separated by 16. -/
@[expose] def queryOn (tid group : Nat) (d : D) : Bool :=
  let row := tid/8%16 + 16*group
  decide (row < 60) && scmp .gt .s (qlen d) (BitVec.ofNat 64 (row*10923/65536))

@[expose] def querySite (tid : Nat) (d : D) (group : Nat) : Site :=
  if group ≤ 0 && queryOn tid 0 d then .ldq 0
  else if group ≤ 1 && queryOn tid 1 d then .ldq 16
  else if group ≤ 2 && queryOn tid 2 d then .ldq 32
  else if group ≤ 3 && queryOn tid 3 d then .ldq 48
  else .stq 0 0

@[expose] def afterInit (i : Fin 12) : Site := if h : i.val+1 < 12 then .el ⟨_,h⟩ else .fnc0

@[expose] def afterCopy (d : D) (tid n : Nat) (b : Fin 3) : Fin 4 → Site
  | 0 => .pb b 2
  | 1 => .lb b 1
  | 2 => .pb b 4
  | 3 => if h : b.val+1 < 3 then
      if (if b.val=0 then n≠1 else ¬n<3) then .pb ⟨_,h⟩ 0 else querySite tid d 0
    else querySite tid d 0

@[expose] def afterQuery (d : D) (tid : Nat) (j : Fin 64) : Site :=
  if h : j.val+1 < 64 then
    if (j.val+1)%16=0 then querySite tid d ((j.val+1)/16) else .ldq ⟨_,h⟩
  else .stq 0 0

@[expose] def afterStore (i : Fin 8) (j : Fin 4) : Site :=
  if h : j.val+1 < 4 then .stq i ⟨_,h⟩
  else if h : i.val+1 < 8 then .stq ⟨_,h⟩ 0 else .fnc1

/-- The control successor retains a rebuilt request value with its original tag.
An invalid byte list makes the concrete load continuation fault. -/
@[expose] def next (Q : Params) (L : Launch) (g : Nat) (d : D) (ev : Event) : Option (Option D) :=
  let tid := g % L.block
  let n := preload Q.splits ((L.ctaidOf (g/L.block)).get .x) d
  let go := fun s => some (some {d with site := s})
  let elect := fun (choose : Bool → Site) => match ev.kind with
    | .elect _ _ leader =>
      let won := laneOf L g == leader
      some (some {d with site := choose won, elected := won})
    | _ => none
  match d.site with
  | .sMax => go (.ld 0)
  | .ld i => match ev.kind with
    | .rd _ bs =>
      let v := (rebuild 3 bs).toOption.getD (b32 0)
      match i with
      | 0 => some (some {d with first := v, site := .ld 1})
      | 1 => some (some {d with last := v, site := .ld 2})
      | 2 => some (some {d with seq := v, site := .el 0})
    | _ => none
  | .el i => elect fun won => if tid < 32 && won then .init i else afterInit i
  | .init i => go (afterInit i)
  | .fnc0 => go .bar2
  | .bar2 => go (if n = 0 then querySite tid d 0 else .pb 0 0)
  | .pb b 0 => go (if tid%128=0 then .arr b else .lb b 0)
  | .pb b 1 => go (.psh b)
  | .pb b 2 => go (.pel b 1)
  | .pb b 3 => go (.pel b 2)
  | .pb b 4 => go (.pel b 3)
  | .arr b => go (.lb b 0)
  | .lb b 0 => go (.pb b 1)
  | .lb b 1 => go (.pb b 3)
  | .psh b =>
    let payload := match ev.kind with | .shfl _ _ _ _ recv _ => recv | _ => d.broadcast
    some (some {d with site := .pel b 0, broadcast := payload})
  | .pel b j => elect fun won => if tid%128 < 64 && won then .ptc b j else afterCopy d tid n b j
  | .ptc b j => go (afterCopy d tid n b j)
  | .ldq j => go (afterQuery d tid j)
  | .stq i j => go (afterStore i j)
  | .fnc1 => go .st8
  | .st8 => go (.st9 0)
  | .st9 0 => go (.st9 1)
  | .st9 1 => go .bar18
  | .bar18 => go .exit
  | .exit => some none

end
end PTX.Kernels.InklingRelDecode.Proof.Prologue.Control

end
end

/-! ## Prologue.CopyAddress -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Prologue.Control
open PTX PTX.Proof Loader.Word32

noncomputable section

@[expose] def copyBase (L : Launch) (v : Value) :=
  add32 (BitVec.ofNat 64 (L.sharedBase%2^32)) (shl (andi (Lib.word v) 1) 14)

@[expose] def copyOffset (b : Fin 3) (j : Fin 4) := 32768*b.val+98304*(j.val%2)+8192*(j.val/2)

theorem offset_bound (b : Fin 3) (j : Fin 4) : copyOffset b j≤172032 := by
  revert b j; decide +kernel

/-- The low bit of an arbitrary broadcast selects one of the two half tiles. -/
theorem copy_base_value {L : Launch} (v : Value) (room : L.sharedBase+213340≤2^18) :
    copyBase L v=BitVec.ofNat 64 (L.sharedBase+16384*((Lib.word v).toNat%2)) := by
  unfold copyBase
  generalize Lib.word v=z
  rw [show z=BitVec.ofNat 64 z.toNat by simp]
  word_simp [add32,r32,shl,andi,i32,Nat.and_one_is_mod]
  omega

theorem copy_interval {L : Launch} (v : Value) (b : Fin 3) (j : Fin 4)
    (room : L.sharedBase+213340≤2^18) :
    let dst := (addi (copyBase L v) (copyOffset b j : Int)).toNat
    L.sharedBase≤dst ∧ dst+8192≤L.sharedBase+196608 := by
  dsimp only
  rw [copy_base_value v room]
  have maxOff := offset_bound b j
  generalize copyOffset b j=off at maxOff ⊢
  word_simp [addi,add32,r32,i32]
  rw [Int.emod_eq_of_lt (by omega : 0≤(off : Int)) (by omega : (off : Int)<18446744073709551616)]
  simp only [Int.toNat_natCast]
  omega

/-- A preload box starts at the half tile of the broadcast's low bit plus the site's offset. -/
theorem copy_dest_value {L : Launch} (v : Value) (b : Fin 3) (j : Fin 4)
    (room : L.sharedBase+213340≤2^18) :
    (addi (copyBase L v) (copyOffset b j : Int)).toNat =
      L.sharedBase+16384*((Lib.word v).toNat%2)+copyOffset b j := by
  rw [copy_base_value v room]
  have maxOff := offset_bound b j
  generalize copyOffset b j=o at maxOff ⊢
  word_simp [addi,add32,r32,i32]
  rw [Int.emod_eq_of_lt (by omega : 0≤(o : Int)) (by omega : (o : Int)<18446744073709551616)]
  simp only [Int.toNat_natCast]
  have hw : (Lib.word v).toNat%2<2 := Nat.mod_lt _ (by omega)
  generalize (Lib.word v).toNat%2=w at hw ⊢
  rw [Nat.mod_eq_of_lt (by omega : L.sharedBase+16384*w<4294967296),
    Nat.mod_eq_of_lt (by omega : o<4294967296),
    Nat.mod_eq_of_lt (by omega : L.sharedBase+16384*w+o<4294967296)]

/-- A preload box lies in the K tile or the V tile of its slot. -/
theorem copy_slot_interval {L : Launch} (v : Value) (b : Fin 3) (j : Fin 4)
    (room : L.sharedBase+213340≤2^18) :
    let dst := (addi (copyBase L v) (copyOffset b j : Int)).toNat
    (L.sharedBase+32768*b.val≤dst ∧ dst+8192≤L.sharedBase+32768*(b.val+1)) ∨
      (L.sharedBase+98304+32768*b.val≤dst ∧
        dst+8192≤L.sharedBase+98304+32768*(b.val+1)) := by
  dsimp only
  rw [copy_base_value v room]
  have maxOff := offset_bound b j
  have jb := j.isLt
  have bb := b.isLt
  have off : copyOffset b j=32768*b.val+98304*(j.val%2)+8192*(j.val/2) := rfl
  generalize copyOffset b j=o at maxOff off ⊢
  word_simp [addi,add32,r32,i32]
  rw [Int.emod_eq_of_lt (by omega : 0≤(o : Int)) (by omega : (o : Int)<18446744073709551616)]
  simp only [Int.toNat_natCast]
  have hw : (Lib.word v).toNat%2<2 := Nat.mod_lt _ (by omega)
  generalize (Lib.word v).toNat%2=w at hw ⊢
  rw [Nat.mod_eq_of_lt (by omega : L.sharedBase+16384*w<4294967296),
    Nat.mod_eq_of_lt (by omega : o<4294967296),
    Nat.mod_eq_of_lt (by omega : L.sharedBase+16384*w+o<4294967296)]
  have hj : j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 := by omega
  have hb : b.val=0 ∨ b.val=1 ∨ b.val=2 := by omega
  rcases hj with h|h|h|h <;> rcases hb with h'|h'|h' <;> simp only [h,h'] at off ⊢ <;> omega

end
end PTX.Kernels.InklingRelDecode.Proof.Prologue.Control

end
end

/-! ## Prologue.Ev -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Prologue
open _root_.PTX.Kernels.InklingRelDecode.Proof.Prologue.Control

/-- A guarded initialization or tensor issue uses the election immediately preceding it. -/
@[expose] def Site.votePc : Site → Option Nat
  | .init i => some (elPc i)
  | .ptc b j => some (pelPc b j)
  | _ => none

private theorem query_vote (t d k) : (querySite t d k).votePc = none := by
  unfold querySite; split_ifs <;> rfl

private theorem after_vote (d t n b j) : (afterCopy d t n b j).votePc = none := by
  fin_cases j <;> simp only [afterCopy] <;> repeat' split
  all_goals first | rfl | exact query_vote ..

private theorem query_step_vote (d t j) : (afterQuery d t j).votePc = none := by
  unfold afterQuery; split_ifs <;> first | rfl | exact query_vote ..

private theorem init_step_vote (i) : (afterInit i).votePc = none := by
  revert i; decide +kernel

private theorem store_step_vote (i j) : (Control.afterStore i j).votePc = none := by
  revert i j; decide +kernel

theorem elect_before {Q L g d e dn pc} (hn : Control.next Q L g d e = some (some dn))
    (whereAt : e.pc=d.site.pc) (use : dn.site.votePc = some pc) :
    e.pc=pc ∧ ∃ mask inst, e.kind = .elect mask inst (laneOf L g) := by
  cases hs : d.site <;> simp only [Control.next,hs] at hn
  all_goals repeat' split at hn
  all_goals try contradiction
  all_goals cases hn
  all_goals dsimp only at use
  all_goals try contradiction
  all_goals try (rw [query_vote] at use; contradiction)
  all_goals try (rw [init_step_vote] at use; contradiction)
  all_goals try (rw [after_vote] at use; contradiction)
  all_goals try (rw [query_step_vote] at use; contradiction)
  all_goals try (rw [store_step_vote] at use; contradiction)
  all_goals
    obtain rfl := Option.some.inj use
    rw [hs] at whereAt
    rename_i mask inst ld fired won
    refine ⟨whereAt,mask,inst,?_⟩
    have leader := (Bool.and_eq_true_iff.mp won).2
    rw [beq_iff_eq] at leader
    rw [leader]
    assumption

end PTX.Kernels.InklingRelDecode.Proof.Prologue

end
end

/-! ## Prologue.InitCrossing -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Prologue
open PTX Control

private def initHead : Site → Bool
  | .sMax | .ld _ | .el _ | .init _ => true
  | _ => false

private theorem before (s : Site) : s.pc≤178 → initHead s := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

/-- Crossing an initializer PC in the winning lane must execute that initializer.
This holds for each of the twelve independently of the election result payload in other lanes. -/
theorem crosses_init {Q L g d e dn} (step : Control.next Q L g d e=some (some dn))
    (winner : ∀ mask inst l, e.kind=.elect mask inst l → l=laneOf L g)
    (warp : g%L.block<32) (j : Fin 12) (lo : d.site.pc ≤ initPc j) (hi : initPc j<dn.site.pc) :
    d.site=.init j := by
  obtain ⟨s,a,b,c,w,v⟩ := d
  change s.pc ≤ initPc j at lo
  have bound : initPc j≤178 := (by decide : ∀ j : Fin 12, initPc j≤178) j
  have head := before s (by omega)
  cases s <;> try contradiction
  case sMax =>
    cases step
    exact False.elim ((by decide : ∀ j : Fin 12, ¬initPc j<(Site.ld 0).pc) j hi)
  case ld i =>
    fin_cases i <;> simp only [Control.next] at step <;> split at step <;> try contradiction
    all_goals cases step
    all_goals first
      | exact False.elim ((by decide : ∀ j : Fin 12, ¬initPc j < (Site.ld 1).pc) j hi)
      | exact False.elim ((by decide : ∀ j : Fin 12, ¬initPc j < (Site.ld 2).pc) j hi)
      | exact False.elim ((by decide : ∀ j : Fin 12, ¬initPc j < (Site.el 0).pc) j hi)
  case el i =>
    simp only [Control.next] at step
    split at step <;> try contradiction
    rename_i mask inst l kd
    rw [winner _ _ _ kd] at step
    simp only [beq_self_eq_true,decide_eq_true warp,Bool.true_and,ite_true] at step
    cases step
    have no : ∀ i j : Fin 12, (Site.el i).pc ≤ initPc j → ¬initPc j < (Site.init i).pc := by decide
    exact False.elim (no i j lo hi)
  case init i =>
    cases step
    have eq : ∀ i j : Fin 12, initPc i ≤ initPc j → initPc j<(afterInit i).pc → i=j := by decide
    rw [eq i j lo hi]

end PTX.Kernels.InklingRelDecode.Proof.Prologue

end
end

/-! ## Prologue.Ledger -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Prologue
open _root_.PTX.Kernels.InklingRelDecode.Proof.Prologue.Control

/-- Lexicographic instruction order with a place for each substep of a vector store. -/
@[expose] def Site.rank (s : Site) := 4*s.pc+s.sub

private theorem query_lower (t : Nat) (d : D) (k : Nat) (hk : k≤3) :
    4*(388+32*k) ≤ (querySite t d k).rank := by
  unfold querySite
  split_ifs <;> simp_all [Site.rank,Site.pc,Site.sub] <;> omega

private theorem copy_forward (t n : Nat) (d : D) (b : Fin 3) (j : Fin 4) :
    (Site.ptc b j).rank < (afterCopy d t n b j).rank := by
  have h := query_lower t d 0 (by decide)
  fin_cases b <;> fin_cases j <;> simp +decide only [afterCopy, ↓reduceDIte, ↓reduceIte] <;>
    repeat' split
  all_goals first | decide +kernel | (apply Nat.lt_of_lt_of_le _ h; decide)

private theorem query_forward (t : Nat) (d : D) (j : Fin 64) :
    (Site.ldq j).rank < (afterQuery d t j).rank := by
  unfold afterQuery
  split <;> rename_i h
  · split <;> rename_i m
    · have := query_lower t d ((j.val+1)/16) (by omega)
      change 4*(388+2*j.val)+0 < _
      omega
    · change 4*(388+2*j.val)+0 < 4*(388+2*(j.val+1))+0
      omega
  · change 4*(388+2*j.val)+0 < 4*526+0
    omega

theorem rank_next {Q L g d e dn} (hn : Control.next Q L g d e = some (some dn)) :
    d.site.rank < dn.site.rank := by
  obtain ⟨s,a,b,c,w⟩ := d
  cases s with
  | ld i =>
    fin_cases i <;> simp only [Control.next] at hn <;> split at hn <;>
      cases hn <;> dsimp only <;> decide
  | el i =>
    simp only [Control.next] at hn
    split at hn <;> try contradiction
    cases hn
    split
    · revert i; (dsimp only; decide +kernel)
    · revert i; (dsimp only; decide +kernel)
  | init i =>
    cases hn
    revert i; (dsimp only; decide +kernel)
  | bar2 =>
    cases hn; split
    · exact Nat.lt_of_lt_of_le (by dsimp only; decide) (query_lower _ _ 0 (by decide))
    · dsimp only; decide
  | pb b j =>
    fin_cases j <;> cases hn <;> try split
    all_goals revert b; (dsimp only; decide +kernel)
  | arr b | psh b => cases hn; revert b; (dsimp only; decide +kernel)
  | lb b j => fin_cases j <;> cases hn <;> revert b <;> (dsimp only; decide +kernel)
  | pel b j =>
    simp only [Control.next] at hn
    split at hn <;> try contradiction
    cases hn; split
    · revert b j; (dsimp only; decide +kernel)
    · have h : (Site.pel b j).rank < (Site.ptc b j).rank := by revert b j; decide +kernel
      exact h.trans (copy_forward ..)
  | ptc b j => cases hn; exact copy_forward ..
  | ldq j => cases hn; exact query_forward ..
  | stq i j => cases hn; revert i j; (dsimp only; decide +kernel)
  | st9 j => fin_cases j <;> cases hn <;> dsimp only <;> decide
  | exit => cases hn
  | sMax | fnc0 | fnc1 | st8 | bar18 => cases hn; dsimp only; decide

end PTX.Kernels.InklingRelDecode.Proof.Prologue

end
end

/-! ## Prologue.Publication -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Prologue
open PTX Control

/-- Both words are stored at phase zero. Only the softmax handoff is at phase one. -/
@[expose] def publicationPhase (s : Site) : Nat := if s = .exit then 1 else 0

private theorem site_hit_Publication (s : Site) : s.pc ∈ Lib.barOneSites ↔ s = .bar18 := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem query_phase_Publication (t d n) : publicationPhase (querySite t d n) = 0 := by
  unfold querySite
  repeat' split
  all_goals rfl

private theorem copy_phase_Publication (d t n b j) : publicationPhase (afterCopy d t n b j) = 0
    := by
  fin_cases j <;> dsimp only [afterCopy]
  all_goals repeat' split
  all_goals first | rfl | exact query_phase_Publication ..

private theorem init_phase_Publication (i) : publicationPhase (afterInit i) = 0 := by
  unfold afterInit
  split <;> rfl

private theorem after_query_phase_Publication (d t j) : publicationPhase (afterQuery d t j) = 0
    := by
  unfold afterQuery
  repeat' split
  all_goals first | rfl | exact query_phase_Publication ..

private theorem store_phase_Publication (i j) : publicationPhase (Control.afterStore i j) = 0 := by
  unfold Control.afterStore
  repeat' split
  all_goals rfl

theorem publication_next {Q L g d ev dn} (hn : Control.next Q L g d ev = some (some dn)) :
    publicationPhase dn.site = publicationPhase d.site +
      (if d.site.pc ∈ Lib.barOneSites then 1 else 0) := by
  simp only [site_hit_Publication]
  obtain ⟨s,a,b,c,w⟩ := d
  cases s with
  | ld i | pb _ i | lb _ i | st9 i =>
    fin_cases i <;> simp only [Control.next] at hn
    all_goals repeat' split at hn
    all_goals cases hn
    all_goals rfl
  | _ =>
    simp only [Control.next] at hn
    repeat' split at hn
    all_goals cases hn
    all_goals first
      | rfl
      | exact init_phase_Publication ..
      | exact copy_phase_Publication ..
      | exact query_phase_Publication ..
      | exact after_query_phase_Publication ..
      | exact store_phase_Publication ..

end PTX.Kernels.InklingRelDecode.Proof.Prologue

end
end

/-! ## Prologue.PublishTail -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Prologue
open PTX Control

/-- The writer issues the scalar publication and the two halves of the count
pair in three consecutive events before reaching the first publication barrier. -/
@[expose] def publishTail : Site → Nat
  | .st9 j => 1+j.val
  | .bar18 => 3
  | .exit => 4
  | _ => 0

private theorem query_PublishTail (t d n) : publishTail (querySite t d n)=0 := by
  simp only [querySite]
  split_ifs <;> rfl

private theorem copy_PublishTail (d t n b j) : publishTail (afterCopy d t n b j)=0 := by
  fin_cases j <;> dsimp only [afterCopy] <;> repeat' split
  all_goals first | rfl | apply query_PublishTail

private theorem load_PublishTail (d t i) : publishTail (afterQuery d t i)=0 := by
  simp only [afterQuery]
  split_ifs <;> first | rfl | apply query_PublishTail

private theorem store_PublishTail (k h) : publishTail (Control.afterStore k h)=0 := by
  simp only [Control.afterStore]
  split_ifs <;> rfl

theorem publishTail_next {Q L g d ev dn} (hn : Control.next Q L g d ev = some (some dn)) :
    publishTail dn.site = publishTail d.site +
      (if d.site=.st8 ∨ (∃ j, d.site=.st9 j) ∨ d.site=.bar18 then 1 else 0) := by
  obtain ⟨s,a,b,c,w⟩ := d
  cases s <;> simp only [Control.next] at hn
  all_goals repeat' split at hn
  all_goals first | contradiction | cases hn
  all_goals first
    | rfl
    | apply query_PublishTail
    | apply copy_PublishTail
    | apply load_PublishTail
    | apply store_PublishTail
    | (unfold afterInit; split <;> rfl)
    | (rename_i eq; cases eq; rfl)

/-- Consecutive publication sites, ending at the releasing barrier. -/
@[expose] def pubSite : Fin 4 → Site
  | 0 => .st8 | 1 => .st9 0 | 2 => .st9 1 | 3 => .bar18

theorem pub_predecessor {Q L g d ev dn} (i : Fin 3)
    (hn : Control.next Q L g d ev = some (some dn)) (site : dn.site = pubSite i.succ) :
    d.site = pubSite i.castSucc := by
  have rank := publishTail_next hn
  rw [site] at rank
  have checked (s : Site) (i : Fin 3) : publishTail (pubSite i.succ) = publishTail s +
      (if s=.st8 ∨ (∃ j, s=.st9 j) ∨ s=.bar18 then 1 else 0) → s=pubSite i.castSucc := by
    revert i
    cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)
  exact checked _ i rank

private theorem not_st8_query (t d n) : querySite t d n ≠ .st8 := by
  simp only [querySite]
  split_ifs <;> simp

private theorem not_st8_copy (d t n b j) : afterCopy d t n b j ≠ .st8 := by
  fin_cases j <;> dsimp only [afterCopy] <;> repeat' split
  all_goals first | exact not_st8_query _ _ _ | simp

private theorem not_st8_load (d t i) : afterQuery d t i ≠ .st8 := by
  simp only [afterQuery]
  split_ifs <;> first | exact not_st8_query _ _ _ | simp

private theorem not_st8_store (k h) : Control.afterStore k h ≠ .st8 := by
  simp only [Control.afterStore]
  split_ifs <;> simp

/-- The fence is the only predecessor of the first publication store. -/
theorem fence_predecessor {Q L g d ev dn} (hn : Control.next Q L g d ev = some (some dn))
    (site : dn.site = .st8) : d.site = .fnc1 := by
  obtain ⟨s,a,b,c,w⟩ := d
  cases s <;> simp only [Control.next] at hn
  all_goals repeat' split at hn
  all_goals first | contradiction | cases hn
  all_goals first
    | rfl
    | (exfalso; revert site; simp only; apply not_st8_query)
    | (exfalso; revert site; simp only; apply not_st8_copy)
    | (exfalso; revert site; simp only; apply not_st8_load)
    | (exfalso; revert site; simp only; apply not_st8_store)
    | (exfalso; revert site; simp [afterInit]; split <;> simp)
    | (exfalso; revert site; simp)

end PTX.Kernels.InklingRelDecode.Proof.Prologue

end
end

/-! ## Prologue.QueryChain -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Prologue
open PTX Control

/-- The position of a site in the chain of the query stores up to the releasing barrier
(`stq 0 0` is 1, `bar18` is 37); zero elsewhere. -/
@[expose] def storeTail : Site → Nat
  | .stq i j => 4 * i.val + j.val + 1
  | .fnc1 => 33
  | .st8 => 34
  | .st9 j => 35 + j.val
  | .bar18 => 37
  | _ => 0

private theorem query_QueryChain (t d n) : storeTail (querySite t d n) ≤ 1 := by
  simp only [querySite]
  split_ifs <;> decide

private theorem copy_QueryChain (d t n b j) : storeTail (afterCopy d t n b j) ≤ 1 := by
  fin_cases j <;> dsimp only [afterCopy] <;> repeat' split
  all_goals first | exact query_QueryChain .. | simp [storeTail]

private theorem load_QueryChain (d t i) : storeTail (afterQuery d t i) ≤ 1 := by
  simp only [afterQuery]
  split_ifs <;> first | exact query_QueryChain .. | simp [storeTail]

private theorem store_QueryChain
    : ∀ i j, storeTail (Control.afterStore i j) = storeTail (.stq i j) + 1 := by
  decide +kernel

/-- A step enters the chain at its first site or moves one place along it. -/
theorem storeTail_next {Q L g d ev dn} (hn : Control.next Q L g d ev = some (some dn)) :
    storeTail dn.site ≤ 1 ∨ storeTail dn.site = storeTail d.site + 1 := by
  obtain ⟨s,a,b,c,w⟩ := d
  by_cases h9 : ∃ j, s = .st9 j
  · obtain ⟨j, rfl⟩ := h9
    fin_cases j <;> (simp only [Control.next] at hn; cases hn; right; rfl)
  cases s <;> simp only [Control.next] at hn
  all_goals try exact absurd ⟨_, rfl⟩ h9
  all_goals repeat' split at hn
  all_goals first | contradiction | cases hn
  all_goals first
    | (left; simp [storeTail]; done)
    | (right; rfl)
    | (left; apply query_QueryChain)
    | (left; apply copy_QueryChain)
    | (left; apply load_QueryChain)
    | (right; apply store_QueryChain)
    | (left; unfold afterInit; split <;> simp [storeTail])

/-- The site at a position of the chain. -/
@[expose] def chainSite (n : Nat) : Site :=
  if h : n < 32 then .stq ⟨n / 4, by omega⟩ ⟨n % 4, by omega⟩
  else if n = 32 then .fnc1 else if n = 33 then .st8 else if n = 34 then .st9 0
  else if n = 35 then .st9 1 else .bar18

theorem storeTail_chain : ∀ n < 37, storeTail (chainSite n) = n + 1 := by decide +kernel

/-- A site of the chain is the site at its position. -/
theorem chainSite_tail (s : Site) (pos : 1 ≤ storeTail s) : s = chainSite (storeTail s - 1) := by
  revert pos
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

end PTX.Kernels.InklingRelDecode.Proof.Prologue

end
end

/-! ## Prologue.Requests -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Prologue
open PTX Control

/-- The register request is the first instruction of the role. -/
@[expose] def requestPhase (s : Site) : Nat := if s = .sMax then 0 else 1

private theorem site_hit_Requests (s : Site) : s.pc ∈ Lib.requestPcs ↔ s = .sMax ∨ s = .exit := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem query_phase_Requests (t d n) : requestPhase (querySite t d n) = 1 := by
  unfold querySite
  repeat' split
  all_goals rfl

private theorem copy_phase_Requests (d t n b j) : requestPhase (afterCopy d t n b j) = 1 := by
  fin_cases j <;> dsimp only [afterCopy]
  all_goals repeat' split
  all_goals first | rfl | exact query_phase_Requests ..

private theorem init_phase_Requests (i) : requestPhase (afterInit i) = 1 := by
  unfold afterInit
  split <;> rfl

private theorem after_query_phase_Requests (d t j) : requestPhase (afterQuery d t j) = 1 := by
  unfold afterQuery
  repeat' split
  all_goals first | rfl | exact query_phase_Requests ..

private theorem store_phase_Requests (i j) : requestPhase (Control.afterStore i j) = 1 := by
  unfold Control.afterStore
  repeat' split
  all_goals rfl

theorem request_next {Q L g d ev dn} (step : Control.next Q L g d ev = some (some dn)) :
    requestPhase dn.site = requestPhase d.site +
      (if d.site.pc ∈ Lib.requestPcs then 1 else 0) := by
  simp only [site_hit_Requests]
  obtain ⟨s,a,b,c,w⟩ := d
  cases s with
  | ld i | pb _ i | lb _ i | st9 i =>
    fin_cases i <;> simp only [Control.next] at step
    all_goals repeat' split at step
    all_goals cases step
    all_goals rfl
  | _ =>
    simp only [Control.next] at step
    repeat' split at step
    all_goals cases step
    all_goals first
      | rfl
      | exact init_phase_Requests ..
      | exact copy_phase_Requests ..
      | exact query_phase_Requests ..
      | exact after_query_phase_Requests ..
      | exact store_phase_Requests ..

end PTX.Kernels.InklingRelDecode.Proof.Prologue

end
end

/-! ## Prologue.Control.Values -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Prologue.Control
open PTX.V5.Core (b32 b64)
open PTX PTX.Proof Loader.Word32

@[expose] def copyReg (r : Nat) : Bool :=
  682≤r && r≤740 && r ∈ [682,685,688,690,693,695,696,702,705,708,710,714,716,717,718,
    724,727,730,732,736,738,739,740]

/-- Keep request addresses and words, the guards, mbarrier operands, tensor map and
the live scalars handed to Softmax. Query payloads and their packed store operands
have no effect on the control path or on an mbarrier use. -/
@[expose] def ctl (r : Nat) : Bool :=
  copyReg r || r ∈ [3,177,199,490,491,492,493,526,527,528,532,533,666,
    746,751,756,761,766,771,776,781,791,792,1912,1949,2018,2019,2020,2021,2022,2023,2024] ||
  [(26,84),(182,197),(462,464),(478,489),(649,664),(1951,1954),(610,639),(641,648),(678,680),
    (2055,2058),(2059,2070),(691,692),(711,713),(733,735),(1955,1955),(2071,2076),
    (2077,2140),(2205,2205)].any fun (lo,hi) => lo ≤ r && r ≤ hi

noncomputable section

@[expose] def u32 (n : Nat) := b32 (n%2^32)
@[expose] def u64 (n : Nat) := b64 (n%2^64)
@[expose] def u16 (n : Nat) := Value.bits 16 (BitVec.ofNat 64 n)

/-- The common query-store address register after pc 520. Keep the same
32-bit operations as the PTX code so the following proof works on any launch. -/
@[expose] def queryBase (L : Launch) (t : Nat) : BitVec 64 :=
  add32 (W (L.sharedBase%2^32)) (xor32 (andi (shl (W t) 4) 2032) (andi (shl (W t) 1) 112))

/-- The election result and the guards computed from it. -/
@[expose] def voteReg (r : Nat) : Bool :=
  (26 ≤ r && r ≤ 37) || (41 ≤ r && r ≤ 52) ||
  (54 ≤ r && r ≤ 80 && r != 59 && r != 63 && r != 72)

/-- Query row group `gp` of lane `tid`: its row, the token of the row, the row sum of the
sixteen-bit chain (row plus doubled token, the row of the last group kept below 64) and the
head remainder. -/
@[expose] def qRow (tid gp : Nat) := tid / 8 % 16 + 16 * gp
@[expose] def qTok (tid gp : Nat) := qRow tid gp * 10923 / 65536
@[expose] def qSum (tid gp : Nat) := tid / 8 % 16 + (if gp = 3 then 48 else 0) + 2 * qTok tid gp

/-- The signed product of the row stride and the token of group `gp`. -/
@[expose] def qProd (Q : Params) (first : Value) (tid gp : Nat) : Nat :=
  Lib.sx Q.strideQ * Lib.sx ((Lib.word first).toNat + qTok tid gp)

/-- The row origin of query group `gp`: the base plus the doubled product. -/
@[expose] def queryOrigin (Q : Params) (first : Value) (tid gp : Nat) : Nat :=
  (Q.qBase + 2 * qProd Q first tid gp) % 2 ^ 64

/-- The head offset of group `gp` in elements: the head index plus the remainder, times 128. -/
@[expose] def qHoff (y tid gp : Nat) : Nat := (y * 6 + qSum tid gp % 8) % 2 ^ 32 * 128 % 2 ^ 32

/-- The Q-tile row pointer of query group `gp`. -/
@[expose] def queryPointer (Q : Params) (first : Value) (tid y gp : Nat) : Nat :=
  (queryOrigin Q first tid gp + 2 * qHoff y tid gp) % 2 ^ 64

/-- The block-table row of request `req`: the base plus four times the signed row offset. -/
@[expose] def btRow (Q : Params) (req : Nat) : Nat := Lib.sx (Q.strideBt * req) * 4 + Q.btBase

/-- The signed shift of a word by six: the block-table index of a preload half. -/
@[expose] def blkIx (n : Nat) : Nat := (shrs (W (n % 2 ^ 32)) 6).toNat

/-- The shifted offsets of the three preloads (`1912`, `712`, `734`). -/
@[expose] def blkOff (Q : Params) (split : Nat) : Nat → Nat
  | 0 => split * 128
  | 1 => (Q.splits + split) * 128
  | _ => Q.splits * 256 + split * 128

/-- The address register of block-table load `b`, half `h` (`2071 + 2 b + h`). -/
@[expose] def blockPtr (Q : Params) (req split b h : Nat) : Nat :=
  Lib.sx (blkIx (blkOff Q split b)) * 4 + btRow Q req + 4 * h

/-- The byte offset of element `e` of a query lane's sixteen: two halves of eight 16-bit words,
128 bytes apart. -/
@[expose] def qOff (e : Nat) : Nat := 2 * (e % 8) + 128 * (e / 8)

/-- The query load address `2077 + 16 gp + e`: the row pointer of group `gp`, the lane column
`8 (tid % 8)` in elements, and the offset of element `e`. -/
@[expose] def qLane (Q : Params) (first : Value) (tid y gp e : Nat) : Nat :=
  queryPointer Q first tid y gp + 16 * (tid % 8) + qOff e

/-- The registers of the query pointer chain at pcs 84 to 128, grouped by name range. -/
@[expose] def queryReg (r : Nat) : Bool :=
  (190 ≤ r && r ≤ 197) || (645 ≤ r && r ≤ 664) || (1951 ≤ r && r ≤ 1954) ||
  (2059 ≤ r && r ≤ 2070) ||
  (691 ≤ r && r ≤ 692) || (711 ≤ r && r ≤ 713) || (733 ≤ r && r ≤ 735) || r == 1955 ||
  (2071 ≤ r && r ≤ 2076) || (2077 ≤ r && r ≤ 2140) || r == 2205

/-- The values of the registers of `queryReg`: tokens, rows, remainders, head offsets, products,
origins and pointers of the four row groups of the lane. -/
@[expose] def queryValue (Q : Params) (first : Value) (tid y split req r : Nat) : Value :=
  if r ≤ 197 then
    if (r - 190) % 2 = 0 then u16 (2 * qTok tid ((196 - r) / 2)) else u16 (qSum tid ((197 - r) / 2))
  else if r ≤ 648 then b32 (((Lib.word first).toNat + qTok tid (r - 645)) % 2 ^ 32)
  else if r ≤ 656 then
    if (r - 649) % 2 = 0 then u32 (qSum tid ((r - 649) / 2)) else u32 (qSum tid ((r - 650) / 2) % 8)
  else if r ≤ 660 then u32 (y * 6 + qSum tid (r - 657) % 8)
  else if r ≤ 664 then u32 (qHoff y tid (r - 661))
  else if r ≤ 691 then u32 (Q.strideBt * req)
  else if r ≤ 692 then .bits 32 (shrs (W (blkOff Q split 0 % 2 ^ 32)) 6)
  else if r ≤ 711 then u32 (Q.splits + split)
  else if r ≤ 712 then u32 ((Q.splits + split) * 128)
  else if r ≤ 713 then .bits 32 (shrs (W (blkOff Q split 1 % 2 ^ 32)) 6)
  else if r ≤ 733 then u32 (Q.splits * 256)
  else if r ≤ 734 then u32 (Q.splits * 256 + split * 128)
  else if r ≤ 735 then .bits 32 (shrs (W (blkOff Q split 2 % 2 ^ 32)) 6)
  else if r ≤ 1954 then u64 (queryPointer Q first tid y (r - 1951))
  else if r ≤ 1955 then u64 (btRow Q req)
  else if r ≤ 2062 then u64 (qProd Q first tid (2062 - r))
  else if r ≤ 2070 then
    if (r - 2063) % 2 = 0 then u64 (2 * qProd Q first tid ((r - 2063) / 2))
    else u64 (queryOrigin Q first tid ((r - 2064) / 2))
  else if r ≤ 2076 then u64 (blockPtr Q req split ((r - 2071) / 2) ((r - 2071) % 2))
  else if r ≤ 2140 then u64 (qLane Q first tid y ((r - 2077) / 16) ((r - 2077) % 16))
  else u64 (16 * (tid % 8))

set_option linter.deprecated false in
/-- The lane address registers `2077 + 16 gp + e`. -/
theorem queryValue_lane {Q first tid y split req r} (lo : 2077 ≤ r) (hi : r ≤ 2140) :
    queryValue Q first tid y split req r =
      u64 (qLane Q first tid y ((r - 2077) / 16) ((r - 2077) % 16)) := by
  unfold queryValue
  repeat rw [if_neg (by omega)]
  rw [if_pos (by omega)]

@[expose] def registerValue (Q : Params) (L : Launch) (g : Nat) (w : Value) (first last seq : Value)
    (won : Bool) (r : Nat) : Value :=
  let d : D := {first,last,seq}
  let tid := g%L.block
  let coords := L.ctaidOf (g/L.block)
  let split := coords.get .x
  let req := (coords.get .z)%2^32
  let len := subValue d.last d.first
  let prior := subValue d.seq len
  let pastWord := Lib.word prior
  let seq127 := addi (Lib.word d.seq) 127
  let biased := add32 seq127 (shru (shrs seq127 31) 25)
  let num := iters Q.splits split (div128 seq127)
  let old := iters Q.splits split (div128 pastWord)
  let shift := add32 (W Q.splits) (not32 (W split))
  let n := preload Q.splits split d
  let laneRow := tid/8%16
  let token := fun group => (laneRow+16*group)*10923/65536
  match r with
  | 3 => .pred (decide (tid<32))
  | 38 => .pred (decide (laneRow+48<60))
  | 39 => .pred (scmp .gt .s (qlen d) (W (token 3)))
  | 40 => .pred (decide (tid<32))
  | 53 => .pred (decide (n≠0)) | 59 => .pred (decide (tid%128<64))
  | 63 => .pred (decide (n=1)) | 72 => .pred (decide (n<3))
  | 81 | 82 | 83 | 84 => .pred (queryOn tid (r-81) d)
  | 177 => .pred (decide (tid%128=0))
  | 182 | 183 | 184 | 185 => u16 (laneRow+16*(r-182))
  | 186 | 187 | 188 | 189 => u16 (token (189-r))
  | 462 => b32 tid | 463 => w | 464 => b32 (tid/32)
  | 478 => u32 split | 479 => u32 (coords.get .y) | 480 => b32 req
  | 481 => len | 482 => prior
  | 483 => .bits 32 (shru (positive (addi pastWord (-1023))) 7)
  | 484 => .bits 32 (div128 pastWord) | 485 => .bits 32 (andi biased (-128))
  | 486 => .bits 32 num | 487 => .bits 32 (positive num)
  | 488 => b32 (tid%128) | 489 => b32 (tid%8*8)
  | 490 => u32 ((coords.get .y)*6) | 491 => Lib.addBase w 256
  | 492 => b32 n | 493 => b32 (min 3 n)
  | 526 => u32 Q.strideQ | 527 => u32 Q.strideRel | 528 => u32 Q.strideBt
  | 532 => u32 Q.splits | 533 => u32 Q.nTok
  | 610 => d.first | 611 => d.last | 612 => d.seq
  | 625 => .bits 32 (addi pastWord (-1023)) | 626 => .bits 32 (positive (addi pastWord (-1023)))
  | 627 => .bits 32 (shrs pastWord 31) | 628 => .bits 32 (shru (shrs pastWord 31) 25)
  | 629 => .bits 32 (add32 pastWord (shru (shrs pastWord 31) 25))
  | 630 => .bits 32 seq127 | 631 => .bits 32 (shrs seq127 31)
  | 632 => .bits 32 (shru (shrs seq127 31) 25) | 633 => .bits 32 biased
  | 634 => .bits 32 (shrs biased 7) | 635 => .bits 32 (not32 (W split))
  | 636 => .bits 32 shift | 637 => .bits 32 (add32 shift (div128 seq127))
  | 638 => b32 laneRow | 639 => b32 (laneRow+48)
  | 641 | 642 | 643 | 644 => b32 (token (644-r))
  | 666 => u32 L.sharedBase
  | 678 => .bits 32 (add32 shift (div128 pastWord)) | 679 => .bits 32 old
  | 680 => .bits 32 (positive old)
  | 746 => .bits 32 (addi (queryBase L tid) 196608)
  | 751 => .bits 32 (addi (queryBase L tid) 204800)
  | 756 => .bits 32 (addi (queryBase L tid) 198656)
  | 761 => .bits 32 (addi (queryBase L tid) 206848)
  | 766 => .bits 32 (addi (queryBase L tid) 200704)
  | 771 => .bits 32 (addi (queryBase L tid) 208896)
  | 776 => .bits 32 (addi (queryBase L tid) 202752)
  | 781 => .bits 32 (addi (queryBase L tid) 210944)
  | 791 => .bits 32 (queryBase L tid)
  | 792 => u32 (L.sharedBase+212992) | 1912 => u32 (split*128)
  | 1949 => .ptr 64 true (.param (param "1")) 0
  | 2018 => b64 Q.qBase | 2019 => b64 Q.relBase | 2020 => b64 Q.btBase
  | 2021 => b64 Q.seqBase | 2022 => b64 Q.cuBase
  | 2023 => b64 Q.oBase | 2024 => b64 Q.lseBase
  | 2055 => u64 (Q.cuBase+4*req) | 2056 => u64 (Q.cuBase+4*req+4)
  | 2057 => u64 (Q.seqBase+4*req) | 2058 => b64 (4*req)
  | _ => if queryReg r then queryValue Q first tid (coords.get .y) split req r
    else if h : 613 ≤ r ∧ r < 625 then
      u32 (L.sharedBase+MbarRow.initOffset ⟨r-613,by omega⟩)
    else if r = 199 then u16 0
    else if 26 ≤ r ∧ r ≤ 37 then .pred (decide (tid<32) && won)
    else if (54 ≤ r ∧ r ≤ 57) ∨ (64 ≤ r ∧ r ≤ 67) ∨ (73 ≤ r ∧ r ≤ 76) then
      .pred (decide (tid%128<64) && won)
    else .pred won

@[expose] def copyValue (L : Launch) (broadcast : Value) : Nat → Value
  | 693 | 714 | 736 => broadcast
  | 695 | 716 | 738 => .bits 32 (andi (Lib.word broadcast) 1)
  | 696 | 717 | 739 => .bits 32 (shl (andi (Lib.word broadcast) 1) 14)
  | 682 | 718 | 740 => .bits 32 (copyBase L broadcast)
  | 685 => .bits 32 (addi (copyBase L broadcast) 98304)
  | 688 => .bits 32 (addi (copyBase L broadcast) 8192)
  | 690 => .bits 32 (addi (copyBase L broadcast) 106496)
  | 702 => .bits 32 (addi (copyBase L broadcast) 32768)
  | 705 => .bits 32 (addi (copyBase L broadcast) 131072)
  | 708 => .bits 32 (addi (copyBase L broadcast) 40960)
  | 710 => .bits 32 (addi (copyBase L broadcast) 139264)
  | 724 => .bits 32 (addi (copyBase L broadcast) 65536)
  | 727 => .bits 32 (addi (copyBase L broadcast) 163840)
  | 730 => .bits 32 (addi (copyBase L broadcast) 73728)
  | 732 => .bits 32 (addi (copyBase L broadcast) 172032)
  | _ => b32 0

@[expose] def valueOf (Q : Params) (L : Launch) (g : Nat) (w : Value) (d : D) (r : Nat) : Value :=
  if copyReg r then copyValue L d.broadcast r else
    registerValue Q L g w d.first d.last d.seq (voteReg r && d.elected) r

theorem valueOf_plain {Q L g w d r} (plain : copyReg r=false) :
    valueOf Q L g w d r=registerValue Q L g w d.first d.last d.seq (voteReg r && d.elected) r := by
  simp [valueOf,plain]

/-- The registers of the query pointer chain take `queryValue`. -/
theorem valueOf_query {Q L g w d r} (plain : copyReg r = false) (h : queryReg r = true) :
    valueOf Q L g w d r =
      queryValue Q d.first (g % L.block) ((L.ctaidOf (g / L.block)).get .y)
        ((L.ctaidOf (g / L.block)).get .x) ((L.ctaidOf (g / L.block)).get .z % 2 ^ 32) r := by
  rw [valueOf_plain plain]
  unfold registerValue
  split <;> first | (exfalso; simp_all [queryReg]; done) | simp [h]

end
end PTX.Kernels.InklingRelDecode.Proof.Prologue.Control

end
end

/-! ## Prologue.FenceCrossing -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Prologue
open PTX Control

private theorem init_not_bar2 (i : Fin 12) : afterInit i ≠ .bar2 := by
  simp only [afterInit]
  split <;> simp

private theorem head_site (s : Site) (h : s.rank < Site.bar2.rank) :
    s = .sMax ∨ (∃ i, s = .ld i) ∨ (∃ i, s = .el i) ∨ (∃ i, s = .init i) ∨ s = .fnc0 := by
  revert h
  cases s <;> first | (intro _; exact .inl rfl) | (intro _; exact .inr (.inr (.inr (.inr rfl)))) |
    (intro _; exact .inr (.inl ⟨_,rfl⟩)) | (intro _; exact .inr (.inr (.inl ⟨_,rfl⟩))) |
    (intro _; exact .inr (.inr (.inr (.inl ⟨_,rfl⟩)))) |
    (repeat' first | decide +kernel | (rename_i j; revert j))

/-- The first barrier of the preload follows only the shared proxy fence of the prologue. -/
theorem barrier_predecessor {Q L g d ev dn} (hn : Control.next Q L g d ev = some (some dn))
    (site : dn.site = .bar2) : d.site = .fnc0 := by
  have lt := rank_next hn
  rw [site] at lt
  obtain ⟨s,a,b,c,w⟩ := d
  rcases head_site s lt with rfl|⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩|rfl
  · cases hn; cases site
  · fin_cases i <;> simp only [Control.next] at hn <;> split at hn <;> cases hn <;> cases site
  · simp only [Control.next] at hn
    split at hn <;> try contradiction
    cases hn
    split at site
    · cases site
    · exact absurd site (init_not_bar2 i)
  · cases hn; exact absurd site (init_not_bar2 i)
  · rfl

end PTX.Kernels.InklingRelDecode.Proof.Prologue

end
end

/-! ## Prologue.Measure -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Prologue
open PTX Control

@[expose] def measure (d : D) := 4*574 - d.site.rank

theorem rank_bound (s : Site) : s.rank ≤ 4*574 := by
  cases s <;> repeat' first | decide | (rename_i j; revert j)

theorem measure_next {Q L g d dn ev} (hn : Control.next Q L g d ev = some (some dn)) :
    measure dn < measure d := by
  have lt := rank_next hn
  have bound := rank_bound dn.site
  unfold measure; omega

end PTX.Kernels.InklingRelDecode.Proof.Prologue

end
end

/-! ## Prologue.Ref -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Prologue

structure Ref (d : Control.D) (c : Cnt) : Prop where
  once : ∀ p, 130 ≤ p → p ≤ 315 → c p ≤ 1
  fresh : ∀ p, 130 ≤ p → p ≤ 315 → d.site.rank ≤ 4*p → c p = 0

theorem initial_ref : Ref {} (fun _ => 0) := ⟨by simp,by simp⟩

end PTX.Kernels.InklingRelDecode.Proof.Prologue

end
end

/-! ## Prologue.RegLedger -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Prologue
open PTX Control

theorem reg_ledger (s : Site) :
    Lib.ledgerOk s.pc (publicationPhase s) (requestPhase s) = true := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

theorem request_group (s : Site) (h : s.pc ∈ Lib.requestPcs) : Lib.dataReq s.pc = true := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

end PTX.Kernels.InklingRelDecode.Proof.Prologue

end
end

/-! ## Prologue.Control.Machine -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Prologue.Control
open PTX.V5.Core (b32)
open PTX PTX.Proof

/-- The initial zero moves precede the first loads. An elected initialization or
copy and a guarded query load can only be a site with its guard true. -/
@[expose] def Inv (t : Nat) (d : D) : Prop :=
  match d.site with
  | .sMax | .ld 0 => d.first = b32 0 ∧ d.last = b32 0 ∧ d.seq = b32 0
  | .ld 1 => d.last = b32 0 ∧ d.seq = b32 0
  | .ld 2 => d.seq = b32 0
  | .init _ => t < 32 ∧ d.elected = true
  | .arr _ => t%128 = 0
  | .ptc _ _ => t%128 < 64 ∧ d.elected = true
  | .ldq j => queryOn t (j.val/16) d = true
  | _ => True

end PTX.Kernels.InklingRelDecode.Proof.Prologue.Control

end
end

/-! ## Prologue.Control.TripBound -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Prologue.Control
open PTX PTX.Proof Loader.Word32

private theorem toSigned_r32 (x : BitVec 64) :
    -2 ^ 31 ≤ toSigned 32 (r32 x) ∧ toSigned 32 (r32 x) < 2 ^ 31 := by
  simp only [toSigned, r32, truncBits, BitVec.toNat_ofNat]
  split_ifs <;> omega

private theorem shift_range (x : BitVec 64) :
    ∃ y : Int, -(2^24) ≤ y ∧ y < 2^24 ∧ div128 x = i32 y := by
  let v := add32 x (shru (shrs x 31) 25)
  let z := toSigned 32 (r32 v)
  obtain ⟨lo,hi⟩ := toSigned_r32 v
  refine ⟨z/128,?_,?_,rfl⟩ <;> dsimp only [z] <;> omega

private theorem signed_add (s : Nat) (z : Int) (lo : -(2^31) ≤ s+z) (hi : s+z < 2^31) :
    intOf .s 32 (r32 (add32 (W s) (i32 z))) = s+z := by
  simp only [intOf,ite_true,toSigned,r32,add32,i32,W,truncBits,BitVec.toNat_ofNat,
    BitVec.toNat_add,BitVec.toNat_ofInt]
  split <;> omega

private theorem signed_i32 (z : Int) (lo : -(2^31) ≤ z) (hi : z < 2^31) :
    toSigned 32 (r32 (i32 z)) = z := by
  simp only [toSigned,r32,i32,truncBits,BitVec.toNat_ofNat,BitVec.toNat_ofInt]
  split <;> omega

private theorem nat_i32 (z : Int) (lo : 0 ≤ z) (hi : z < 2^31) :
    (r32 (i32 z)).toNat = z.toNat := by
  simp only [r32,i32,truncBits,BitVec.toNat_ofNat,BitVec.toNat_ofInt]
  omega

/-- Even an unconstrained sequence word supplies at most 2^24 blocks to the
signed division. Pre bounds the split count, hence the next softmax key. -/
theorem key_range {Q L m} (hp : Pre Q L m) (s : Nat) (hs : s<Q.splits) (x : BitVec 64) :
    let v := iters Q.splits s (div128 x)
    s + ((positive v).toNat+1)*Q.splits < 2^31 := by
  obtain ⟨y,lo,hi,hy⟩ := shift_range x
  let p := Q.splits-1-s
  let z : Int := p+y
  let q := z.tdiv (Q.splits : Int)
  have hp₁ := hp.splitsRange
  have pos := hp.splitsPos
  have small : Q.splits < 2^29 := by
    have le : Q.splits ≤ Q.splits*Q.nTok := Nat.le_mul_of_pos_right _ hp.nTokPos
    have slack := hp.outRangeSlack
    unfold heads headDim at slack
    omega
  have hz₁ : -(2^31) ≤ z := by dsimp [z,p]; omega
  have hz₂ : z < 2^31 := by dsimp [z,p]; omega
  have denom : intOf .s 32 (r32 (W Q.splits)) = Q.splits := by
    change toSigned 32 (r32 (W Q.splits)) = _
    rw [r32_W (by omega),toSigned_W (by omega)]
  have eq : iters Q.splits s (div128 x) = i32 q := by
    change intBits 32 ((intOf .s 32 (r32 (add32 (add32 (W Q.splits) (not32 (W s)))
      (div128 x)))).tdiv (intOf .s 32 (r32 (W Q.splits)))) = i32 q
    rw [hy,not32_add_W hs (by omega),signed_add _ _ hz₁ hz₂,denom]
    rfl
  intro v
  dsimp only [v]
  rw [eq]
  have divBounds (a : Int) (b : Nat) : min a 0 ≤ a.tdiv b ∧ a.tdiv b ≤ max a 0 ∧
      (a.tdiv b).toNat*b ≤ a.toNat := by
    cases a with
    | ofNat n =>
      have h := Nat.div_le_self n b
      have h' := Nat.div_mul_le_self n b
      change min (n:Int) 0 ≤ (↑(n/b):Int) ∧ (↑(n/b):Int) ≤ max (n:Int) 0 ∧ (n/b)*b≤n
      generalize n/b = k at *
      omega
    | negSucc n =>
      have h := Nat.div_le_self (n+1) b
      change min (Int.negSucc n) 0 ≤ -(↑((n+1)/b):Int) ∧
        -(↑((n+1)/b):Int) ≤ max (Int.negSucc n) 0 ∧ (-(↑((n+1)/b):Int)).toNat*b≤0
      rw [Int.toNat_of_nonpos (neg_nonpos.mpr (Nat.cast_nonneg _))]
      simp only [Int.negSucc_eq,zero_mul]
      generalize (n+1)/b = k at *
      omega
  obtain ⟨lb,ub,quot⟩ := divBounds z Q.splits
  change min z 0 ≤ q at lb
  change q ≤ max z 0 at ub
  change q.toNat*Q.splits ≤ z.toNat at quot
  have hq₁ : -(2^31) ≤ q := by omega
  have hq₂ : q < 2^31 := by omega
  have test : scmpi .gt .s (i32 q) 0 = decide (0<q) := by
    change decide (toSigned 32 (r32 (i32 q)) > toSigned 32 (i32 0)) = _
    rw [signed_i32 q hq₁ hq₂]
    rfl
  simp only [positive,test,decide_eq_true_eq]
  split
  · rename_i h
    rw [nat_i32 q (by omega) hq₂]
    rw [Nat.add_mul,Nat.one_mul]
    dsimp only [z,p] at quot
    omega
  · simp; omega

end PTX.Kernels.InklingRelDecode.Proof.Prologue.Control

end
end

/-! ## Prologue.QueryInput -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Prologue
open PTX.V5.Core (b32)
open PTX PTX.Proof Loader.Word32 Control

private theorem sx_small_QueryInput (n : Nat) (h : n < 2 ^ 31) : Lib.sx n = n := by
  unfold Lib.sx; omega

/-- The token of a row group is the row divided by six. -/
theorem qTok_eq (tid gp : Nat) (hgp : gp < 4) : qTok tid gp = (tid / 8 % 16 + 16 * gp) / 6 := by
  unfold qTok qRow
  omega

/-- The head of a row group: its offset in the sixth is below six. -/
theorem qSum_mod (tid gp : Nat) (hgp : gp < 4) :
    qSum tid gp % 8 = (tid / 8 % 16 + 16 * gp) % 6 := by
  unfold qSum
  rw [qTok_eq tid gp hgp]
  split_ifs with h <;> omega

/-- The query load address is the input byte address of its Q element. -/
theorem qLane_eq {Q : Params} {first : Value} {r tid y gp e : Nat}
    (hs : Q.strideQ < 2 ^ 31) (hf : first = b32 (Q.qStart r))
    (hx : Q.qStart r + qTok tid gp < 2 ^ 31) (hy : y < 2) (hgp : gp < 4) (he : e < 16)
    (hlt : Q.qBase + 2 * ((Q.qStart r + qTok tid gp) * Q.strideQ +
      (y * 6 + (tid / 8 % 16 + 16 * gp) % 6) * 128 + (8 * (tid % 8) + e % 8 + 64 * (e / 8))) <
        2 ^ 64) :
    qLane Q first tid y gp e = Q.qBase + 2 * ((Q.qStart r + qTok tid gp) * Q.strideQ +
      (y * 6 + (tid / 8 % 16 + 16 * gp) % 6) * 128 + (8 * (tid % 8) + e % 8 + 64 * (e / 8))) := by
  have w : (Lib.word first).toNat = Q.qStart r % 2 ^ 32 := by
    subst hf
    simp [Lib.word, b32, Ref.Mma.wordBits, truncBits, BitVec.toNat_ofNat]
    omega
  have prod : qProd Q first tid gp = (Q.qStart r + qTok tid gp) * Q.strideQ := by
    unfold qProd
    rw [w, Nat.mod_eq_of_lt (by omega : Q.qStart r < 2 ^ 32),
        sx_small_QueryInput _ hx, sx_small_QueryInput _ hs,
      Nat.mul_comm]
  have rem := qSum_mod tid gp hgp
  have hq := qTok_eq tid gp hgp
  have hh : (y * 6 + qSum tid gp % 8) % 2 ^ 32 * 128 % 2 ^ 32 =
      (y * 6 + qSum tid gp % 8) * 128 := by
    omega
  unfold qLane queryPointer queryOrigin qHoff qOff
  rw [prod, hh, rem]
  have : 0 ≤ tid := Nat.zero_le _
  omega

/-- The word difference of two request words is the length of the request. -/
theorem qlen_word {Q : Params} {d : D} {r : Nat} (hf : d.first = b32 (Q.qStart r))
    (hl : d.last = b32 (Q.qStart (r + 1))) (hm : Q.qStart r ≤ Q.qStart (r + 1))
    (hb : Q.qStart (r + 1) < 2 ^ 31) : qlen d = W (Q.qLen r) := by
  unfold qlen subValue
  rw [hf, hl]
  have e : Q.qLen r = Q.qStart (r + 1) - Q.qStart r := rfl
  rw [e]
  generalize Q.qStart r = A at *
  generalize Q.qStart (r + 1) = B at *
  apply BitVec.eq_of_toNat_eq
  simp only [Lib.word, Ref.Mma.wordBits, b32, sub32, truncBits, Option.getD_some,
    BitVec.toNat_ofNat, BitVec.toNat_sub, W]
  simp (disch := omega) only [Nat.mod_eq_of_lt]
  omega

end PTX.Kernels.InklingRelDecode.Proof.Prologue

end
end

/-! ## Prologue.Time -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Prologue
open PTX Control

/-- Dense site order includes each vector-store substep; barrier 1 meets Dispatch at 281. -/
@[expose] def time (d : D) := Lib.Slots.prologue + allSites.idxOf d.site

theorem last_bar_time (a b c : Value) (w : Bool) (recv : Value := V5.Core.b32 0) :
    time ⟨.bar18,a,b,c,w,recv⟩ = Lib.Slots.publish := by
  change Lib.Slots.prologue + allSites.idxOf .bar18 = Lib.Slots.publish
  decide +kernel

theorem time_floor (d : D) : 2 ≤ time d := by unfold time Lib.Slots.prologue; omega

end PTX.Kernels.InklingRelDecode.Proof.Prologue

end
end

/-! ## Prologue.RefNext -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Prologue

private theorem scalar_rank (s : Site) (hi : s.pc ≤ 315) : s.rank = 4*s.pc := by
  suffices h : s.sub=0 by simp [Site.rank,h]
  cases s <;> try rfl
  · change 526+6*_ ≤ 315 at hi; omega
  · change 571≤315 at hi; omega

theorem ref_next {Q L g d dn e c} (h : Ref d c) (pc : e.pc = d.site.pc)
    (hn : Control.next Q L g d e = some (some dn)) : Ref dn (bump c e) := by
  have lt := rank_next hn
  constructor
  · intro p lo hi
    by_cases eq : e.pc=p
    · have source := pc.symm.trans eq
      have zero := h.fresh p lo hi (by rw [scalar_rank d.site (source ▸ hi),source])
      simp [bump,eq,zero]
    · simpa [bump,beq_eq_false_iff_ne.mpr eq] using h.once p lo hi
  · intro p lo hi before
    have zero := h.fresh p lo hi (by omega)
    have ne : e.pc ≠ p := by
      intro eq
      have source := pc.symm.trans eq
      rw [scalar_rank d.site (source ▸ hi),source] at lt
      omega
    simp [bump,beq_eq_false_iff_ne.mpr ne,zero]

end PTX.Kernels.InklingRelDecode.Proof.Prologue

end
end

/-! ## Prologue.Control.Payload -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Prologue.Control
open PTX PTX.Proof

/-- The subtraction at 38 reads the first word as bits. At 42 the length is
the right operand, so a surviving length is the integer result of pc 38. -/
@[expose] def Words (d : D) : Prop :=
  (Ref.Mma.wordBits d.first).isSome ∧ ∃ x, subValue d.last d.first = .bits 32 x

@[expose] def Payload (d : D) : Prop :=
  (41 ≤ d.site.pc → (Ref.Mma.wordBits d.first).isSome) ∧
  (130 ≤ d.site.pc → ∃ x, subValue d.last d.first = .bits 32 x)

theorem words_payload {d : D} (ok : Words d) : Payload d := ⟨fun _ => ok.1,fun _ => ok.2⟩

private theorem later (s : Site) (h₀ : s ≠ .sMax) (hr : ∀ j, s ≠ .ld j) : 130 ≤ s.pc := by
  have bound (z : Site) : (match z with | .sMax | .ld _ => True | _ => 130 ≤ z.pc) := by
    cases z <;> repeat' first | exact trivial | (rename_i i; revert i)
    all_goals decide +kernel
  have hb := bound s
  cases s <;> first | exact hb | contradiction | exact False.elim (hr _ rfl)

private theorem unchanged {Q L g d e t} (hn : next Q L g d e = some (some t))
    (h : ∀ j, d.site ≠ .ld j) : t.first = d.first ∧ t.last = d.last := by
  cases hs : d.site <;> simp only [next,hs] at hn
  all_goals try exact False.elim (h _ hs)
  all_goals repeat' split at hn
  all_goals first | contradiction | (cases hn; exact ⟨rfl,rfl⟩) | cases hn

/-- Outside the three request reads the successor changes only the site or the
winner of an election. The initial setmaxnreg advances to the first read. -/
theorem payload_next {Q L g d e t} (hn : next Q L g d e = some (some t))
    (hi : Payload d) (h : ∀ j, d.site ≠ .ld j) : Payload t := by
  by_cases head : d.site=.sMax
  · simp only [next,head,Option.some.injEq] at hn
    subst t
    change (41≤34 → _) ∧ (130≤34 → _)
    exact ⟨fun h => by omega,fun h => by omega⟩
  · obtain ⟨a,b⟩ := unchanged hn h
    have bound := later d.site head h
    exact words_payload ⟨a ▸ hi.1 (by omega),b ▸ a ▸ hi.2 bound⟩

end PTX.Kernels.InklingRelDecode.Proof.Prologue.Control

end
end

/-! ## Prologue.InvNext -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Prologue.Control
open PTX PTX.Proof

private theorem query_inv (t : Nat) (d : D) (group : Nat) (won : Bool) :
    Inv t {d with site := querySite t d group,elected := won} := by
  unfold querySite
  repeat' split
  all_goals first | exact True.intro |
    (rename_i selected; exact (Bool.and_eq_true_iff.mp selected).2)

private theorem copy_inv (t n : Nat) (d : D) (won : Bool) (b j) :
    Inv t {d with site := afterCopy d t n b j,elected := won} := by
  fin_cases j <;> simp only [afterCopy]
  all_goals repeat' split
  all_goals first | trivial | exact query_inv ..

private theorem query_next (t : Nat) (d : D) (j : Fin 64) (on : queryOn t (j.val/16) d) :
    Inv t {d with site := afterQuery d t j} := by
  unfold afterQuery
  split
  · split
    · exact query_inv t d _ d.elected
    · change queryOn t ((j.val+1)/16) d=true
      rwa [show (j.val+1)/16=j.val/16 by omega]
  · trivial

theorem inv_next {Q L g d dn ev} (hi : Inv (g%L.block) d)
    (move : next Q L g d ev=some (some dn)) : Inv (g%L.block) dn := by
  obtain ⟨s,a,z,c,won,recv⟩ := d
  cases s
  case' ld j => fin_cases j
  case' pb b j => fin_cases j
  case' lb b j => fin_cases j
  case' st9 j => fin_cases j
  all_goals simp only [next] at move
  all_goals repeat' split at move
  all_goals cases move
  all_goals first | trivial | exact hi.2 | exact query_inv .. |
    exact copy_inv .. | exact query_next _ _ _ hi |
    (unfold afterStore; split_ifs <;> trivial) | (unfold afterInit; split <;> trivial) |
    (simp_all [Inv])

end PTX.Kernels.InklingRelDecode.Proof.Prologue.Control

end
end

/-! ## Prologue.Nc -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Prologue.Control
open PTX

/-- No event payload stops an active Prologue fragment. -/
public theorem no_stop {Q L g d e} (live : d.site ≠ .exit) :
    next Q L g d e ≠ some none := by
  intro stop
  cases hs : d.site <;> simp only [next,hs] at stop
  all_goals repeat' first
    | contradiction | (solve | cases stop) | (solve | simp [hs] at live) | split at stop

end PTX.Kernels.InklingRelDecode.Proof.Prologue.Control

end

/-! ## Prologue.Shape -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Prologue
open PTX.V5.Core (b32)
open PTX PTX.Proof Control

/-- An instruction of code shard 0. -/
private theorem shardAt0_Shape {pc : Nat} {ins : Instr}
    (h : V5.Cert.shardInstr Cert.Shard0.shardCode 0 pc = some ins) :
    kernel.code[pc]? = some ins :=
  V5.Cert.shard_code Cert.Shard0.shardCode_ok h

variable {Q : Params} {L : Launch} {m : Mem0} {g : Nat} {w : Value} {d : D}
  {t : TState} {e : Event} {o : Option TState} {ins : Instr}

theorem init_fetch (i : Fin 12) : kernel.code[(Site.init i).pc]? =
    some ⟨some (26+i.val,false),.mbarInit (613+i.val) 0 (.imm 1)⟩ := by
  fin_cases i <;> exact shardAt0_Shape rfl

/-- The mbarriers a native prologue state names: the first `i + 1` at the initialization of
mbarrier `i`, all twelve at a `kv_ready` arrive or a preload copy. -/
theorem atD_mbars (ht : Ref.Prologue.AtD Q L g w d t) :
    (∀ i : Fin 12, d.site = .init i → Ref.Prologue.Mbars L (i.val + 1) t) ∧
    (∀ b : Fin 3, d.site = .arr b → Ref.Prologue.Mbars L 12 t) ∧
    (∀ (b : Fin 3) (j : Fin 4), d.site = .ptc b j → Ref.Prologue.Mbars L 12 t) := by
  obtain ⟨_, -, -, -, -, -, -, hr⟩ := ht
  unfold Ref.Prologue.Regs at hr
  refine ⟨fun i hs => ?_, fun b hs => ?_, fun b j hs => ?_⟩ <;> rw [hs] at hr
  · exact hr.2.2.1
  · exact hr.2.2.1
  · exact hr.1.2.2.1

/-- The tensor map pointer `%rd1949` keeps the startup's value through the prologue. -/
theorem atD_kvDesc (ht : Ref.Prologue.AtD Q L g w d t) :
    t.regs 1949 = some (.ptr 64 true (.param (param "1")) 0) := by
  obtain ⟨_, -, -, -, -, entry, frame, -⟩ := ht
  exact (Ref.Prologue.entry_regs entry frame).2.2.2.2.2.2.2.2.2.2.1

/-- The address register of mbarrier `i` among the first `k` holds its shared address, which is
an aligned 32-bit word. -/
theorem mbars_object {k : Nat} (hp : Pre Q L m) (hm : Ref.Prologue.Mbars L k t) (i : Fin 12)
    (hi : i.val < k) :
    let addr := L.sharedBase + MbarRow.initOffset i
    t.regs (613 + i.val) = some (b32 addr) ∧ addr < 2^32 ∧ addr % 8 = 0 := by
  have reg := hm.2 i hi
  rw [Ref.Prologue.rMbar] at reg
  have off : ∀ j : Fin 12, Ref.Prologue.mbarOff j = MbarRow.initOffset j := by decide +kernel
  have table : ∀ j : Fin 12, MbarRow.initOffset j < sharedBytes ∧
      MbarRow.initOffset j % 8 = 0 := by decide +kernel
  have range := hp.sharedRange
  have align := hp.sharedAlignment
  obtain ⟨h, ha⟩ := table i
  have bound : L.sharedBase + MbarRow.initOffset i < 2^32 := by omega
  rw [off, Ref.Prologue.u32, Nat.mod_eq_of_lt bound] at reg
  exact ⟨reg, bound, by omega⟩

/-- The initialization of mbarrier `i`. -/
theorem init_shape (hp : Pre Q L m) (ht : Ref.Prologue.AtD Q L g w d t) (i : Fin 12)
    (hs : d.site = .init i) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    e.kind = .mbInit (MbarRow.loc L g (MbarRow.initOffset i)) 1 := by
  rw [hs] at hc
  obtain rfl := Option.some.inj (hc.symm.trans (init_fetch i))
  obtain ⟨reg,bound,aligned⟩ := mbars_object hp ((atD_mbars ht).1 i hs) i (by omega)
  have hi := V5.Core.tma_mbarInit (L := L) (g := g) (t := t) (n := 1) reg bound aligned
    (by decide) (by decide)
  change Fires _ (widenMbarScope Assumptions.all t.pc
    (tmaTmpl L g t (.mbarInit (613 + i.val) 0 (.imm 1)))) e o at hf
  erw [hi] at hf
  simp only [widenMbarScope] at hf
  split_ifs at hf <;> exact congrArg Event.kind hf.1

@[expose] def readyIndex (b : Fin 3) : Fin 12 := ⟨2*b.val,by omega⟩

theorem ready_addr (b : Fin 3) : MbarRow.initOffset (readyIndex b) = Iface.kvReady b := by
  fin_cases b <;> rfl

/-- The `kv_ready` arrive of block `b`. -/
theorem arrive_shape (hp : Pre Q L m) (ht : Ref.Prologue.AtD Q L g w d t) (b : Fin 3)
    (hs : d.site = .arr b) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    RowCert.Arrive e (MbarRow.loc L g (Iface.kvReady b)) 65536 := by
  have fetch : kernel.code[(Site.arr b).pc]? = some ⟨some (177,false),
      .mbarArrive (613+2*b.val) 0 (.imm 65536) (.imm 1) false true .cta none⟩ := by
    fin_cases b
    · exact (shardAt0_Shape (pc := 193) rfl)
    · exact (shardAt0_Shape (pc := 237) rfl)
    · exact (shardAt0_Shape (pc := 279) rfl)
  rw [hs] at hc
  obtain rfl := Option.some.inj (hc.symm.trans fetch)
  obtain ⟨reg,bound,aligned⟩ := mbars_object hp ((atD_mbars ht).2.1 b hs) (readyIndex b)
    (by simp [readyIndex]; omega)
  rw [← ready_addr b]
  exact Export.V5Ops.fires_arrive_exact (by rfl) (V5.Core.mbarLoc_b32 reg bound aligned) (by rfl)
    (by rfl) hf

end PTX.Kernels.InklingRelDecode.Proof.Prologue

end
end

/-! ## Prologue.BlockInput -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Prologue
open PTX PTX.Proof Loader.Word32 Control

private theorem sx_small_BlockInput (n : Nat) (h : n < 2 ^ 31) : Lib.sx n = n := by
  unfold Lib.sx; omega

private theorem shift_small (n : Nat) (h : n < 2 ^ 31) :
    (shrs (W (n % 2 ^ 32)) 6).toNat = n / 64 := by
  rw [Nat.mod_eq_of_lt (by omega)]
  have := toNat_shrs_W h (k := 6) (by decide)
  have e : ((6 : Nat) : Int) = 6 := rfl
  rw [e] at this
  rw [this]
  simp only [W, BitVec.toNat_ofNat]
  omega

/-- The block-table address of the load of half `h` of preload `b`. -/
theorem block_ptr_eq {Q : Params} {req split b h : Nat} (hq : Q.seqK req + 511 < 2 ^ 31)
    (hb : b < 3) (hh : h < 2) (hlt : split + b * Q.splits < Q.blocks req)
    (hidx : req * Q.strideBt + (2 * (split + b * Q.splits) + h) < 2 ^ 31) :
    blockPtr Q req split b h =
      Q.btBase + 4 * (req * Q.strideBt + (2 * (split + b * Q.splits) + h)) := by
  have bl : Q.blocks req ≤ 2 ^ 24 := by unfold Params.blocks; omega
  have off : blkOff Q split b < 2 ^ 31 ∧ blkOff Q split b / 64 = 2 * (split + b * Q.splits) := by
    interval_cases b <;> simp only [blkOff] <;> constructor <;> omega
  have row : Lib.sx (Q.strideBt * req) = Q.strideBt * req := sx_small_BlockInput _ (by
    rw [Nat.mul_comm]; omega)
  unfold blockPtr btRow blkIx
  rw [shift_small _ off.1, off.2, sx_small_BlockInput _ (by omega), row]
  rw [Nat.mul_comm Q.strideBt req]
  omega

end PTX.Kernels.InklingRelDecode.Proof.Prologue

end
end

/-! ## Prologue.Input -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Prologue
open PTX.V5.Core (b32 b64)
open PTX PTX.Proof Control

/-- An instruction of code shard 0. -/
private theorem shardAt0_Input {pc : Nat} {ins : Instr}
    (h : V5.Cert.shardInstr Cert.Shard0.shardCode 0 pc = some ins) :
    kernel.code[pc]? = some ins :=
  V5.Cert.shard_code Cert.Shard0.shardCode_ok h

@[expose] def requestAddr (Q : Params) (r : Nat) : Fin 3 → Nat
  | 0 => Q.cuBase+4*r | 1 => Q.cuBase+4*(r+1) | 2 => Q.seqBase+4*r

@[expose] def requestWord (Q : Params) (r : Nat) : Fin 3 → Nat
  | 0 => Q.qStart r | 1 => Q.qStart (r+1) | 2 => Q.seqK r

private theorem address_lt {Q L m r} (hp : Pre Q L m) (hr : r<Q.b) (i : Fin 3) :
    requestAddr Q r i < 2^64 := by
  apply hp.readsRange
  fin_cases i
  · exact .inr (.inr (.inr (.inl ⟨r,hr.le,0,by decide,rfl⟩)))
  · exact .inr (.inr (.inr (.inl ⟨r+1,by omega,0,by decide,rfl⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨r,hr,0,by decide,rfl⟩))))

private theorem request_read {Q L g w d t ins o a bs} (i : Fin 3) (hs : d.site=Site.ld i)
    (ht : Ref.Prologue.AtD Q L g w d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) ⟨d.site.pc,.rd a bs⟩ o)
    {r : Nat} (req : (L.ctaidOf (g/L.block)).get .z = r) (small : r<2^32)
    (bound : requestAddr Q r i<2^64) : a = Lib.globalWordAcc (requestAddr Q r i) := by
  obtain ⟨_,_,sub,_,_,_,_,regs⟩ := ht
  have hsub : t.sub=0 := by change t.sub=d.site.sub at sub; rw [hs] at sub; exact sub
  have reg : t.regs (2055+i.val) = some (b64 (Ref.Prologue.reqAddr Q L g i)) := by
    obtain ⟨s,a,b,c,e,f⟩ := d
    change s = _ at hs
    subst hs
    have key := (Ref.Prologue.rReq i).symm
    fin_cases i
    · exact key ▸ regs.2.1
    · exact key ▸ regs.2.2.1
    · exact key ▸ regs.2.2.2.1
  have val : Ref.Prologue.reqAddr Q L g i = requestAddr Q r i := by
    have hr : (L.ctaidOf (g/L.block)).get .z % 2^32 = r := by rw [req, Nat.mod_eq_of_lt small]
    fin_cases i <;> simp only [Ref.Prologue.reqAddr, Ref.Prologue.reqOf, Ref.Prologue.ctaZ, hr,
      requestAddr]
  rw [val] at reg
  have fire : Fires d.site.pc (loadTmpl Assumptions.all L g t .global false 32 [610+i.val]
      (2055+i.val) 0) ⟨d.site.pc,.rd a bs⟩ o := by
    rw [hs] at hc
    fin_cases i
    · obtain rfl := Option.some.inj (hc.symm.trans (shardAt0_Input (pc := 34) rfl)); exact hf
    · obtain rfl := Option.some.inj (hc.symm.trans (shardAt0_Input (pc := 37) rfl)); exact hf
    · obtain rfl := Option.some.inj (hc.symm.trans (shardAt0_Input (pc := 41) rfl)); exact hf
  rcases Lib.fires_global_word_load hsub reg fire with ⟨_,h⟩|⟨_,h⟩
  · have eq := (Kind.rd.inj h).1
    change requestAddr Q r i < 18446744073709551616 at bound
    simpa [truncBits,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound] using eq
  · cases h

/-- A request-word load reads input bytes. -/
theorem request_input {Q L m g w d t ins o a bs} (hp : Pre Q L m) (hg : g<L.threads) (i : Fin 3)
    (hs : d.site=Site.ld i) (ht : Ref.Prologue.AtD Q L g w d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) ⟨d.site.pc,.rd a bs⟩ o) :
    Iface.InputAcc Q a := by
  let r := (L.ctaidOf (g/L.block)).get .z
  have hr : r<Q.b := (Lib.coordinate_bounds hp hg).2.2
  have hb := hp.bRange
  obtain rfl := request_read i hs ht hc hf (r := r) rfl (by omega) (address_lt hp hr i)
  refine ⟨rfl, rfl, fun j hj => ?_⟩
  fin_cases i
  · exact .inr (.inr (.inr (.inl ⟨r, hr.le, j, hj, by simp [Lib.globalWordAcc, requestAddr]⟩)))
  · exact .inr (.inr (.inr (.inl ⟨r+1, by omega, j, hj,
      by simp [Lib.globalWordAcc, requestAddr]⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨r, hr, j, hj,
      by simp [Lib.globalWordAcc, requestAddr]⟩))))

/-- The three request registers retain the exact launch words, including the tags of their bytes. -/
theorem request_value {Q L m X g k w d t ins o a bs} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hg : g<L.threads) (i : Fin 3)
    (hs : d.site=Site.ld i) (ht : Ref.Prologue.AtD Q L g w d t)
    (hc : kernel.code[d.site.pc]? = some ins) (he : X.get (g,k) = some ⟨d.site.pc,.rd a bs⟩)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) ⟨d.site.pc,.rd a bs⟩ o) :
    rebuild 3 bs = .ok (b32 (requestWord Q ((L.ctaidOf (g/L.block)).get .z) i)) := by
  let r := (L.ctaidOf (g/L.block)).get .z
  have hr : r<Q.b := (Lib.coordinate_bounds hp hg).2.2
  have hb := hp.bRange
  obtain rfl := request_read i hs ht hc hf (r := r) rfl (by omega) (address_lt hp hr i)
  have ro := LaunchReads.of_forall (hX.asm _ (show Assumptions.inputReadOnly ∈
    Assumptions.all by simp [Assumptions.all]))
  apply LaunchReads.value (v := b32 (requestWord Q r i)) hX ro he _ rfl
    (fun _ _ => trivial) _ (by decide : 0<4) rfl
  · rw [hs]; fin_cases i <;> decide
  · intro j hj
    change m ⟨.global,0,requestAddr Q r i+j⟩ = _
    fin_cases i
    · exact hp.cuInput _ hr.le j hj
    · exact hp.cuInput _ (by omega : r+1≤Q.b) j hj
    · exact hp.seqInput _ hr j hj

end PTX.Kernels.InklingRelDecode.Proof.Prologue

end
end

/-! ## Prologue.PreloadCount -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Prologue
open PTX.V5.Core (b32)
open PTX PTX.Proof Loader.Word32 Control

private theorem positive_nat (n : Nat) (h : n<2^31) : positive (W n) = W n := by
  have test : scmpi .gt .s (W n) 0 = decide (n>0) := scmp_gt_W h (by decide)
  simp only [positive,test,decide_eq_true_eq,r32_W (show n<2^32 by omega)]
  split
  · rfl
  · have hn : n=0 := by omega
    rw [hn]; rfl

private theorem div128_nat (n : Nat) (h : n<2^31) : div128 (W n) = W (n/128) := by
  unfold div128
  have sign : shrs (W n) 31 = W (n/2^31) := toNat_shrs_W h (k := 31) (by decide)
  rw [sign,Nat.div_eq_of_lt h]
  change shrs (add32 (W n) (W 0)) 7 = _
  rw [add32_W (by omega),Nat.add_zero]
  exact toNat_shrs_W h (k := 7) (by decide)

private theorem iters_nat {n s z : Nat} (hs : s<n) (h : n+z<2^31) :
    (positive (iters n s (W z))) = W ((z-s+(n-1))/n) := by
  have num : n-1-s+z < 2^31 := by omega
  have D (x : Nat) (hx : x<2^31) : intOf .s 32 (r32 (W x)) = x := by
    change toSigned 32 (r32 (W x)) = x
    rw [r32_W (by omega),toSigned_W hx]
  change positive (intBits 32 ((intOf .s 32 (r32 (add32 (add32 (W n) (not32 (W s)))
    (W z)))).tdiv (intOf .s 32 (r32 (W n))))) = _
  rw [not32_add_W hs (by omega),add32_W (by omega),D _ num,D n (by omega)]
  change positive (i32 (↑((n-1-s+z)/n) : Int)) = _
  have le := Nat.div_le_self (n-1-s+z) n
  rw [i32_W (by omega),positive_nat _ (by omega)]
  by_cases hz : s≤z
  · rw [show n-1-s+z = z-s+(n-1) by omega]
  · rw [Nat.div_eq_of_lt (show n-1-s+z<n by omega),
      Nat.div_eq_of_lt (show z-s+(n-1)<n by omega)]

/-- The second published word is the launch's iteration count, including an empty split. -/
theorem published_iters {Q L m g d} (hp : Pre Q L m) (hg : g<L.threads)
    (seq : d.seq = b32 (Q.seqK ((L.ctaidOf (g/L.block)).get .z))) :
    valueOf Q L g w d 487 =
      b32 (Lib.blocksOf Q L (g/L.block)) := by
  let r := (L.ctaidOf (g/L.block)).get .z
  let s := (L.ctaidOf (g/L.block)).get .x
  obtain ⟨hx,_,hr⟩ := Lib.coordinate_bounds hp hg
  change r<Q.b at hr
  change s<Q.splits at hx
  have seqBound := hp.seqRange r hr
  have splits := hp.splitsRange
  change Value.bits 32 (positive (iters Q.splits s (div128 (addi (Lib.word d.seq) 127)))) = _
  change d.seq = b32 (Q.seqK r) at seq
  have word : Lib.word (b32 (Q.seqK r)) = W (Q.seqK r) := r32_W (by omega)
  rw [seq,word]
  have add : addi (W (Q.seqK r)) 127 = W (Q.seqK r+127) :=
    addi_W (n := 127) (by decide) (by omega)
  rw [add,div128_nat _ (by omega),iters_nat hx (by omega)]
  rfl

/-- The split count computed by the instructions agrees with the interface's capped count
when the three words came from the request arrays. -/
theorem preload_count {Q L m g d} (hp : Pre Q L m) (hg : g<L.threads)
    (first : d.first = b32 (Q.qStart ((L.ctaidOf (g/L.block)).get .z)))
    (last : d.last = b32 (Q.qStart (((L.ctaidOf (g/L.block)).get .z)+1)))
    (seq : d.seq = b32 (Q.seqK ((L.ctaidOf (g/L.block)).get .z))) :
    min 3 (preload Q.splits ((L.ctaidOf (g/L.block)).get .x) d) =
      Iface.preloadCount Q L (g/L.block) := by
  let r := (L.ctaidOf (g/L.block)).get .z
  let s := (L.ctaidOf (g/L.block)).get .x
  change d.seq = b32 (Q.seqK r) at seq
  obtain ⟨hx,_,hr⟩ := Lib.coordinate_bounds hp hg
  change r<Q.b at hr
  change s<Q.splits at hx
  have bound := (Lib.qStart_mono hp (r := r+1) (r' := Q.b) (by omega) le_rfl).trans hp.cuEnd
  have tok := hp.nTokRange
  have len := hp.qLenSeq r hr
  have seqBound := hp.seqRange r hr
  have splits := hp.splitsRange
  have mono := hp.cuMono r hr
  have word (n : Nat) (h : n<2^32) : Lib.word (b32 n) = W n := r32_W h
  have sub (a b : Nat) (hab : b≤a) (ha : a<2^32) : subValue (b32 a) (b32 b) = b32 (a-b) := by
    change Value.bits 32 (sub32 (Lib.word (b32 a)) (Lib.word (b32 b))) = _
    rw [word _ ha,word _ (by omega),sub32_W hab ha]
    rfl
  have prior : past d = W (Q.past r) := by
    unfold past
    rw [first,last,seq,sub _ _ mono (by omega)]
    change Lib.word (subValue (b32 (Q.seqK r)) (b32 (Q.qLen r))) = _
    rw [sub _ _ len (by omega)]
    exact word _ (by omega)
  have old := Nat.sub_le (Q.seqK r) (Q.qLen r)
  change Q.past r ≤ _ at old
  have cap (z : Nat) : (z-s+(Q.splits-1))/Q.splits ≤ z+Q.splits :=
    (Nat.div_le_self _ _).trans (by omega)
  change min 3 (preload Q.splits s d) = _
  unfold preload
  have plus : addi (W (Q.seqK r)) 127 = W (Q.seqK r+127) :=
    addi_W (n := 127) (by decide) (by omega)
  rw [prior,seq,word _ (by omega),plus,
    div128_nat _ (by omega),div128_nat _ (by omega)]
  have bound1 := cap (Q.past r/128)
  have bound2 := cap ((Q.seqK r+127)/128)
  change min 3 (min32 (positive (iters Q.splits s (W (Q.past r/128))))
    (positive (iters Q.splits s (W ((Q.seqK r+127)/128))))).toNat = _
  rw [iters_nat hx (by omega),iters_nat hx (by omega),min32_W (by omega) (by omega),
    toNat_W (by omega)]
  rfl

@[expose] def publishValue (Q : Params) (L : Launch) (c : Nat) : Fin 2 → Nat
  | 0 => Iface.preloadCount Q L c
  | 1 => Q.numIters ((L.ctaidOf c).get .z) ((L.ctaidOf c).get .x)

end PTX.Kernels.InklingRelDecode.Proof.Prologue

end
end

/-! ## Prologue.ShapeCopy -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Prologue
open PTX PTX.Proof Control

/-- The destination and barrier of a tensor load of the prologue's copies. -/
@[expose] def packetOf : Option Instr → Option (Nat × Nat)
  | some ⟨_, .cpTensor false false dst 0 (.reg 1949) _ mb 0 none .tile none⟩ => some (dst, mb)
  | _ => none

theorem of_packetOf {ins : Option Instr} {dst mb : Nat} (h : packetOf ins = some (dst, mb)) :
    ∃ guard coords, ins = some ⟨guard,
      .cpTensor false false dst 0 (.reg 1949) coords mb 0 none .tile⟩ := by
  unfold packetOf at h
  split at h <;> simp_all

private theorem packet_mb : ∀ (b : Fin 3) (j : Fin 4),
    (packetOf kernel.code[(Site.ptc b j).pc]?).map Prod.snd = some (613 + 2 * b.val) := by
  decide +kernel

theorem copy_instr (b : Fin 3) (j : Fin 4) :
    ∃ guard dst coords, kernel.code[(Site.ptc b j).pc]? = some ⟨guard,
      .cpTensor false false dst 0 (.reg 1949) coords (613+2*b.val) 0 none .tile⟩ := by
  have h := packet_mb b j
  rcases hp : packetOf kernel.code[(Site.ptc b j).pc]? with _ | ⟨dst, mb⟩ <;> rw [hp] at h
  · cases h
  · cases h
    obtain ⟨guard, coords, hc⟩ := of_packetOf hp
    exact ⟨guard, dst, coords, hc⟩

/-- Any issue fired at the four preload sites of a slot debits that slot by 8192 bytes. -/
theorem copy_shape {Q L m g w d t e o ins a sp} (hp : Pre Q L m)
    (ht : Ref.Prologue.AtD Q L g w d t) (b : Fin 3) (j : Fin 4) (hs : d.site = .ptc b j)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (he : e.kind = .tensorIssue a sp) : RowCert.Issue e (MbarRow.loc L g (Iface.kvReady b))
      8192 := by
  obtain ⟨guard,dst,cs,fetch⟩ := copy_instr b j
  rw [hs] at hc
  obtain rfl := Option.some.inj (hc.symm.trans fetch)
  obtain ⟨reg,bound,al⟩ := mbars_object hp ((atD_mbars ht).2.2 b j hs) (readyIndex b)
    (by simp [readyIndex]; omega)
  have ptr := atD_kvDesc ht
  obtain ⟨map,bar,desc,bind,_,spec,_⟩ := tensorLoadCopy_ok (Lib.fires_tensor_copy hf he)
  obtain ⟨decl,obj⟩ := Lib.tensor_map_param ptr map
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj (obj.symm.trans hp.paramKv))
  refine ⟨_,_,he,?_,?_⟩
  · rw [← ready_addr b]
    exact Except.ok.inj (bar.symm.trans (V5.Core.mbarLoc_b32 reg bound al))
  · rw [spec]
    have h := Option.some.inj (bind.symm.trans hp.mapKvBind)
    exact (congrArg (fun m : (o : Nat) × TensorDescriptor.Descriptor o =>
      TensorTransfer.bytes m.2) h).trans (by
      simp [TensorTransfer.bytes,mapKv,TensorTile.count,TensorTile.rows,TensorTile.rowsOf,
        TensorTile.step,TensorDescriptor.Format.bytes])

end PTX.Kernels.InklingRelDecode.Proof.Prologue

end
end

/-! ## Prologue.RefWords -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Prologue
open PTX.V5.Core (b32)
open PTX PTX.Proof Control

/-- Each request register is identified as soon as its read has occurred. -/
structure Known (Q : Params) (r : Nat) (d : D) : Prop where
  first : 34 < d.site.pc → d.first = b32 (Q.qStart r)
  last : 37 < d.site.pc → d.last = b32 (Q.qStart (r+1))
  seq : 41 < d.site.pc → d.seq = b32 (Q.seqK r)

theorem known_init (Q r) : Known Q r {} := by
  constructor <;> intro h <;> contradiction

theorem known_next {Q L g e d dn r} (known : Known Q r d)
    (hn : Control.next Q L g d e = some (some dn))
    (input : ∀ j, d.site = .ld j → ∀ a bs, e.kind = .rd a bs →
      rebuild 3 bs = .ok (b32 (requestWord Q r j))) : Known Q r dn := by
  by_cases load : ∃ j, d.site = .ld j
  · obtain ⟨j,site⟩ := load
    obtain ⟨s,f,l,v,w⟩ := d; cases site
    fin_cases j <;> simp only [Control.next] at hn <;> split at hn <;> try contradiction
    all_goals cases hn
    all_goals rename_i a bs h
    all_goals have rebuilt := input _ rfl a bs h
    all_goals rw [rebuilt]
    all_goals constructor
    all_goals first
      | exact fun _ => rfl
      | (intro bound; exact False.elim ((by decide : ¬37<37) bound))
      | (intro bound; exact False.elim ((by decide : ¬41<37) bound)) |
      (intro bound; exact False.elim ((by decide : ¬41<41) bound)) |
      exact fun _ => known.first (by dsimp only; decide) |
      exact fun _ => known.last (by dsimp only; decide)
  by_cases entry : d.site=.sMax
  · simp only [Control.next,entry,Option.some.injEq] at hn
    subst dn; constructor <;> intro h <;> change _ < 34 at h <;> omega
  have lower : 41 < d.site.pc := by
    have bound (s : Site) : (match s with | .sMax | .ld _ => True | _ => 41<s.pc) := by
      cases s <;> repeat' first | exact trivial | (rename_i j; revert j)
      all_goals decide +kernel
    have h := bound d.site
    cases eq : d.site <;> rw [eq] at h
    all_goals first | exact h | contradiction | exact (load ⟨_,eq⟩).elim
  have fixed : dn.first=d.first ∧ dn.last=d.last ∧ dn.seq=d.seq := by
    cases hs : d.site <;> simp only [Control.next,hs] at hn
    all_goals try exact (load ⟨_,hs⟩).elim
    all_goals repeat' split at hn
    all_goals first | contradiction | (cases hn; exact ⟨rfl,rfl,rfl⟩) | cases hn
  obtain ⟨f,l,v⟩ := fixed
  exact ⟨fun _ => f.trans (known.first (by omega)),fun _ => l.trans (known.last (by omega)),
    fun _ => v.trans (known.seq lower)⟩

end PTX.Kernels.InklingRelDecode.Proof.Prologue

end
end

/-! ## Prologue.RefGate -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Prologue
open _root_.PTX.Kernels.InklingRelDecode.Proof.Prologue.Control

@[expose] def Site.block : Site → Option (Fin 3)
  | .pb b _ | .arr b | .lb b _ | .psh b | .pel b _ | .ptc b _ => some b
  | _ => none

@[expose] def OpenBlock (d : D) (n : Nat) : Prop := ∀ b, d.site.block = some b → b.val<n

private theorem query_block (t d k) : (querySite t d k).block = none := by
  unfold querySite; split_ifs <;> rfl

private theorem later_blocks (d : D) (t n : Nat) (b : Fin 3) (j : Fin 4) (h : b.val<n) :
    ∀ b', (afterCopy d t n b j).block = some b' → b'.val<n := by
  intro b' eq
  fin_cases j <;> simp only [afterCopy] at eq
  all_goals repeat' split at eq
  all_goals first | (rw [query_block] at eq; contradiction) |
    (obtain rfl := Option.some.inj eq; first | exact h | (change _+1 < n; omega))

private theorem store_block (i j) : (Control.afterStore i j).block = none := by
  revert i j; decide +kernel

theorem gate_next {Q L g d dn e} (hn : Control.next Q L g d e = some (some dn))
    (ok : OpenBlock d (preload Q.splits ((L.ctaidOf (g/L.block)).get .x) d)) :
    OpenBlock dn (preload Q.splits ((L.ctaidOf (g/L.block)).get .x) dn) := by
  obtain ⟨s,f,l,v,w⟩ := d
  intro b' eq
  cases s <;> simp only [Control.next] at hn
  all_goals repeat' split at hn
  all_goals try contradiction
  all_goals cases hn
  all_goals dsimp only at eq
  all_goals first
    | contradiction
    | (rw [query_block] at eq; contradiction)
    | (unfold afterInit at eq; split at eq <;> contradiction)
    | (exact later_blocks _ _ _ _ _ (ok _ rfl) _ eq)
    | (unfold afterQuery at eq; split at eq <;> try contradiction
       split at eq <;> first | contradiction | (rw [query_block] at eq; contradiction))
    | (rw [store_block] at eq; contradiction)
    | (obtain rfl := Option.some.inj eq; apply ok; rfl)
    | (obtain rfl := Option.some.inj eq; change 0 < _; exact Nat.pos_of_ne_zero (by assumption))
    | (casesm* Site.pb _ _ = Site.pb _ _, Site.lb _ _ = Site.lb _ _
       obtain rfl := Option.some.inj eq; exact ok _ rfl)

end PTX.Kernels.InklingRelDecode.Proof.Prologue

end
end

/-! ## Prologue.CopyFoot -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Prologue
open PTX PTX.Proof Control Loader.Word32

private def dstReg (b : Fin 3) (j : Fin 4) :=
  ([[682,685,688,690],[702,705,708,710],[724,727,730,732]][b.val]!)[j.val]!

private theorem packet (b : Fin 3) (j : Fin 4) :
    ∃ guard coords, kernel.code[(Site.ptc b j).pc]?=some ⟨guard,
      .cpTensor false false (dstReg b j) 0 (.reg 1949) coords (613+2*b.val) 0 none .tile⟩ := by
  have h : ∀ (b : Fin 3) (j : Fin 4),
      packetOf kernel.code[(Site.ptc b j).pc]? = some (dstReg b j, 613 + 2 * b.val) := by
    decide +kernel
  exact of_packetOf (h b j)

private theorem word_eq (v : Value) : Ref.Prologue.word v = Lib.word v := by
  cases v <;> rfl

/-- The preload box of a copy from the two registers it reads: the descriptor pointer and the
destination word. -/
private theorem footprint_of {Q L m g t ins e o addr sp} {d : Control.D} (hp : Pre Q L m)
    (b : Fin 3) (j : Fin 4) (site : d.site=.ptc b j)
    (ptr : t.regs 1949=some (.ptr 64 true (.param (param "1")) 0))
    (reg : t.regs (dstReg b j) =
      some (.bits 32 (addi (copyBase L d.broadcast) (copyOffset b j : Int))))
    (hc : kernel.code[d.site.pc]?=some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (he : e.kind=.tensorIssue addr sp) :
    (⟨sp.outer,sp.descriptor⟩ : (n : Nat) × TensorDescriptor.Descriptor n) =
      ⟨1,mapKv Q.kvBase Q.slotStride Q.rows Q.kvClass⟩ ∧
    (∀ {x y z l}, TensorCopy.writeLoc sp x y z=some l →
      L.sharedBase≤l.addr ∧ l.addr<L.sharedBase+196608) ∧
    (∀ {x y z l}, TensorCopy.writeLoc sp x y z=some l →
      l.cta=g/L.block ∧ Iface.InSlot L b.val l.addr) ∧
    (∀ {x y z l}, TensorCopy.writeLoc sp x y z=some l →
      L.sharedBase+16384*((Lib.word d.broadcast).toNat%2)+Iface.preloadOff d.site.pc ≤ l.addr ∧
      l.addr<L.sharedBase+16384*((Lib.word d.broadcast).toNat%2)+Iface.preloadOff d.site.pc
        +8192) ∧
    sp.sharedBase = ⟨.shared,g/L.block,
      L.sharedBase+16384*((Lib.word d.broadcast).toNat%2)+Iface.preloadOff d.site.pc⟩ := by
  obtain ⟨guard,coords,get⟩ := packet b j
  have room : L.sharedBase+213340≤2^18 := hp.sharedRange
  rw [site] at hc
  obtain rfl := Option.some.inj (hc.symm.trans get)
  let dst := addi (copyBase L d.broadcast) (copyOffset b j : Int)
  have word : dst=BitVec.ofNat 64 dst.toNat := by simp
  change t.regs _=some (.bits 32 dst) at reg
  rw [word] at reg
  have range := copy_interval d.broadcast b j hp.sharedRange
  change L.sharedBase≤dst.toNat ∧ dst.toNat+8192≤L.sharedBase+196608 at range
  have issue := Lib.fires_tensor_copy hf he
  have loc := Except.ok.inj ((Lib.tensor_copy_box issue).1.symm.trans
    (V5.Core.sharedEffAddr_b32 (L := L) (g := g) (a := dst.toNat) (cluster := false) reg
      (by omega)))
  obtain ⟨map,_,_,bind,_,spec,_⟩ := tensorLoadCopy_ok issue
  obtain ⟨_,obj⟩ := Lib.tensor_map_param ptr map
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj (obj.symm.trans hp.paramKv))
  have descriptor : (⟨sp.outer,sp.descriptor⟩ : (n : Nat) × TensorDescriptor.Descriptor n) =
      ⟨1,mapKv Q.kvBase Q.slotStride Q.rows Q.kvClass⟩ := by
    rw [spec]
    exact Option.some.inj (bind.symm.trans hp.mapKvBind)
  have slot : (L.sharedBase+32768*b.val≤dst.toNat ∧
      dst.toNat+8192≤L.sharedBase+32768*(b.val+1)) ∨
      (L.sharedBase+98304+32768*b.val≤dst.toNat ∧
        dst.toNat+8192≤L.sharedBase+98304+32768*(b.val+1)) :=
    copy_slot_interval (L := L) d.broadcast b j room
  have value := copy_dest_value (L := L) d.broadcast b j room
  have off : copyOffset b j = Iface.preloadOff d.site.pc := by
    rw [site]; fin_cases b <;> fin_cases j <;> rfl
  refine ⟨descriptor,?_,?_,?_,?_⟩
  · intro x y z l byte
    obtain ⟨_,_,lo,hi⟩ := Lib.map_foot (Q := Q) descriptor byte
    rw [loc] at lo hi
    dsimp only at lo hi
    omega
  · intro x y z l byte
    obtain ⟨_,cta,lo,hi⟩ := Lib.map_foot (Q := Q) descriptor byte
    rw [loc] at lo hi cta
    dsimp only at lo hi cta
    refine ⟨cta,?_⟩
    unfold Iface.InSlot
    omega
  · intro x y z l byte
    obtain ⟨_,_,lo,hi⟩ := Lib.map_foot (Q := Q) descriptor byte
    rw [loc] at lo hi
    dsimp only at lo hi
    rw [value, off] at lo hi
    omega
  · rw [loc, value, off]


/-- All preload boxes fit inside the K/V ring for either broadcast half,
including when the recorded address and source coordinate data are arbitrary. -/
theorem preload_footprint {Q L m g w d t ins e o addr sp} (hp : Pre Q L m)
    (ht : Ref.Prologue.AtD Q L g w d t) (b : Fin 3) (j : Fin 4) (site : d.site=.ptc b j)
    (hc : kernel.code[d.site.pc]?=some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (he : e.kind=.tensorIssue addr sp) :
    (⟨sp.outer,sp.descriptor⟩ : (n : Nat) × TensorDescriptor.Descriptor n) =
      ⟨1,mapKv Q.kvBase Q.slotStride Q.rows Q.kvClass⟩ ∧
    (∀ {x y z l}, TensorCopy.writeLoc sp x y z=some l →
      L.sharedBase≤l.addr ∧ l.addr<L.sharedBase+196608) ∧
    (∀ {x y z l}, TensorCopy.writeLoc sp x y z=some l →
      l.cta=g/L.block ∧ Iface.InSlot L b.val l.addr) ∧
    (∀ {x y z l}, TensorCopy.writeLoc sp x y z=some l →
      L.sharedBase+16384*((Lib.word d.broadcast).toNat%2)+Iface.preloadOff d.site.pc ≤ l.addr ∧
      l.addr<L.sharedBase+16384*((Lib.word d.broadcast).toNat%2)+Iface.preloadOff d.site.pc
        +8192) ∧
    sp.sharedBase = ⟨.shared,g/L.block,
      L.sharedBase+16384*((Lib.word d.broadcast).toNat%2)+Iface.preloadOff d.site.pc⟩ := by
  have ptr : t.regs 1949=some (.ptr 64 true (.param (param "1")) 0) := atD_kvDesc ht
  have room : L.sharedBase+213340≤2^18 := hp.sharedRange
  have nat : t.regs (dstReg b j) =
      some (Ref.Prologue.u32 (Ref.Prologue.copyBaseN L d + Ref.Prologue.copyOff b j)) := by
    obtain ⟨_,_,_,_,_,_,_,regs⟩ := ht
    obtain ⟨s0,a0,b0,c0,e0,f0⟩ := d
    change s0 = _ at site
    subst site
    have h := regs.2.2
    rw [Ref.Prologue.rDst] at h
    fin_cases b <;> fin_cases j <;> exact h
  refine footprint_of hp b j site ptr ?_ hc hf he
  rw [nat]
  have v := copy_dest_value (L := L) d.broadcast b j room
  have ob := offset_bound b j
  simp only [Ref.Prologue.u32, PTX.V5.Core.b32, Option.some.injEq, Value.bits.injEq, true_and]
  apply BitVec.eq_of_toNat_eq
  rw [v, BitVec.toNat_ofNat]
  have hw : (Lib.word d.broadcast).toNat % 2 < 2 := Nat.mod_lt _ (by omega)
  have co : Ref.Prologue.copyOff b j = copyOffset b j := rfl
  simp only [Ref.Prologue.copyBaseN, word_eq, co]
  omega

end PTX.Kernels.InklingRelDecode.Proof.Prologue

end
end

/-! ## Prologue.ShapeMbar -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Prologue
open PTX PTX.Proof Control MbarRow

inductive Use (L : Launch) (g : Nat) (s : Site) (ev : Event) (l : Loc) : Prop where
  | init (j) (site : s = .init j) (addr : l = loc L g (initOffset j))
      (kd : ev.kind = .mbInit l 1)
  | arr (b) (site : s = .arr b) (addr : l = loc L g (Iface.kvReady b))
      (kd : RowCert.Arrive ev l 65536)
  | copy (b j) (site : s = .ptc b j) (addr : l = loc L g (Iface.kvReady b))
      (kd : RowCert.Issue ev l 8192)

private def isUse : Site → Bool
  | .init _ | .arr _ | .ptc _ _ => true
  | _ => false

private theorem only_uses (s : Site) :
    prologueSites.any (fun row => row.pc == s.pc) → isUse s := by
  cases s <;> repeat' first | exact id | decide | (rename_i j; revert j)

theorem use_of_fires {Q L m X g k l d w t e ins o} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k) = some e)
    (hm : RowCert.MbarOf e l) (ht : Ref.Prologue.AtD Q L g w d t) (pc : e.pc = d.site.pc)
    (hi : e.pc<574) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o) : Use L g d.site e l := by
  have lo := d.site.pc_range
  obtain ⟨r,mem,pos,_⟩ := RowCert.region_source prologue_sites hX he hm (by omega) hi
  have key := only_uses d.site (List.any_eq_true.mpr ⟨r,mem,beq_iff_eq.mpr (pos.trans pc)⟩)
  cases hs : d.site <;> rw [hs] at key <;> try contradiction
  case init j =>
    have kd := init_shape hp ht j hs hc hf
    have addr : l = loc L g (initOffset j) := by
      obtain ⟨_,k⟩ := e; cases kd; exact hm
    exact .init j rfl addr (addr ▸ kd)
  case arr b =>
    have kd := arrive_shape hp ht b hs hc hf
    have addr : l = loc L g (Iface.kvReady b) := by
      obtain ⟨_,k⟩ := e; change k=_ at kd; cases kd; exact hm
    exact .arr b rfl addr (addr ▸ kd)
  case ptc b j =>
    have type : ∃ a sp, e.kind = .tensorIssue a sp := by
      obtain ⟨guard,dst,coords,fetch⟩ := copy_instr b j
      rw [hs] at hc
      obtain rfl := Option.some.inj (hc.symm.trans fetch)
      cases o with
      | none =>
        have obj := RowCert.objectKind hm
        rcases V5.fires_none_ends hf with ⟨_, hk⟩ | hk <;>
          simp [hk, RowCert.ObjectKind] at obj
      | some _ =>
        obtain ⟨a,sp,eq,_,_⟩ := Lib.fires_tensor_issue hf
        exact ⟨a,sp,congrArg Event.kind eq⟩
    obtain ⟨a,sp,eq⟩ := type
    obtain ⟨_,_,kd,bar,bytes⟩ := copy_shape hp ht b j hs hc hf eq
    have addr : l = loc L g (Iface.kvReady b) := by
      obtain ⟨_,k⟩ := e; cases kd; exact (Eq.symm hm).trans bar
    exact .copy b j rfl addr ⟨_,_,kd,bar.trans addr.symm,bytes⟩

end PTX.Kernels.InklingRelDecode.Proof.Prologue

end
end

/-! ## Prologue.QueryLen -/

section

public section

/-! # Which query rows load

Once the two request words are read, the length register is the length of the request, and a row
group is on exactly when its row is a row of the tile and its token a valid token. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Prologue
open PTX PTX.Proof Loader.Word32 Control

/-- **The length register** after the request words are read. -/
theorem qlen_known {Q : Params} {L : Launch} {m : Mem0} (hp : Pre Q L m) {d : Control.D} {r : Nat}
    (hr : r < Q.b) (known : Known Q r d) (late : 37 < d.site.pc) : qlen d = W (Q.qLen r) := by
  have first := known.first (by omega)
  have last := known.last late
  have mono := hp.cuMono r hr
  have fine := Lib.qStart_mono hp (r := r + 1) (r' := Q.b) (by omega) le_rfl
  have := hp.cuEnd
  have := hp.nTokRange
  exact qlen_word first last mono (by omega)

/-- **A row group is on** exactly when it loads. -/
theorem queryOn_iff {Q : Params} {L : Launch} {m : Mem0} (hp : Pre Q L m) {d : Control.D}
    {tid gp r : Nat} (hr : r < Q.b) (hgp : gp < 4) (hq : qlen d = W (Q.qLen r)) :
    queryOn tid gp d = true ↔
      tid / 8 % 16 + 16 * gp < 60 ∧ (tid / 8 % 16 + 16 * gp) / 6 < Q.qLen r := by
  have tokle : qTok tid gp ≤ 10 := by unfold qTok qRow; omega
  have qle := hp.qLenLe r hr
  have eq : BitVec.ofNat 64 ((tid / 8 % 16 + 16 * gp) * 10923 / 65536) = W (qTok tid gp) := rfl
  unfold queryOn
  dsimp only
  rw [hq, eq, scmp_gt_W (by omega) (by omega)]
  simp [qTok_eq _ _ hgp]

end PTX.Kernels.InklingRelDecode.Proof.Prologue

end
end

/-! ## Prologue.ElectCount -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Prologue
open Prologue.Control

/-- Elections of the prologue before the site: twelve for the mbarrier initializations, then four
for each preloaded block, at `pel`. -/
@[expose] def electPosition (p : Nat) : Site → Nat
  | .sMax | .ld _ => 0
  | .el i => i.val
  | .init i => i.val+1
  | .fnc0 | .bar2 => 12
  | .pb b j => 12+4*b.val+(if j.val ≤ 1 then 0 else j.val-1)
  | .arr b | .lb b 0 | .psh b => 12+4*b.val
  | .lb b 1 => 12+4*b.val+2
  | .pel b j => 12+4*b.val+j.val
  | .ptc b j => 12+4*b.val+j.val+1
  | _ => 12+4*p

@[expose] def Site.isElect : Site → Bool
  | .el _ | .pel .. => true
  | _ => false

/-- A step from an election site is made on an election event. -/
theorem elect_kind {Q L g d dn ev} (move : Control.next Q L g d ev=some (some dn))
    (h : d.site.isElect=true) : ∃ mask inst lead, ev.kind=.elect mask inst lead := by
  obtain ⟨s,f,l,q,e,b⟩ := d
  cases s <;> simp only [Site.isElect, Bool.false_eq_true] at h <;>
    simp only [Control.next] at move <;> split at move <;> first | contradiction | exact ⟨_,_,_,‹_›⟩

/-- No other site of the prologue can record an election. -/
theorem canElect_off (s : Site) (h : s.isElect=false) : Lib.canElect s.pc=false := by
  cases s <;> first | (revert h; decide +kernel) |
    (rename_i j; revert j h; decide +kernel) | (rename_i b j; revert b j h; decide +kernel)

end PTX.Kernels.InklingRelDecode.Proof.Prologue

end
end

/-! ## Prologue.History -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Prologue
open PTX Control
open PTX.V5 (arrivesOn)
open PTX.V5.Domain (issuesTo)

@[expose] def wonAt (p lane : Nat) (e : Event) := e.pc == p && match e.kind with
  | .elect _ _ l => l == lane
  | _ => false

structure Counts where
  visits : Cnt
  vote : Nat → Nat
  arrivals : Fin 3 → Nat
  copies : Fin 3 → Nat
  bars : Nat → Nat

@[expose] def Counts.zero : Counts := ⟨fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0⟩

@[expose] def Counts.bump (L : Launch) (g : Nat) (c : Counts) (e : Event) : Counts :=
  let l := fun b => MbarRow.loc L g (Iface.kvReady b)
  ⟨Prologue.bump c.visits e,fun p => c.vote p+(wonAt p (laneOf L g) e).toNat,
   fun b => c.arrivals b+(arrivesOn (l b) e).toNat,
   fun b => c.copies b+(issuesTo (l b) e).toNat,fun id => c.bars id+(Execution.isBarId id e).toNat⟩

@[expose] def four (c : Cnt) (b : Fin 3) :=
  c (ptcPc b 0)+c (ptcPc b 1)+c (ptcPc b 2)+c (ptcPc b 3)

/-- The arrival and issue counts are charged to distinct instruction visits. The two startup
barriers have already fired on entry. -/
structure History (Q : Params) (L : Launch) (g : Nat) (d : D) (c : Counts) : Prop where
  visits : Ref d c.visits
  known : Known Q ((L.ctaidOf (g/L.block)).get .z) d
  block : OpenBlock d (preload Q.splits ((L.ctaidOf (g/L.block)).get .x) d)
  won : ∀ p, d.site.votePc = some p → 0<c.vote p
  arrive : ∀ b, c.arrivals b ≤ c.visits (arrPc b)
  copy : ∀ b, c.copies b ≤ four c.visits b
  bars : d.site.rank ≤ 4*179 → c.bars 0=2 ∧ c.bars 1=0

theorem history_init (Q L g) (bars : Nat → Nat) (h0 : bars 0=2) (h1 : bars 1=0) :
    History Q L g {} {Counts.zero with bars} := by
  refine ⟨initial_ref,known_init ..,?_,?_,fun _ => Nat.zero_le _,fun _ => Nat.zero_le _,
    fun _ => ⟨h0,h1⟩⟩ <;> intro _ h <;> cases h

/-- There are at most three preceding issues on the object of the current issue. -/
theorem History.copy_lt {Q L g d c} (h : History Q L g d c) (b j) (hs : d.site=.ptc b j) :
    c.copies b<4 := by
  have bounds : ∀ b j, 130≤ptcPc b j ∧ ptcPc b j≤315 := by decide +kernel
  have once (k : Fin 4) := h.visits.once (ptcPc b k) (bounds b k).1 (bounds b k).2
  have fresh := h.visits.fresh (ptcPc b j) (bounds b j).1 (bounds b j).2 (by rw [hs]; rfl)
  have charge := h.copy b
  unfold four at charge
  have := once 0
  have := once 1
  have := once 2
  have := once 3
  fin_cases j
  · change c.visits (ptcPc b 0)=0 at fresh; omega
  · change c.visits (ptcPc b 1)=0 at fresh; omega
  · change c.visits (ptcPc b 2)=0 at fresh; omega
  · change c.visits (ptcPc b 3)=0 at fresh; omega

end PTX.Kernels.InklingRelDecode.Proof.Prologue

end
end

/-! ## Prologue.BarrierCount -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Prologue
open Prologue.Control

/-- The two startup syncs are followed by one setup sync, then five
rendezvous per preloaded block. Query loads and elected lanes do not affect it. -/
@[expose] def preloadPosition (p : Nat) : Site → Nat
  | .sMax | .ld _ | .el _ | .init _ | .fnc0 | .bar2 => 2
  | .pb b j => 3+5*b.val+j.val
  | .arr b | .lb b 0 => 3+5*b.val+1
  | .psh b => 3+5*b.val+2
  | .lb b 1 => 3+5*b.val+3
  | .pel b j | .ptc b j => 3+5*b.val+2+j.val
  | _ => 3+5*p

@[expose] def preloadSync : Site → Bool
  | .pb .. | .bar2 => true
  | _ => false

/-- Shuffles of the prologue before the site: one per preloaded block, taken at `psh`. -/
@[expose] def shflPosition (p : Nat) : Site → Nat
  | .sMax | .ld _ | .el _ | .init _ | .fnc0 | .bar2 => 0
  | .pb b j => b.val+(if 2≤j.val then 1 else 0)
  | .arr b | .lb b 0 | .psh b => b.val
  | .lb b 1 | .pel b _ | .ptc b _ => b.val+1
  | _ => p

@[expose] def Site.isShuffle : Site → Bool
  | .psh _ => true
  | _ => false

/-- Rendezvous, shuffles and elections before the site. -/
@[expose] def prePosition (p : Nat) (s : Site) : Nat × Nat × Nat :=
  (preloadPosition p s,shflPosition p s,electPosition p s)

private theorem query_pos (t d k p) : prePosition p (querySite t d k)=(3+5*p,p,12+4*p) := by
  unfold querySite
  split_ifs <;> rfl

private theorem copy_pos {n p} (t d b j) (cap : min 3 n=p) (lt : b.val<n) :
    prePosition p (afterCopy d t n b j)=(3+5*b.val+2+j.val,b.val+1,12+4*b.val+j.val+1) := by
  fin_cases j
  all_goals try rfl
  fin_cases b <;> simp only [afterCopy] <;> split_ifs
  all_goals first | rfl | (rw [query_pos]; dsimp only at lt ⊢; simp only [Prod.mk.injEq]; omega)

private theorem query_advance (t d p j) : prePosition p (afterQuery d t j)=(3+5*p,p,12+4*p) := by
  unfold afterQuery
  split_ifs <;> first | rfl | exact query_pos ..

private theorem store_advance (i j p) :
    prePosition p (Control.afterStore i j)=(3+5*p,p,12+4*p) := by
  unfold Control.afterStore
  split_ifs <;> rfl

theorem preload_pair_next {Q L g d dn ev p} (move : Control.next Q L g d ev=some (some dn))
    (cap : 180≤d.site.pc → min 3 (preload Q.splits ((L.ctaidOf (g/L.block)).get .x) d)=p)
    (gate : OpenBlock d (preload Q.splits ((L.ctaidOf (g/L.block)).get .x) d)) :
    prePosition p dn.site=(preloadPosition p d.site+(preloadSync d.site).toNat,
      shflPosition p d.site+d.site.isShuffle.toNat,
      electPosition p d.site+d.site.isElect.toNat) := by
  obtain ⟨s,f,l,q,e,b⟩ := d
  cases s with
  | ld j =>
    fin_cases j <;> simp only [Control.next] at move <;> split at move <;> cases move <;> rfl
  | el j | init j =>
    simp only [Control.next] at move
    repeat' split at move
    all_goals cases move
    all_goals first | rfl | (unfold afterInit; split <;> first | rfl | (
      have := j.isLt
      simp [prePosition, preloadPosition, shflPosition, electPosition, preloadSync,
        Site.isShuffle, Site.isElect]
      omega))
  | bar2 =>
    simp only [Control.next] at move
    split at move <;> cases move
    · rw [query_pos]
      have value := cap (by change 180≤180; decide)
      simp_all [preloadPosition,preloadSync,shflPosition,Site.isShuffle,electPosition,Site.isElect]
      omega
    · rfl
  | pb b j => fin_cases j <;> simp only [Control.next] at move <;> repeat' split at move
              all_goals cases move
              all_goals rfl
  | lb b j => fin_cases j <;> cases move <;> rfl
  | pel b j | ptc b j =>
    have big : ∀ b j, 180≤pelPc b j ∧ 180≤ptcPc b j := by decide +kernel
    have bound := gate b rfl
    have known := cap (by first | exact (big b j).1 | exact (big b j).2)
    simp only [Control.next] at move
    repeat' split at move
    all_goals cases move
    all_goals first | rfl | exact copy_pos _ _ _ _ known bound
  | ldq j => cases move; exact query_advance ..
  | stq i j => cases move; exact store_advance ..
  | st9 j => fin_cases j <;> cases move <;> rfl
  | exit => cases move
  | _ => cases move; rfl

theorem preload_sync_next {Q L g d dn ev p} (move : Control.next Q L g d ev=some (some dn))
    (cap : 180≤d.site.pc → min 3 (preload Q.splits ((L.ctaidOf (g/L.block)).get .x) d)=p)
    (gate : OpenBlock d (preload Q.splits ((L.ctaidOf (g/L.block)).get .x) d)) :
    preloadPosition p dn.site=preloadPosition p d.site+(preloadSync d.site).toNat :=
  congrArg Prod.fst (preload_pair_next move cap gate)

theorem preload_shfl_next {Q L g d dn ev p} (move : Control.next Q L g d ev=some (some dn))
    (cap : 180≤d.site.pc → min 3 (preload Q.splits ((L.ctaidOf (g/L.block)).get .x) d)=p)
    (gate : OpenBlock d (preload Q.splits ((L.ctaidOf (g/L.block)).get .x) d)) :
    shflPosition p dn.site=shflPosition p d.site+d.site.isShuffle.toNat :=
  congrArg (·.2.1) (preload_pair_next move cap gate)

theorem elect_next {Q L g d dn ev p} (move : Control.next Q L g d ev=some (some dn))
    (cap : 180≤d.site.pc → min 3 (preload Q.splits ((L.ctaidOf (g/L.block)).get .x) d)=p)
    (gate : OpenBlock d (preload Q.splits ((L.ctaidOf (g/L.block)).get .x) d)) :
    electPosition p dn.site=electPosition p d.site+d.site.isElect.toNat :=
  congrArg (·.2.2) (preload_pair_next move cap gate)

end PTX.Kernels.InklingRelDecode.Proof.Prologue

end
end

/-! ## Prologue.HistoryNext -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Prologue
open PTX PTX.Proof Control MbarRow
open PTX.V5 (arrivesOn)
open PTX.V5.Domain (issuesTo)

private theorem slot_inj {L g i j} (h : loc L g (Iface.kvReady i) = loc L g (Iface.kvReady j)) :
    i=j := by
  have a := congrArg Loc.addr h
  change L.sharedBase+(213216+8*i.val)=L.sharedBase+(213216+8*j.val) at a
  apply Fin.ext; omega

private theorem source_arr {L g e s b} (use : Use L g s e (loc L g (Iface.kvReady b)))
    (h : V5.arrivesOn (loc L g (Iface.kvReady b)) e = true) : s = .arr b := by
  obtain ⟨pc,k⟩ := e
  cases use with
  | init _ _ _ kd => cases kd; contradiction
  | arr _ site addr _ => rw [slot_inj addr]; exact site
  | copy _ _ _ _ kd =>
    obtain ⟨_,_,kd,_,_⟩ := kd; cases kd; contradiction

private theorem source_copy {L g e s b} (use : Use L g s e (loc L g (Iface.kvReady b)))
    (h : issuesTo (loc L g (Iface.kvReady b)) e = true) : ∃ j, s = .ptc b j := by
  obtain ⟨pc,k⟩ := e
  cases use with
  | init _ _ _ kd => cases kd; contradiction
  | arr _ _ _ kd => change k=_ at kd; cases kd; contradiction
  | copy _ j site addr _ => exact ⟨j,slot_inj addr ▸ site⟩

private theorem four_add (c : Cnt) (e : Event) (b : Fin 3) :
    four (bump c e) b = four c b + (e.pc == ptcPc b 0).toNat + (e.pc == ptcPc b 1).toNat +
      (e.pc == ptcPc b 2).toNat + (e.pc == ptcPc b 3).toNat := by unfold four bump; omega

private theorem early_no_bar {d : D} {t ins e o L g} (pc : d.site.rank < 4*179)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    ∀ i, Execution.isBarId i e = false := by
  have lo := d.site.pc_range.1
  unfold Site.rank at pc
  have checked : (kernel.code.zipIdx.all fun (ins,p) =>
      !(27≤p && p<179) || !Lib.barOp ins.op) = true := by decide +kernel
  have test := List.all_eq_true.mp checked (ins,d.site.pc) (List.mem_zipIdx_iff_getElem?.mpr hc)
  have upper : d.site.pc<179 := by omega
  simp [lo,upper] at test
  intro i
  obtain ⟨p,k⟩ := e
  cases k <;> try rfl
  exact False.elim (by have h := Lib.fires_bar_op hf rfl; simp_all)

theorem history_next {Q L g w d dn e c m X k t ins o}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get (g,k)=some e) (ht : Ref.Prologue.AtD Q L g w d t)
    (hc : kernel.code[d.site.pc]?=some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (pc : e.pc=d.site.pc) (hi : e.pc<574)
    (hist : History Q L g d c) (hn : Control.next Q L g d e = some (some dn)) :
    History Q L g dn (c.bump L g e) := by
  have use := fun {l} => use_of_fires hp hX he (l := l) (ht := ht) (pc := pc) (hi := hi)
    (hc := hc) (hf := hf)
  refine ⟨ref_next hist.visits pc hn,known_next hist.known hn ?_,gate_next hn hist.block,
    ?_,?_,?_,?_⟩
  · intro j site a bs kd
    obtain ⟨p,ek⟩ := e; cases kd; cases pc
    exact request_value hp hX (V5.Frame.lt_of_get hX he) j site ht hc he hf
  · intro p eq
    obtain ⟨whereAt,m,i,kd⟩ := elect_before hn pc eq
    change 0<c.vote p+(wonAt p (laneOf L g) e).toNat
    simp [wonAt,whereAt,kd]
  · intro b
    let l := loc L g (Iface.kvReady b)
    change c.arrivals b+(V5.arrivesOn l e).toNat ≤ c.visits (arrPc b)+(e.pc==arrPc b).toNat
    have bound := hist.arrive b
    cases h : V5.arrivesOn l e
    · simp; omega
    · have obj : RowCert.MbarOf e l := by
        obtain ⟨_,k⟩ := e; cases k <;> try contradiction
        exact (of_decide_eq_true h).symm
      have site := source_arr (use obj) h
      have pos : e.pc=arrPc b := pc.trans (congrArg Site.pc site)
      simp [pos,bound]
  · intro b
    let l := loc L g (Iface.kvReady b)
    change c.copies b+(issuesTo l e).toNat ≤ four (bump c.visits e) b
    rw [four_add]
    have bound := hist.copy b
    cases h : issuesTo l e
    · simp; omega
    · have obj : RowCert.MbarOf e l := by
        obtain ⟨_,k⟩ := e; cases k <;> try contradiction
        rename_i _ sp
        exact (of_decide_eq_true h : sp.mbar=l)
      obtain ⟨j,site⟩ := source_copy (use obj) h
      have pos : e.pc=ptcPc b j := pc.trans (congrArg Site.pc site)
      have tick : ∀ b j, 1 ≤ ((ptcPc b j == ptcPc b 0).toNat +
          (ptcPc b j == ptcPc b 1).toNat + (ptcPc b j == ptcPc b 2).toNat +
          (ptcPc b j == ptcPc b 3).toNat) := by decide +kernel
      rw [pos]; have := tick b j; change c.copies b+1 ≤ _; omega
  · intro hi
    have lt := rank_next hn
    have no := early_no_bar (by omega : d.site.rank < 4*179) hc hf
    obtain ⟨h0,h1⟩ := hist.bars (by omega)
    simp [Counts.bump,no,h0,h1]

end PTX.Kernels.InklingRelDecode.Proof.Prologue

end
end
