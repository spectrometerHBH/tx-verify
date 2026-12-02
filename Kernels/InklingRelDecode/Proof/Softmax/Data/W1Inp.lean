-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Ref.Softmax
public import Kernels.InklingRelDecode.Proof.Softmax.Sites
public import Kernels.InklingRelDecode.Proof.Lib.TcOperands
public import Kernels.InklingRelDecode.Proof.Lib.Frame5
public import Kernels.InklingRelDecode.Proof.Common.BarPhasedW
public import Kernels.InklingRelDecode.Proof.Common.Staged.Early
public import Kernels.InklingRelDecode.Proof.Lib.RescaleSkip
public import Kernels.InklingRelDecode.Proof.Softmax.RescaleChoice
public import Lemmas.V5.Core.Exec
public import Kernels.InklingRelDecode.Proof.Lib.FloatKinds
public import Lemmas.V5.Step.OutRun
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals
public import Kernels.InklingRelDecode.Proof.Lib.Word32
public import Kernels.InklingRelDecode.Proof.Iface.Objects
import Mathlib.Tactic.IntervalCases
public import Kernels.InklingRelDecode.Proof.Softmax.Data.WindowValues

/-! ## Softmax.InvNext -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Control
open PTX

private theorem to_pre {e t d i v j} (hi : Inv e t d) (zero : i=0) (on : preEnabled e t) :
    Inv e t ⟨.pre j,i,v⟩ := by
  subst i
  exact ⟨hi.entry,hi.thread,Nat.zero_le _,fun _ => rfl,fun _ _ => ⟨rfl,on⟩,
    fun _ => nofun,nofun,fun _ _ _ h => (h j rfl).elim⟩

private theorem to_loop {e t d i v s} (hi : Inv e t d) (lt : i<e.limit)
    (normal : Ref.Softmax.SiteBody s ∨ (∃ j, s=.nxt j ∧ nextEnabled e t i) ∨
      (s=.arrive ∧ t%128=0)) :
    Inv e t ⟨s,i,v⟩ := by
  rcases normal with hs|⟨j,rfl,on⟩|⟨rfl,lead⟩
  · refine ⟨hi.entry,hi.thread,lt.le,?_,?_,?_,?_,fun _ _ _ _ => lt⟩
    · rintro (rfl|rfl) <;> cases hs
    · rintro _ rfl; cases hs
    · rintro _ rfl; cases hs
    · rintro rfl; cases hs
  · exact ⟨hi.entry,hi.thread,lt.le,(by rintro (h|h) <;> cases h),
      fun _ => nofun,fun _ _ => on,nofun,fun _ _ _ _ => lt⟩
  · exact ⟨hi.entry,hi.thread,lt.le,(by rintro (h|h) <;> cases h),
      fun _ => nofun,fun _ => nofun,fun _ => lead,fun _ _ _ _ => lt⟩

theorem inv_next {e L g d dn ev} (hi : Inv e (g%L.block) d)
    (move : next e L g d ev=some (some dn)) : Inv e (g%L.block) dn := by
  obtain ⟨s,i,v⟩ := d
  cases s
  case setMaxReg =>
    cases move
    exact ⟨hi.entry,hi.thread,hi.bound,fun _ => hi.init (.inl rfl),fun _ => nofun,
      fun _ => nofun,nofun,fun _ _ h _ => (h rfl).elim⟩
  case bar0 =>
    simp only [next] at move
    split at move <;> cases move
    · exact to_pre hi (hi.init (.inr rfl)) (by assumption)
    · exact Ref.Softmax.inv_loopSite hi.entry hi.thread hi.bound
  case pre j =>
    simp only [next] at move
    split at move <;> cases move
    · exact to_pre hi (hi.pre _ rfl).1 (hi.pre _ rfl).2
    · exact Ref.Softmax.inv_loopSite hi.entry hi.thread hi.bound
  case epilogue => cases move
  all_goals have lt := hi.loop nofun nofun nofun (fun _ => nofun)
  all_goals simp only [next] at move
  all_goals repeat' split at move
  all_goals cases move
  all_goals first | exact Ref.Softmax.inv_body hi rfl rfl | exact to_loop hi lt (.inl rfl) |
    exact to_loop hi lt (.inr (.inl ⟨_,rfl,hi.nxt _ rfl⟩)) |
    exact to_loop hi lt (.inr (.inr ⟨rfl,by assumption⟩)) |
    exact Ref.Softmax.inv_loopSite hi.entry hi.thread (Nat.succ_le_of_lt lt)

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Control

end
end

/-! ## Softmax.BarrierCount -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Softmax
open _root_.PTX.Kernels.InklingRelDecode.Proof.Softmax.Control

/-- Count the four fixed rendezvous, independently of the optional O rescale
at 2326. The first iteration omits 2241 and 2251. -/
@[expose] def fixedSync (pc : Nat) := pc==2241 || pc==2251 || pc==999 || pc==1012

/-- Twice-offset count of fixed rendezvous since the Softmax handoff. The
offset provides the two omitted barriers of the first iteration. -/
@[expose] def syncPosition (s : Site) (i : Nat) : Nat :=
  match s with
  | .waitO | .bar22 => 0
  | .shfl7 | .shfl8 | .shfl9 | .shfl10 | .store10 | .bar23 => 1
  | .ldL | .shfl11 | .shfl12 | .ldO | .waitLdO | .bar24 | .stO | .waitStO | .bar20 => 2
  | .tmemSt | .tmemWait | .bar21 => 3
  | .arrive => 4
  | _ => if i=0 then 2 else 0

@[expose] def fixedCount (d : D) := 4*d.i+syncPosition d.site d.i

private theorem loop_pos (e t i) : syncPosition (loopSite e t i) i=(if i=0 then 2 else 0) := by
  unfold loopSite
  split <;> first | rfl | (split <;> rfl)

private theorem fixed_sites (s : Site) : fixedSync s.pc =
    (match s with | .bar20 | .bar21 | .bar22 | .bar23 => true | _ => false) := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

theorem fixed_next {ent L g d ev dn} (step : Control.next ent L g d ev=some (some dn)) :
    fixedCount dn = fixedCount d + (fixedSync d.site.pc).toNat := by
  rw [fixed_sites]
  obtain ⟨s,i,v⟩ := d
  cases s <;> simp only [Control.next,advance] at step
  all_goals repeat' split at step
  all_goals cases step
  all_goals simp only [fixedCount]
  all_goals try rw [loop_pos]
  all_goals simp only [syncPosition,Bool.toNat_true,Bool.toNat_false,
    Nat.add_zero,Nat.add_one_ne_zero,ite_false]
  all_goals first | rfl | omega | (split <;> omega)

end PTX.Kernels.InklingRelDecode.Proof.Softmax

end
end

/-! ## Softmax.TcCount -/

section

public section

/-! # The `tcgen05` data events of the Softmax loop

A loop round makes four of them (`tcgen05.ld` of S and its wait, `tcgen05.st` of P and its wait)
and, when the O rescale is taken, four more (`tcgen05.ld` of O and its wait, `tcgen05.st` of O and
its wait). `softCount s i R P` is the number of events at the data position `P` before a thread at
site `s` of round `i`, when `R` visits of the optional rendezvous (pc 2326) have been counted:
the rescale's four are counted by `R`, the first two before the visit and the last two after it. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax
open _root_.PTX.Kernels.InklingRelDecode.Proof.Softmax.Control

/-- The sites after the S load in a round. -/
@[expose] def afterLdS : Site → Bool
  | .waitLd | .shfl5 | .shfl6 | .waitO | .bar22 | .shfl7 | .shfl8 | .shfl9 | .shfl10 | .store10
  | .bar23 | .ldL | .shfl11 | .shfl12 | .ldO | .waitLdO | .bar24 | .stO | .waitStO | .bar20
  | .tmemSt | .tmemWait | .bar21 | .arrive => true
  | _ => false

/-- The sites after the wait for the S load in a round. -/
@[expose] def afterWaitLd : Site → Bool
  | .waitLd => false
  | s => afterLdS s

@[expose] def afterTmemSt : Site → Bool
  | .tmemWait | .bar21 | .arrive => true
  | _ => false

@[expose] def afterTmemWait : Site → Bool
  | .bar21 | .arrive => true
  | _ => false

/-- The number of events at the data position `P` before site `s` of round `i`. -/
@[expose] def softCount (s : Site) (i R P : Nat) : Nat :=
  if P = 1265 then i + (afterLdS s).toNat
  else if P = 1298 then i + (afterWaitLd s).toNat
  else if P = 2260 then R + (decide (s = .waitLdO ∨ s = .bar24)).toNat
  else if P = 2261 then R + (decide (s = .bar24)).toNat
  else if P = 2328 then R - (decide (s = .stO)).toNat
  else if P = 2329 then R - (decide (s = .stO ∨ s = .waitStO)).toNat
  else if P = 1009 then i + (afterTmemSt s).toNat
  else if P = 1010 then i + (afterTmemWait s).toNat
  else 0

/-- After the optional rendezvous the visit is counted. -/
@[expose] def visited : Site → Bool
  | .stO | .waitStO => true
  | _ => false

private theorem loop_afterLdS (e t i) : afterLdS (loopSite e t i) = false := by
  unfold loopSite; split <;> first | rfl | (split <;> rfl)

private theorem loop_afterWaitLd (e t i) : afterWaitLd (loopSite e t i) = false := by
  unfold loopSite; split <;> first | rfl | (split <;> rfl)

private theorem loop_afterTmemSt (e t i) : afterTmemSt (loopSite e t i) = false := by
  unfold loopSite; split <;> first | rfl | (split <;> rfl)

private theorem loop_afterTmemWait (e t i) : afterTmemWait (loopSite e t i) = false := by
  unfold loopSite; split <;> first | rfl | (split <;> rfl)

private theorem loop_visited (e t i) : visited (loopSite e t i) = false := by
  unfold loopSite; split <;> first | rfl | (split <;> rfl)

private theorem loop_stO (e t i) : (loopSite e t i = .stO) = False := by
  unfold loopSite; split <;> first | (simp; done) | (split <;> simp)

private theorem loop_waitStO (e t i) : (loopSite e t i = .waitStO) = False := by
  unfold loopSite; split <;> first | (simp; done) | (split <;> simp)

private theorem loop_waitLdO (e t i) : (loopSite e t i = .waitLdO) = False := by
  unfold loopSite; split <;> first | (simp; done) | (split <;> simp)

private theorem loop_bar24 (e t i) : (loopSite e t i = .bar24) = False := by
  unfold loopSite; split <;> first | (simp; done) | (split <;> simp)

theorem count_next {ent L g d ev dn} (R P : Nat) (hP : P ∈ Lib.dataPcs)
    (live : visited d.site = true → 1 ≤ R)
    (step : Control.next ent L g d ev = some (some dn)) :
    softCount dn.site dn.i (R + (d.site.pc == 2326).toNat) P =
      softCount d.site d.i R P + (d.site.pc == P).toNat ∧
    (visited dn.site = true → 1 ≤ R + (d.site.pc == 2326).toNat) := by
  obtain ⟨s,i,v⟩ := d
  simp only [Lib.dataPcs,List.mem_cons,List.not_mem_nil,or_false] at hP
  cases s <;> simp only [Control.next,advance] at step
  all_goals repeat' split at step
  all_goals cases step
  all_goals simp only [softCount] at live ⊢
  all_goals try simp only [loop_afterLdS,loop_afterWaitLd,loop_afterTmemSt,loop_afterTmemWait,
    loop_visited,loop_stO,loop_waitStO,loop_waitLdO,loop_bar24] at live ⊢
  all_goals try simp only [afterLdS,afterWaitLd,afterTmemSt,afterTmemWait,visited,Site.pc]
    at live ⊢
  all_goals rcases hP with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp (config := {decide := true}) at live ⊢
  all_goals try (simp only [Bool.toNat, beq_iff_eq, Bool.cond_eq_ite] at live ⊢
                 split_ifs <;> omega)
  all_goals omega

end PTX.Kernels.InklingRelDecode.Proof.Softmax

end
end

/-! ## Softmax.HeldNext -/

section

public section

/-! # The broadcast word of a Softmax thread

The warp broadcast at pc 1261 is received at the site `shfl4` and held while the round runs, from
the S load on (`Softmax.held`). A step either receives it, or keeps it with the round. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax
open _root_.PTX.Kernels.InklingRelDecode.Proof.Softmax.Control

/-- The sites that hold the round's broadcast word: the S load and the sites after it. -/
@[expose] def held : Site → Bool
  | .ldS => true
  | s => afterLdS s

private theorem loop_held (e t i) : held (loopSite e t i) = false := by
  unfold loopSite; split <;> first | rfl | (split <;> rfl)

set_option maxRecDepth 10000 in
/-- A step into a site that holds the word receives the broadcast, or comes from a site that
holds it in the same round. -/
theorem held_next {ent L g d ev dn} (step : Control.next ent L g d ev = some (some dn))
    (hd : held dn.site = true) :
    (d.site = .shfl4 ∧ dn.i = d.i ∧ ∃ m a b c ok, ev.kind = .shfl m a b c dn.held.base ok) ∨
    (held d.site = true ∧ dn.i = d.i ∧ dn.held.base = d.held.base) := by
  obtain ⟨s,i,v⟩ := d
  cases s <;> simp only [Control.next,advance] at step
  all_goals repeat' split at step
  all_goals cases step
  all_goals first
    | (simp only [loop_held] at hd; cases hd; done)
    | (simp only [held,afterLdS] at hd ⊢; try (simp; done))
  exact Or.inl ⟨trivial,trivial,_,_,_,_,_,by assumption⟩

end PTX.Kernels.InklingRelDecode.Proof.Softmax

end
end

/-! ## Softmax.Operand -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX PTX.Proof Control

/-- A butterfly shuffle of the softmax is a `bfly` shuffle with its offset and clamp 31. -/
theorem operand_shape {Q L m X g k ev mode a b c recv ok w ent d cnt dst src pc bv}
    {n : Int}
    (hX : Consistent L kernel Assumptions.all m X) (hp : Pre Q L m) (get : X.get (g,k)=some ev)
    (kind : ev.kind=.shfl mode a b c recv ok) (hpc : d.site.pc=pc)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some (softState w ent d cnt)))
    (code : kernel.code[pc]?=some ⟨none,.warp ⟨.shfl .bfly,some (.int .b 32),[some dst],
      [.reg src,.imm n,.imm 31],some (.imm (-1))⟩⟩)
    (one : ∀ t : TState, ∃ m, readBits L g t 32 (.imm n)=.ok m ∧ m.toNat=bv) :
    mode=.bfly ∧ b=bv ∧ c=31 := by
  subst hpc
  obtain ⟨t,ins,o,-,-,hc,fire⟩ := thread_fired hp hX get hs
    (fun _ h => by rw [kind] at h; cases h)
  change kernel.code[d.site.pc]?=some ins at hc
  change Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) _ o at fire
  obtain rfl := Option.some.inj (hc.symm.trans code)
  obtain ⟨m,one,tn⟩ := one t
  obtain ⟨-,mode,bval,cval⟩ := Lib.shfl_operand (n := n) one tn fire kind
  exact ⟨mode,bval,cval⟩

/-- The operand of a butterfly shuffle is the word its site carries: the minimum of the previous
shuffle's words after a reduction shuffle, the scratch word at the first decision shuffle. -/
theorem operand {Q L m X g k ev mode a b c recv ok w ent d cnt dst src pc bv}
    {n : Int}
    (hX : Consistent L kernel Assumptions.all m X) (hp : Pre Q L m) (get : X.get (g,k)=some ev)
    (kind : ev.kind=.shfl mode a b c recv ok) (hpc : d.site.pc=pc)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some (softState w ent d cnt)))
    (code : kernel.code[pc]?=some ⟨none,.warp ⟨.shfl .bfly,some (.int .b 32),[some dst],
      [.reg src,.imm n,.imm 31],some (.imm (-1))⟩⟩)
    (one : ∀ t : TState, ∃ m, readBits L g t 32 (.imm n)=.ok m ∧ m.toNat=bv) :
    ((d.site = .shfl8 ∨ d.site = .shfl9 ∨ d.site = .shfl10 ∨ d.site = .store10 ∨
        d.site = .shfl12) → Data.minReg d.site = src →
      a = Lib.minWord d.held.word d.held.peer) ∧
    (d.site = .shfl11 → src = 1542 → a = d.held.word) ∧ mode=.bfly ∧ b=bv ∧ c=31 := by
  subst hpc
  have hu : ∀ f, ev.kind ≠ .ub f := fun _ h => by rw [kind] at h; cases h
  obtain ⟨y,t,ins,o,rfl,ht,hc,fire⟩ := Data.softmax_fired5 hp hX get hs hu
  obtain rfl := Option.some.inj (hc.symm.trans code)
  obtain ⟨m,one,tn⟩ := one t
  obtain ⟨same,mode,bval,cval⟩ := Lib.shfl_operand (n := n) one tn fire kind
  have tpc : t.pc = y.c.site.pc := by
    obtain ⟨⟨_, _, _, ⟨ha, _⟩, _⟩, -⟩ := ht
    exact (Ref.Softmax.atD_pc ha).trans (Data.site_pc_eq _)
  have hst := Data.run_stop_at tpc (softVal_plain ht).2.2 code rfl rfl fire hu
  refine ⟨fun hsite hsrc => ?_, fun hsite hsrc => ?_, mode, bval, cval⟩
  · have h := Data.held_min5 ht hst hsite
    rw [hsrc] at h
    exact Option.some.inj (same.symm.trans h)
  · have h := Data.held_word5 ht hst hsite
    rw [← hsrc] at h
    exact Option.some.inj (same.symm.trans h)

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end
end

/-! ## Softmax.Data.W1Inp -/

section

public section

/-! # What the first window reads, from the words of the value state

A value state is *typed* (`VTyp`) when the bias words it holds are `bf16` payloads or the default
zero and the scores the load returned are numbers. Then at the wait of the score load the facts the
first window reads (`w1V`) are numbers: the packs have `bf16` halves, the pairs of scores are pairs
of numbers, and register 1960 is the pair of `1 / scale` (`W1In`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open RegisterFacts (lookupD)
open PTX.V5.Core (b32)
open PTX PTX.Proof Control PTX.Assumption

noncomputable section

/-- A bias word: a `bf16` payload, or the 16-bit zero of a block with no bias. -/
@[expose] def Bw (x : Value) : Prop := (∃ r : ℝ, x = .float .bf16 r) ∨ x = dflt

/-- **A typed value state**: its bias words are `Bw`, its scores numbers. -/
structure VTyp (v : Vals) : Prop where
  cur : ∀ j, Bw (v.cur j)
  ld : ∀ j, Bw (v.ld j)
  s : ∀ x ∈ v.s, SK.fl.Has x

theorem bw_bf16 {x : Value} (h : Bw x) : Bf16 x := by
  rcases h with ⟨r, rfl⟩ | rfl
  · exact ⟨r, by simp [readEReal, pure, Except.pure]⟩
  · have hz := classify_bits (fmt := .bf16) (n := 0) (x := .zero false) (by decide) (by decide)
    change classify .bf16 (.bits 16 (BitVec.ofNat 64 0)) = .ok (.zero false) at hz
    exact ⟨0, by
      change readEReal.ofDatum (classify .bf16 (.bits 16 (BitVec.ofNat 64 0))) = _
      rw [hz]; rfl⟩

theorem bw_bytes {x : Value} (h : Bw x) : x.bytes = 2 := by
  rcases h with ⟨r, rfl⟩ | rfl <;> rfl

/-- **The pack of two bias words splits back into them.** -/
theorem packV_split {x y : Value} (hx : Bw x) (hy : Bw y) : splitValue 32 (packV x y) = (x, y) := by
  have e : packV x y = joinValue x y := by
    simp [packV, pack32E, bw_bytes hx, bw_bytes hy, Ref.Vals.okVal]
  rw [e]
  rcases hx with ⟨r, rfl⟩ | rfl <;> rcases hy with ⟨s, rfl⟩ | rfl
  · rfl
  · rfl
  · rfl
  · decide

theorem packV_bf16 {x y : Value} (hx : Bw x) (hy : Bw y) : Bf16Pair (packV x y) := by
  unfold Bf16Pair
  rw [packV_split hx hy]
  exact ⟨bw_bf16 hx, bw_bf16 hy⟩

theorem getD_has {P : Value → Prop} {l : List Value} {d : Value} (h : ∀ x ∈ l, P x) (hd : P d)
    (i : Nat) : P (l.getD i d) := by
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    exact hd

theorem lookup_of_mem {F : List (Nat × Value)} {r : Nat} {v : Value}
    (hn : (F.map Prod.fst).count r = 1) (h : (r, v) ∈ F) : F.lookup r = some v := by
  induction F with
  | nil => simp at h
  | cons p F ih =>
    by_cases hr : p.1 = r
    · have h0 : (F.map Prod.fst).count r = 0 := by
        rw [List.map_cons, List.count_cons] at hn; simp [hr] at hn; omega
      rcases List.mem_cons.mp h with h | h'
      · subst h; simp [List.lookup]
      · have hm : r ∈ F.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) h'
        exact absurd (List.count_pos_iff.mpr hm) (by omega)
    · have hb : (r == p.1) = false := beq_false_of_ne (fun h => hr h.symm)
      have hn' : (F.map Prod.fst).count r = 1 := by
        rw [List.map_cons, List.count_cons, show (p.1 == r) = false by simpa using hr] at hn
        simpa using hn
      rcases List.mem_cons.mp h with h | h'
      · exact absurd (congrArg Prod.fst h).symm hr
      · simp only [List.lookup, hb]
        exact ih hn' h'

theorem lookupD_mem {F : List (Nat × Value)} {r : Nat} {v : Value}
    (hn : (F.map Prod.fst).count r = 1) (h : (r, v) ∈ F) : lookupD F r = v := by
  simp [lookupD, lookup_of_mem hn h]

variable {e : Entry} {L : Launch} {g : Nat}

theorem kBase_once : (List.range' 1916 32 ++ List.range' 2447 32 ++ [1960]).all
    (fun r => kBase.count r == 1) = true := by decide +kernel

/-- The facts of the wait of the score load, as a state of it. -/
abbrev atWait (d : D) : D := ⟨{d.c with site := .waitLd}, d.v⟩

theorem base_once (d : D) {r : Nat} (h : r ∈ List.range' 1916 32 ++ List.range' 2447 32 ++ [1960]) :
    ((baseF e L g (atWait d)).map Prod.fst).count r = 1 := by
  rw [w1_keys (e := e) (L := L) (g := g) (d := atWait d) rfl]
  simpa using List.all_eq_true.mp kBase_once r h

theorem pack_mem (d : D) {r : Nat} (h1 : 1916 ≤ r) (h2 : r < 1948) :
    (r, packV (d.v.cur (2 * (r - 1916))) (d.v.cur (2 * (r - 1916) + 1))) ∈
      baseF e L g (atWait d) := by
  have : r = 1916 + (r - 1916) := by omega
  have hm : (r, packV (d.v.cur (2 * (r - 1916))) (d.v.cur (2 * (r - 1916) + 1))) ∈
      packF d.v.cur := by
    simp only [packF, List.mem_map, List.mem_range]
    exact ⟨r - 1916, by omega, by rw [← this]⟩
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_append_left _ (show _ ∈ packF d.v.cur from hm)))))

theorem score_mem (d : D) {r : Nat} (h1 : 2447 ≤ r) (h2 : r < 2479) :
    (r, joinValue (d.v.s.getD (2 * (r - 2447)) (b32 0)) (d.v.s.getD (2 * (r - 2447) + 1) (b32 0))) ∈
      baseF e L g (atWait d) := by
  have : r = 2447 + (r - 2447) := by omega
  have hm : (r, joinValue (d.v.s.getD (2 * (r - 2447)) (b32 0))
      (d.v.s.getD (2 * (r - 2447) + 1) (b32 0))) ∈ pF (atWait d) := by
    simp only [pF, spF, ite_true, List.mem_map, List.mem_range]
    exact ⟨r - 2447, by omega, by rw [← this]⟩
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_left _ hm)))

theorem step_mem (d : D) :
    (1960, derV e L g 1960) ∈ baseF e L g (atWait d) := by
  have hm : (1960, derV e L g 1960) ∈ derF e L g (atWait d).c.site := by
    simp only [derF, RegisterFacts.factsFrom, keysC, List.mem_map, List.mem_append]
    exact ⟨1960, by simp, rfl⟩
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hm))

/-- **The facts the first window reads are numbers**, for a typed value state. -/
theorem w1_in {Q : Params} {m : Mem0} (hp : Pre Q L m) {d : D} (hv : VTyp d.v) :
    W1In (w1V e L g d) := by
  refine ⟨fun r h1 h2 => ?_, fun r h1 h2 => ?_, ?_⟩
  · rw [w1V, lookupD_mem (base_once (canon d) (by simp; omega)) (pack_mem (canon d) h1 h2)]
    exact packV_bf16 (hv.cur _) (hv.cur _)
  · rw [w1V, lookupD_mem (base_once (canon d) (by simp; omega)) (score_mem (canon d) h1 h2)]
    exact join_fl_has (getD_has hv.s zero_has _) (getD_has hv.s zero_has _)
  · have hs := scaleVal_float (L := L) hp
    have h0 : Q.scale ≠ 0 := hp.scalePos.ne'
    rw [w1V, lookupD_mem (base_once (canon d) (by simp)) (step_mem (canon d)), derV_1960 hs h0]
    exact join_fl_has (has_float_fl _) (has_float_fl _)

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.ExpTyped -/

section

public section

/-! # The exponent window's inputs are typed

The registers the exponent window reads are typed (`ExpIn`) when the value state is: the running
maximum and the round's maximum are numbers or `-inf`, the bias words and the scores are numbers.
The maximum used is a number, the scale positive, and the rescale test (`p168`) fails when the
running maximum is `-inf`, so a maximum that passes the test is a number. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open Ref.Vals (mulE setpE subE)
open PTX.V5.Step (readEReal_of_valFloat)
open PTX.V5.Core (b32)
open PTX PTX.Proof PTX.Assumption PTX.Kernels.InklingRelDecode

set_option maxRecDepth 100000
noncomputable section

theorem f32Value_m8 : f32Value 3238002688 = some (-8) := by
  simp [f32Value, FloatFmt.decode, FloatFmt.layout, Layout.decode, Layout.fieldVal,
    Layout.magnitude, Layout.bias, Layout.width, FVal.num]
  norm_num

/-- The threshold of the rescale test reads as `-8`. -/
theorem read_m8 : readEReal .f32 (.bits 32 (BitVec.ofNat 64 3238002688)) =
    some (.ok (((-8 : ℝ)) : EReal)) := by
  have := V5.Core.valFloat_b32 f32Value_m8 (by norm_num)
  have h2 := readEReal_of_valFloat (by simpa [b32] using this)
  simpa [b32] using h2

/-- **The rescale test fails when the running maximum is `-inf`.** -/
theorem alpha_pm_false {c mx : Value} (hc : (Kd.s .pw).Has c) (hmx : (Kd.s .ni).Has mx) :
    Ref.Vals.predOf (Lib.alphaVal c (b32 4286578688) mx 168) = false := by
  have hs := sel_mx_has hmx
  simp [Lib.alphaVal, Function.update, Lib.alphaIn, Ref.Vals.opndVal]
  generalize (if Ref.Vals.predOf
      (.pred (Ref.Vals.okPred (setpE (.ord .eq) false mx (.bits 32 4286578688)))) = true
    then Value.bits 32 0 else mx) = s at hs ⊢
  obtain ⟨-, r, hr⟩ := hs
  have e1 : subE false (b32 4286578688) s = .ok (erealValue .f32 ⊥) :=
    Lib.subE_reads (x := ⊥) (y := r) V5.Core.readEReal_negInf hr
      (by rw [← EReal.coe_neg]; exact V5.Step.addEReal_bot_coe _)
  obtain ⟨-, q, hq, hqr⟩ := hc
  have e2 : mulE false c (erealValue .f32 ⊥) = .ok (erealValue .f32 ⊥) :=
    Lib.mulE_reads hqr (by rw [V5.Step.erealValue_bot]; exact V5.Core.readEReal_negInf)
      (Proof.mulEReal_coe_bot_pos hq)
  have e3 := Lib.setpE_reads (c := .ord .ge) (fz := false) (cmp := .ge) (Or.inl rfl)
    (va := erealValue .f32 ⊥)
    (by rw [V5.Step.erealValue_bot]; exact V5.Core.readEReal_negInf) read_m8
  rw [Lib.okVal_ok e1, Lib.okVal_ok e2]
  simp only [e3]
  simp [Ref.Vals.okPred, Ref.Vals.predOf, erealCompare]

/-- **A running maximum that passes the rescale test is a number.** -/
theorem alpha_pm {c m mx : Value} (hc : (Kd.s .pw).Has c) (hm : (Kd.s .ni).Has m)
    (hmx : (Kd.s .ni).Has mx) (h : Ref.Vals.predOf (Lib.alphaVal c m mx 168) = true) :
    (Kd.s .fl).Has m := by
  rcases hm with hf | rfl
  · exact hf
  · have hn := alpha_pm_false hc hmx
    change Ref.Vals.predOf (Lib.alphaVal c V5.Core.negInf32 mx 168) = false at hn
    rw [hn] at h
    exact absurd h (by decide)

/-- **The maximum the rescale run uses is a number.** -/
theorem alpha_mu {c m mx : Value} (hmx : (Kd.s .ni).Has mx) :
    (Kd.s .fl).Has (Lib.alphaVal c m mx 1523) := by
  have hs := sel_mx_has hmx
  simp [Lib.alphaVal, Function.update, Lib.alphaIn, Ref.Vals.opndVal]
  exact hs

/-- The words of the last run are numbers or `-inf`. -/
theorem m_facts_has (W : Nat → Value)
    (h : ∀ r, 2447 ≤ r → r < 2479 → (Kd.pr .ni).Has (W r)) :
    ∀ p ∈ runM.fs1 W, (Kd.s .ni).Has p.2 := by
  intro p hp
  simp only [runM, Gen.w1m_facts3, List.mem_cons, List.not_mem_nil, or_false] at hp
  repeat' rcases hp with rfl | hp
  all_goals dsimp only
  all_goals repeat' first
    | (apply h <;> omega)
    | apply split1_has | apply split2_has | exact m_has W h

theorem scoreRegs_runM : ∀ r ∈ scoreRegs, r ∈ runM.outs := by decide +kernel

/-- **The 64 masked scores are numbers or `-inf`.** -/
theorem w1_scores (V : Nat → Value) (h : W1In V) : ∀ r ∈ scoreRegs, (Kd.s .ni).Has (vFin V r) := by
  obtain ⟨W, hW, e⟩ := w1_file V h
  intro r hr
  rw [e]
  exact V'_out runM runM_ok (P := fun _ => (Kd.s .ni).Has) (m_facts_has W hW) (scoreRegs_runM r hr)

theorem scoreRegs_cls : ∀ r ∈ scoreRegs,
    ¬(r = 168 ∨ r = 498 ∨ r = 1914 ∨ r = 1523) ∧ r ≠ 499 := by decide +kernel

variable {e : Control.Entry} {L : Launch} {g : Nat}

/-- **The registers the exponent window reads are typed** when the scores it reads are. -/
theorem xV_expIn_s {Q : Params} {m : Mem0} (hp : Pre Q L m) {d : D}
    (hs : ∀ r ∈ scoreRegs, (Kd.s .ni).Has (xV e L g d r))
    (hm : (Kd.s .ni).Has (m0 d)) (hmx : (Kd.s .ni).Has d.v.mx) : ExpIn (xV e L g d) := by
  have hsc := scaleW_has hp
  have hx : ∀ r, (r = 168 ∨ r = 498 ∨ r = 1914 ∨ r = 1523) → xV e L g d r =
      Lib.alphaVal (scaleW L) (m0 d) d.v.mx r := fun r h => by simp [xV, h]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hx 1914 (by simp), alphaVal_m]
    exact hm
  · rw [hx 1523 (by simp)]
    exact alpha_mu hmx
  · intro h
    rw [hx 168 (by simp)] at h
    rw [hx 1914 (by simp), alphaVal_m]
    exact alpha_pm hsc hm hmx h
  · rw [hx 498 (by simp), alphaVal_c]
    exact hsc
  · have e499 : xV e L g d 499 = derV e L g 499 := by simp [xV]
    rw [e499, derV_499 (scaleVal_float hp)]
    exact has_float_fl _
  · exact hs

/-- **The registers the exponent window reads are typed** at a state whose words are. -/
theorem xV_expIn {Q : Params} {m : Mem0} (hp : Pre Q L m) {d : D} (hv : VTyp d.v)
    (hm : (Kd.s .ni).Has (m0 d)) (hmx : (Kd.s .ni).Has d.v.mx) : ExpIn (xV e L g d) := by
  refine xV_expIn_s hp (fun r hr => ?_) hm hmx
  obtain ⟨h1, h2⟩ := scoreRegs_cls r hr
  simp only [xV, h1, h2]
  exact w1_scores _ (w1_in hp hv) r hr

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.NiStep -/

section

public section

/-! # The running maxima of the value state are numbers or `-inf`

The running maximum, the round's new maximum and the maximum before the last update are numbers or
`-inf` (`NiVals`) at the first state, and the step of the machine keeps them when the words of the
shuffle of pc 1838 are. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof Control PTX.Assumption

noncomputable section

/-- **The maxima of a value state are numbers or `-inf`.** -/
structure NiVals (v : Vals) : Prop where
  m : (Kd.s .ni).Has v.m
  mx : (Kd.s .ni).Has v.mx
  mp : (Kd.s .ni).Has v.mp

theorem ni_init : NiVals ({} : Vals) :=
  ⟨init_has, SK.mono (a := .fl) (b := .ni) (by decide) zero_has, init_has⟩

/-- **The step keeps the maxima numbers**, given the words of the shuffle of pc 1838. -/
theorem ni_step {L : Launch} {d : D} {ev : Event} {s : Site} (hv : NiVals d.v)
    (h5 : d.c.site = .shfl5 → ∀ m a b c r ok, ev.kind = .shfl m a b c r ok →
      (Kd.s .ni).Has a ∧ (Kd.s .ni).Has r) : NiVals (record L d ev s) := by
  obtain ⟨hm, hmx, hmp⟩ := hv
  unfold record
  split
  · rename_i _ _ _ _ _ _ _ _ hs hk
    have h := h5 hs _ _ _ _ _ _ hk
    exact ⟨hm, mxWord_has hm h.1 h.2, hmp⟩
  all_goals (try dsimp only)
  all_goals (try split)
  all_goals first
    | exact ⟨hm, hmx, hmp⟩
    | exact ⟨init_has, hmx, hmp⟩
    | exact ⟨mNext_has hm hmx, hmx, hm⟩

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.VTypStep -/

section

public section

/-! # A typed value state stays typed

The step of the value machine keeps the typing of its words (`VTyp`) when the bias word a load
returns is a bias word and the scores the score load returns are numbers. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof Control

noncomputable section

theorem bw_dflt : Bw dflt := Or.inr rfl

theorem bw_update {f : Nat → Value} (hf : ∀ j, Bw (f j)) {i : Nat} {x : Value} (hx : Bw x)
    (j : Nat) : Bw (Function.update f i x j) := by
  by_cases h : j = i
  · subst h; simpa using hx
  · simpa [Function.update, h] using hf j

/-- **The step keeps the words typed**, given the events that load words. -/
theorem vtyp_step {L : Launch} {d : D} {ev : Event} {s : Site} (hv : VTyp d.v)
    (hb : (∃ j, d.c.site = .pre j ∨ d.c.site = .nxt j) → ∀ a bs, ev.kind = .rd a bs →
      Bw (Lib.loadWord bs))
    (hs : d.c.site = .ldS → ∀ a vals sh, ev.kind = .tc (.ld a vals sh) → ∀ x ∈ vals,
      SK.fl.Has x) : VTyp (record L d ev s) := by
  obtain ⟨hc, hl, hsc⟩ := hv
  unfold record
  split
  all_goals (try dsimp only)
  all_goals (try split)
  all_goals first
    | exact ⟨hc, hl, hsc⟩
    | exact ⟨fun _ => bw_dflt, fun _ => bw_dflt, hsc⟩
    | exact ⟨hc, fun _ => bw_dflt, hsc⟩
    | exact ⟨hl, fun _ => bw_dflt, hsc⟩
    | exact ⟨hc, hl, hs ‹_› _ _ _ ‹_›⟩
    | (have hw := hb ⟨_, .inl ‹d.c.site = _›⟩ _ _ ‹_›
       first
        | exact ⟨bw_update hl hw, fun _ => bw_dflt, hsc⟩
        | exact ⟨hc, bw_update hl hw, hsc⟩)
    | (have hw := hb ⟨_, .inr ‹d.c.site = _›⟩ _ _ ‹_›
       exact ⟨hc, bw_update hl hw, hsc⟩)

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.WordsTy -/

section

public section

/-! # The types of the bias words along their paths

The table of the bias words (`WordsTab`) at the level of types: at every position of a path the
registers it lists hold a half (a word of two halves for the packs). The local steps keep this
without the table's values, so it holds at every state a lane reaches from the state after an
event that has it, not only at the first stop. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PhaseFacts (evAtB inIvs noBrx no_tau_evAt pcsOf pcsOf_contains tabAt tabScan_at)
open PTX PTX.Proof PTX.Kernels.InklingRelDecode.Proof.Lib
open Iface (Half16 Word32)

set_option maxRecDepth 100000
noncomputable section
variable {L : Launch} {g : Nat}

/-- What register `r` of the table holds: a word for a pack, a half for the others. -/
@[expose] def TyK (r : Nat) (v : Value) : Prop := if 1916 ≤ r ∧ r < 1948 then Word32 v else Half16 v

/-- The registers the table lists at the position of `t` are defined and typed. -/
@[expose]
def TyAt (k : WK) (t : TState) : Prop := ∀ r ∈ wKeys k t.pc, ∃ v, t.regs r = some v ∧ TyK r v

/-- A state of the path's region (or at an event) with the typed registers. -/
@[expose] def TyGood (k : WK) (t : TState) : Prop :=
  (inIvs (wIvs k) t.pc || evAtB kernel t.pc) = true ∧ TyAt k t

theorem word32_join {x y : Value} (hx : Half16 x) (hy : Half16 y) : Word32 (joinValue x y) := by
  rcases hx with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases hy with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · exact .inl ⟨_, rfl⟩
  · exact .inr ⟨_, _, rfl, .inl ⟨_, rfl⟩, .inr ⟨_, rfl⟩⟩
  · exact .inr ⟨_, _, rfl, .inr ⟨_, rfl⟩, .inl ⟨_, rfl⟩⟩
  · exact .inr ⟨_, _, rfl, .inr ⟨_, rfl⟩, .inr ⟨_, rfl⟩⟩

theorem bw_half {x : Value} (h : Bw x) : Half16 x := by
  rcases h with ⟨r, rfl⟩ | rfl
  · exact .inr ⟨r, rfl⟩
  · exact .inl ⟨0, rfl⟩

theorem tyk_half {r : Nat} {v : Value} (hr : ¬(1916 ≤ r ∧ r < 1948)) (h : Half16 v) :
    TyK r v := by
  simpa [TyK, hr] using h

/-- The pack of two bias words is a word of two halves. -/
theorem packV_word32 {x y : Value} (hx : Bw x) (hy : Bw y) : Word32 (packV x y) := by
  have e : packV x y = joinValue x y := by
    simp [packV, pack32E, bw_bytes hx, bw_bytes hy, Ref.Vals.okVal]
  rw [e]
  exact word32_join (bw_half hx) (bw_half hy)

/-- **A skipped guard or a local step from a position without a move keeps the types.** -/
theorem ty_plain {k : WK} {t t1 : TState} (hp : inIvs (wIvs k) t.pc = true)
    (hs : wSpec t.pc = none) (hT : TyAt k t) (h : Tau kernel Assumptions.all L g t t1) :
    TyGood k t1 := by
  obtain ⟨ins, hc, hat⟩ := tabScan_at (wtab_scan k) hp
  simp only [tabAt, wSpecB, hs, Option.isSome_none, Bool.false_or] at hat
  have hem : Assumptions.emuSites.contains t.pc = false := by
    have : t.pc ∈ pcsOf (wIvs k) := List.contains_iff_mem.mp (by rw [pcsOf_contains]; exact hp)
    simpa using List.all_eq_true.mp (wtab_emu k) t.pc this
  obtain ⟨ins', hc', -, hk⟩ := win_cases h
  have e : ins' = ins := Option.some.inj (hc'.symm.trans hc)
  rw [e] at hk
  have skip : (inIvs (wIvs k) (t.pc + 1) || evAtB kernel (t.pc + 1)) = true ∧
      ∀ r ∈ wKeys k (t.pc + 1), r ∈ wKeys k t.pc := by
    by_cases hl : ins.op.isLocal = true
    · simp only [hl, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hat
      obtain ⟨-, -, ⟨hq, hk⟩, -⟩ := hat
      exact ⟨hq, fun r hr => List.contains_iff_mem.mp (hk r hr).1⟩
    · simp only [hl, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hat
      obtain ⟨-, ⟨hq, hk⟩, -⟩ := hat
      exact ⟨hq, fun r hr => List.contains_iff_mem.mp (hk r hr)⟩
  rcases hk with ⟨-, hpc, hr⟩ | ⟨hl, hpc, hr⟩
  · refine ⟨by rw [hpc]; exact skip.1, fun r hr' => ?_⟩
    rw [hpc] at hr'
    obtain ⟨v, hv, ht⟩ := hT r (skip.2 r hr')
    exact ⟨v, by rw [hr, hv], ht⟩
  · simp only [hl, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hat
    obtain ⟨hbr, ⟨hq1, -⟩, hq2, -⟩ := hat
    have hpc' : t1.pc = nextPc ins.op t.pc ∨ t1.pc = t.pc + 1 := by
      cases hop : ins.op <;> simp_all [Lib.succs, nextPc, noBrx]
    have go : ∀ q, t1.pc = q → ((inIvs (wIvs k) q || evAtB kernel q) = true ∧
        ∀ r ∈ wKeys k q, (wKeys k t.pc).contains r = true ∧
          (!(writesRegs ins.op).contains r) = true) → TyGood k t1 := by
      intro q hq ⟨hin, hk⟩
      refine ⟨by rw [hq]; exact hin, fun r hr' => ?_⟩
      rw [hq] at hr'
      obtain ⟨hr1, hr2⟩ := hk r hr'
      obtain ⟨v, hv, ht⟩ := hT r (List.contains_iff_mem.mp hr1)
      have hnw : r ∉ writesRegs ins.op := fun h => by simp [h] at hr2
      exact ⟨v, by rw [hr r hnw (fun h => by rw [hem] at h; cases h), hv], ht⟩
    rcases hpc' with h1 | h1
    · exact go _ h1 hq1
    · exact go _ h1 hq2

/-- **A local step of a move item** writes its outcome. -/
theorem item_tau {pc d : Nat} {srcs : List Nat} {f : List Value → Exec Value} {op : Op}
    {t t1 : TState} (hc : kernel.code[pc]? = some ⟨none, op⟩) (hl : op.isLocal = true)
    (hpc : t.pc = pc) (hR : (∀ W, (∀ r ∈ srcs, t.regs r = some (W r)) →
      execLocalA Assumptions.all L g t op =
        (f (srcs.map W)).map fun v => PTX.next (setReg t d v)))
    {W : Nat → Value} (hW : ∀ r ∈ srcs, t.regs r = some (W r))
    (h : Tau kernel Assumptions.all L g t t1) :
    ∃ v, f (srcs.map W) = .ok v ∧ t1 = PTX.next (setReg t d v) := by
  have hx := hR W hW
  unfold Tau out at h
  cases hf : t.fault with
  | some f => simp [hf] at h
  | none =>
    simp only [hf, hpc, hc, guardHolds, hl, hx, pure, Except.pure] at h
    cases hv : f (srcs.map W) with
    | error e => simp [hv, Except.map] at h
    | ok v =>
      simp only [hv, Except.map, ↓reduceIte, Out.tau.injEq] at h
      exact ⟨v, rfl, h.symm⟩

/-- The source registers of a move are no packs. -/
theorem wSpec_reads {pc : Nat} {sp : WSp} (h : wSpec pc = some sp) :
    ∀ r ∈ sp.srcs, ¬(1916 ≤ r ∧ r < 1948) := by
  intro r hr
  unfold wSpec at h
  split_ifs at h
  all_goals
    obtain rfl := Option.some.inj h
    simp [WSp.srcs, nxtReg] at hr
    try split_ifs at hr
    all_goals omega

/-- The destination of a move is a pack exactly for the packs. -/
theorem wSpec_dst {pc : Nat} {sp : WSp} (h : wSpec pc = some sp) {d : Nat}
    (hd : [sp.dst] = [d]) : (1916 ≤ d ∧ d < 1948) ↔ ∃ a b, sp = .pk d a b := by
  unfold wSpec at h
  split_ifs at h
  all_goals
    obtain rfl := Option.some.inj h
    simp [WSp.dst, nxtReg] at hd
    subst hd
    simp [nxtReg]
    try split_ifs
    all_goals omega

/-- **A move item keeps the types**: the table's registers at the next position are the item's
destination, typed by its outcome, or were there. -/
theorem ty_fn {k : WK} {t t1 : TState} {op : Op} {d : Nat} {srcs : List Nat}
    {f : List Value → Exec Value} (hc : kernel.code[t.pc]? = some ⟨none, op⟩)
    (hl : op.isLocal = true) (hR : (∀ W, (∀ r ∈ srcs, t.regs r = some (W r)) →
      execLocalA Assumptions.all L g t op =
        (f (srcs.map W)).map fun v => PTX.next (setReg t d v)))
    (hrd : ∀ r ∈ srcs, r ∈ wKeys k t.pc)
    (hcov : ∀ r ∈ wKeys k (t.pc + 1), r = d ∨ r ∈ wKeys k t.pc)
    (hin : (inIvs (wIvs k) (t.pc + 1) || evAtB kernel (t.pc + 1)) = true)
    (hout : ∀ (W : Nat → Value) v, (∀ r ∈ srcs, TyK r (W r)) → f (srcs.map W) = .ok v → TyK d v)
    (hT : TyAt k t) (h : Tau kernel Assumptions.all L g t t1) : TyGood k t1 := by
  have hty : ∀ r ∈ srcs, ∃ v, t.regs r = some v ∧ TyK r v := fun r hr => hT r (hrd r hr)
  have hW : ∀ r ∈ srcs, t.regs r = some ((fun r => (t.regs r).getD dflt) r) := fun r hr => by
    obtain ⟨v, hv, -⟩ := hty r hr
    simp [hv]
  obtain ⟨v, hv, rfl⟩ := item_tau hc hl rfl hR hW h
  have hvt : TyK d v := hout _ v (fun r hr => by
    obtain ⟨w, hw, ht⟩ := hty r hr
    simpa [hw] using ht) hv
  refine ⟨by simpa [next, setReg] using hin, fun r hr => ?_⟩
  simp only [next, setReg] at hr ⊢
  rcases hcov r hr with rfl | hk
  · exact ⟨v, by simp, hvt⟩
  · obtain ⟨w, hw, ht⟩ := hT r hk
    by_cases hd : r = d
    · subst hd; exact ⟨v, by simp, hvt⟩
    · exact ⟨w, by simp [Function.update_of_ne hd, hw], ht⟩

/-- **A move of the path keeps the types.** -/
theorem ty_move {k : WK} {t t1 : TState} {sp : WSp} (hp : inIvs (wIvs k) t.pc = true)
    (hs : wSpec t.pc = some sp) (hT : TyAt k t) (h : Tau kernel Assumptions.all L g t t1) :
    TyGood k t1 := by
  obtain ⟨hc0, hk0⟩ := wok_of k hs
  simp only [wOkC, hs, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc0
  simp only [wOk, hs, hp, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true] at hk0
  obtain ⟨⟨hint, hcode⟩, -⟩ := hc0
  obtain ⟨⟨⟨hrd, hcov⟩, hin⟩, -⟩ := hk0
  have hc := sp.code_of hcode
  have hR := wMove_exec (L := L) (g := g) (t := t) sp hint
  have hrd' : ∀ r ∈ sp.srcs, r ∈ wKeys k t.pc := fun r hr =>
    List.contains_iff_mem.mp (List.all_eq_true.mp hrd r hr)
  have hcov' : ∀ r ∈ wKeys k (t.pc + 1), r ∈ [sp.dst] ∨ r ∈ wKeys k t.pc := fun r hr => by
    have := List.all_eq_true.mp hcov r hr
    simpa using this
  have hrp := wSpec_reads hs
  have hcv : ∀ {d : Nat}, [sp.dst] = [d] → ∀ r ∈ wKeys k (t.pc + 1),
      r = d ∨ r ∈ wKeys k t.pc := fun {d} hw r hr => by
    simpa [hw] using hcov' r hr
  cases sp with
  | mv d s =>
    have hd : ¬(1916 ≤ d ∧ d < 1948) := fun hh => by
      obtain ⟨a, b, e⟩ := (wSpec_dst hs (d := d) rfl).mp hh
      cases e
    have hsn := hrp s (by simp [WSp.srcs])
    refine ty_fn (d := d) (srcs := [s]) (f := mv16E) hc rfl hR hrd'
      (hcv rfl) (by simpa using hin) (fun W v hW he => ?_) hT h
    have h1 := hW s (by simp)
    simp only [TyK, hd, hsn, ↓reduceIte] at h1 ⊢
    simp only [mv16E, List.map_cons, List.map_nil] at he
    split_ifs at he
    exact (Except.ok.inj he) ▸ h1
  | mi d =>
    have hd : ¬(1916 ≤ d ∧ d < 1948) := fun hh => by
      obtain ⟨a, b, e⟩ := (wSpec_dst hs (d := d) rfl).mp hh
      cases e
    refine ty_fn (d := d) (srcs := []) (f := fun _ => .ok dflt) hc rfl hR hrd'
      (hcv rfl) (by simpa using hin) (fun W v hW he => ?_) hT h
    have he' : Except.ok dflt = Except.ok v := he
    obtain rfl := Except.ok.inj he'
    simp only [TyK, hd, ↓reduceIte]
    exact .inl ⟨0, rfl⟩
  | pk d a b =>
    have hd : 1916 ≤ d ∧ d < 1948 := (wSpec_dst hs (d := d) rfl).mpr ⟨a, b, rfl⟩
    have hna := hrp a (by simp [WSp.srcs])
    have hnb := hrp b (by simp [WSp.srcs])
    refine ty_fn (d := d) (srcs := [a, b]) (f := pack32E) hc rfl hR hrd'
      (hcv rfl) (by simpa using hin) (fun W v hW he => ?_) hT h
    have h1 := hW a (by simp)
    have h2 := hW b (by simp)
    simp only [TyK, hna, hnb, ↓reduceIte] at h1 h2
    simp only [TyK, hd, and_self, ↓reduceIte]
    simp only [pack32E, List.map_cons, List.map_nil] at he
    split_ifs at he
    obtain rfl := Except.ok.inj he
    exact word32_join h1 h2

/-- **A local step keeps the types of the table's registers.** -/
theorem ty_step {k : WK} {t t1 : TState} (hg : TyGood k t)
    (h : Tau kernel Assumptions.all L g t t1) : TyGood k t1 := by
  obtain ⟨hin, hT⟩ := hg
  rcases Bool.or_eq_true_iff.mp hin with hp | he
  · cases hs : wSpec t.pc with
    | none => exact ty_plain hp hs hT h
    | some sp => exact ty_move hp hs hT h
  · exact absurd h (no_tau_evAt he)

/-- **Every state the local steps reach from a typed state is typed.** -/
theorem ty_reach {k : WK} {u t : TState} (hu : TyGood k u)
    (h : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t) : TyGood k t := by
  induction h with
  | refl => exact hu
  | tail _ ht ih => exact ty_step ih ht

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.ExpVal1 -/

section

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof PTX.Assumption

noncomputable section

private theorem ev_fma_native {d x y z : Value} {u : EReal} {v w : ℝ}
    (hx : Ev x u) (hy : Ev y v) (hz : Ev z w) (hv : 0 < v) :
    Ev (Ref.Vals.okVal d (Ref.Vals.floatE (Ref.Vals.fmaI .rn false) [x, y, z]))
      (u * v + w) := by
  exact ev_fma hx hy hz hv

/-- The score register each shifted score (register `1288 + 2 u`) is made of. -/
@[expose] def srcTab (u : Nat) : Nat :=
  [1415, 1416, 1417, 1418, 1420, 1421, 1422, 1423, 1425, 1426, 1428, 1429, 1431, 1432,
   1433, 1434, 1436, 1437, 1438, 1439, 1441, 1442, 1443, 1444, 1446, 1447, 1449, 1450,
   1452, 1453, 1454, 1455, 1457, 1458, 1460, 1461, 1463, 1464, 1465, 1466, 1468, 1469,
   1471, 1472, 1474, 1475, 1476, 1477, 1479, 1480, 1481, 1482, 1484, 1485, 1486, 1487,
   1489, 1490, 1492, 1493, 1495, 1496, 1497, 1498].getD u 0

/-- **The shifted scores**: the register `r` of the facts holds `x * scale + c` of the masked score
`x` in register `srcTab ((r - 1288) / 2)`. -/
theorem e1_ev {V : Nat → Value} {xs : Nat → EReal} {sc c : ℝ}
    (hs : ∀ r ∈ scoreRegs, Ev (V r) (xs r)) (h498 : Ev (V 498) sc) (hsc : 0 < sc)
    (hc : Ev (Gen.ex1_v1848 V) c) :
    ∀ p ∈ Gen.ex1_facts3 V, Ev p.2 (xs (srcTab ((p.1 - 1288) / 2)) * sc + c) := by
  intro p hp
  simp only [Gen.ex1_facts3, List.mem_cons, List.not_mem_nil] at hp
  repeat' rcases hp with rfl | hp
  all_goals
    simp only [srcTab, Nat.reduceSub, Nat.reduceDiv, List.getD_cons_zero, List.getD_cons_succ]
    exact ev_fma_native (hs _ (by decide)) h498 hc hsc

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.ExpVal2 -/

section

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof PTX.Assumption

noncomputable section

theorem add2F {d : Value} {x0 x1 y0 y1 : ℝ} :
    Ref.Vals.okVal d (Gen.exponentPairAdd (joinValue (.float .f32 x0) (.float .f32 x1))
      (joinValue (.float .f32 y0) (.float .f32 y1))) =
      joinValue (.float .f32 (x0 + y0)) (.float .f32 (x1 + y1)) := by
  have hj : ∀ a b : ℝ, joinValue (.float .f32 a) (.float .f32 b) =
      .pair (.float .f32 a) (.float .f32 b) := fun _ _ => rfl
  simp only [Gen.exponentPairAdd, hj, V5.Step.idealOr, Ref.Vals.okVal]
  rfl

theorem selp_float (q : Bool) (u : ℝ) (d : Value) :
    Ref.Vals.okVal d (Gen.selectFloat (.float .f32 u) (.float .f32 u) (.pred q)) =
      .float .f32 u := by
  cases q <;> rfl

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.ExpVal3 -/

section

public section

/-! # Rewriting lemmas of the exponent window

The input registers of the sixteen software instances, the exponential of a shifted score, the sum
of two `f32` words and the halves of a pair of them. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open Ref.Vals (addI ex2E floatE okVal)
open PTX.V5.Step (erealValue_coe)
open PTX PTX.Proof PTX.Assumption

set_option maxRecDepth 100000
noncomputable section

/-- The input registers of the sixteen software instances. -/
@[expose] def swTab (i : Nat) : Nat :=
  [1312, 1314, 1316, 1318, 1344, 1346, 1348, 1350, 1376, 1378, 1380, 1382, 1408, 1410, 1412,
    1414].getD i 0

theorem xRegs_eq : xRegs = (List.range 64).map (1288 + 2 * ·) := by decide +kernel

theorem addF {fz : Bool} {d : Value} {a b : ℝ} :
    Ref.Vals.okVal d (Ref.Vals.floatE (Ref.Vals.addI fz) [.float .f32 a, .float .f32 b]) =
      .float .f32 (a + b) := by
  rw [(ev_add (fz := fz) (d := d) (ev_real a) (ev_real b)).1, erealValue_coe]
  rfl

theorem split_pair (a b : ℝ) : splitValue 64 (joinValue (.float .f32 a) (.float .f32 b)) =
    (.float .f32 a, .float .f32 b) := rfl

theorem ex2_val {W : Nat → Value} {X : Nat → EReal} (hx : ∀ r ∈ xRegs, Ev (W r) (X r)) {r : Nat}
    (hr : r ∈ xRegs) (fz : Bool) (d : Value) :
    Ref.Vals.okVal d (Ref.Vals.ex2E fz (W r)) = .float .f32 (pw2 (X r)) := by
  rw [(ev_ex2 (fz := fz) (d := d) (hx r hr)).1, erealValue_coe]
  rfl

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.ExpVal4 -/

section

public section

/-! # The exponent window's words, the row sum and the probability words

Register `1994 + k` holds the exponentials of the shifted scores `X (1288 + 32 (k / 6) + 4 (k % 6))`
and the next register of the shifted scores as a pair, register `508 + i` the exponential of the
input of software instance `i`. The pack turns word `c` of the store into the `bf16` pair of the
exponentials of `X (1288 + 4 c)` and `X (1290 + 4 c)`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof PTX.Assumption

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
noncomputable section

/-- The pair register `k`: two adjacent exponentials. -/
@[expose] def pairTab (X : Nat → EReal) (k : Nat) : Value :=
  joinValue (.float .f32 (pw2 (X (1288 + 32 * (k / 6) + 4 * (k % 6)))))
    (.float .f32 (pw2 (X (1290 + 32 * (k / 6) + 4 * (k % 6)))))

/-- The single register `i`: the exponential of the input of software instance `i`. -/
@[expose] def singTab (X : Nat → EReal) (i : Nat) : Value := .float .f32 (pw2 (X (swTab i)))

/-- **The exponent window's words** (registers 1994 to 2017, 508 to 523) and **the row sum**
(register 1529), from the shifted scores `X` and the outputs of the software instances. -/
theorem e2_regs {W : Nat → Value} {X : Nat → EReal} (hx : ∀ r ∈ xRegs, Ev (W r) (X r))
    (hy : ∀ r, 1271 ≤ r → r < 1287 → W r = .float .f32 (pw2 (X (swTab (r - 1271)))))
    {q q' : Bool} (hq : W 179 = .pred q) (hq' : W 180 = .pred q') :
    ∀ p ∈ Gen.ex2_facts5 W, (1994 ≤ p.1 → p.1 < 2018 → p.2 = pairTab X (p.1 - 1994)) ∧
      (508 ≤ p.1 → p.1 < 524 → p.2 = singTab X (p.1 - 508)) ∧
      (1529 = p.1 → p.2 = .float .f32 ((xRegs.map fun r => pw2 (X r)).sum)) := by
  intro p hp
  simp only [Gen.ex2_facts5, List.mem_cons, List.not_mem_nil] at hp
  repeat' rcases hp with rfl | hp
  all_goals
    refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 => ?_⟩ <;> try (exfalso; omega)
    all_goals
      simp (disch := first | decide | decide +kernel) only [
        Gen.ex2_v2089, Gen.ex2_v2090, Gen.ex2_v2091, Gen.ex2_v2092, Gen.ex2_v2093,
        Gen.ex2_v2094, Gen.ex2_v2095, Gen.ex2_v2096, Gen.ex2_v2097, Gen.ex2_v2098,
        Gen.ex2_v2099, Gen.ex2_v2100, Gen.ex2_v2101, Gen.ex2_v2102, Gen.ex2_v2103,
        Gen.ex2_v2104, Gen.ex2_v2105, Gen.ex2_v2106, Gen.ex2_v2107, Gen.ex2_v2108,
        Gen.ex2_v2109, Gen.ex2_v2110, Gen.ex2_v2111, Gen.ex2_v2112, Gen.ex2_v2113,
        Gen.ex2_v2114, Gen.ex2_v2115, Gen.ex2_v2116, Gen.ex2_v2117, Gen.ex2_v2118,
        Gen.ex2_v2119, Gen.ex2_v2120, Gen.ex2_v2121, Gen.ex2_v2122, Gen.ex2_v2123,
        Gen.ex2_v2124, Gen.ex2_v2125, Gen.ex2_v2126, Gen.ex2_v2127, Gen.ex2_v2128,
        Gen.ex2_v2129, Gen.ex2_v2130, Gen.ex2_v2131, Gen.ex2_v2132, Gen.ex2_v2133,
        Gen.ex2_v2134, Gen.ex2_v2135, Gen.ex2_v2136, Gen.ex2_v2137, Gen.ex2_v2138,
        Gen.ex2_v2139, Gen.ex2_v2140, Gen.ex2_v2141, Gen.ex2_v2142, Gen.ex2_v2143,
        Gen.ex2_v2144, Gen.ex2_v2145, Gen.ex2_v2146, Gen.ex2_v2147, Gen.ex2_v2148,
        Gen.ex2_v2149, Gen.ex2_v2150, Gen.ex2_v2151, Gen.ex2_v2152, Gen.ex2_v2153,
        Gen.ex2_v2154, Gen.ex2_v2155, Gen.ex2_v2156, Gen.ex2_v2157, Gen.ex2_v2158,
        Gen.ex2_v2159, Gen.ex2_v2160, Gen.ex2_v2161, Gen.ex2_v2162, Gen.ex2_v2163,
        Gen.ex2_v2164, Gen.ex2_v2165, Gen.ex2_v2166, Gen.ex2_v2167, Gen.ex2_v2168,
        Gen.ex2_v2169, Gen.ex2_v2170, Gen.ex2_v2171, Gen.ex2_v2172, Gen.ex2_v2173,
        Gen.ex2_v2174, Gen.ex2_v2175, Gen.ex2_v2176, Gen.ex2_v2177, Gen.ex2_v2178,
        Gen.ex2_v2179, Gen.ex2_v2180, Gen.ex2_v2181, Gen.ex2_v2182, Gen.ex2_v2183,
        Gen.ex2_v2184, Gen.ex2_v2185, Gen.ex2_v2186, Gen.ex2_v2187, Gen.ex2_v2188,
        Gen.ex2_v2189, Gen.ex2_v2190, Gen.ex2_v2191, Gen.ex2_v2192, Gen.ex2_v2193,
        Gen.ex2_v2194, Gen.ex2_v2195, Gen.ex2_v2196, Gen.ex2_v2197, Gen.ex2_v2198,
        Gen.ex2_v2199, Gen.ex2_v2200, Gen.ex2_v2201, Gen.ex2_v2202, Gen.ex2_v2203,
        Gen.ex2_v2204, Gen.ex2_v2205, Gen.ex2_v2206, Gen.ex2_v2207, Gen.ex2_v2208,
        Gen.ex2_v2209, Gen.ex2_v2210, Gen.ex2_v2211, Gen.ex2_v2212, Gen.ex2_v2213,
        Gen.ex2_v2214, Gen.ex2_v2215, Gen.ex2_v2216, Gen.ex2_v2217, Gen.ex2_v2218,
        Gen.ex2_v2219, Gen.ex2_v2220, Gen.ex2_v2221, Gen.ex2_v2222, Gen.ex2_v2223,
        Gen.ex2_v2224, Gen.ex2_v2225, Gen.ex2_v2226, Gen.ex2_v2227, Gen.ex2_v2228,
        Gen.ex2_v2229, Gen.ex2_v2230, Gen.ex2_v2231, Gen.ex2_v2232_0, Gen.ex2_v2232_1,
        Gen.ex2_v2233, ex2_val hx, hy, hq, hq', add2F, selp_float, addF,
        split_pair, pairTab, singTab, Nat.reduceMul, Nat.reduceAdd, Nat.reduceDiv,
        Nat.reduceMod, Nat.reduceSub, swTab, List.getD_cons_zero, List.getD_cons_succ]
    all_goals
      rw [xRegs_eq]
      simp only [List.range_succ, List.map_cons, List.sum_cons, List.sum_nil, List.map_nil,
        List.range_zero, List.map_append, List.sum_append, List.nil_append]
      congr 1
      ring_nf

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.ExpVal5 -/

section

public section

/-! # The words of the probability store

Word `c` of the store (register `1677 + c`) is the `bf16` pair of the exponentials of the shifted
scores `X (1288 + 4 c)` and `X (1290 + 4 c)`, from the exponent window's words. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof PTX.Assumption

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
noncomputable section

/-- The word `c` of the probability store. -/
@[expose] def pWord (X : Nat → EReal) (c : Nat) : Value :=
  .pair (.float .bf16 (pw2 (X (1288 + 4 * c)))) (.float .bf16 (pw2 (X (1290 + 4 * c))))

private theorem pack_eq {d : Value} {x y : ℝ} :
    Ref.Vals.okVal d (PTX.V5.Step.bf2E (.float .f32 x) (.float .f32 y)) =
      .pair (.float .bf16 y) (.float .bf16 x) := by
  have h : PTX.V5.Step.bf2E (.float .f32 x) (.float .f32 y) =
      .ok (.pair (.float .bf16 y) (.float .bf16 x)) := PTX.V5.Step.bf2E_float x y
  rw [h]
  rfl

/-- **The pack's words**: the first run's registers and the second's. -/
theorem pk_words {W : Nat → Value} {X : Nat → EReal}
    (h1 : ∀ r, 1994 ≤ r → r < 2018 → W r = pairTab X (r - 1994))
    (h2 : ∀ r, 508 ≤ r → r < 524 → W r = singTab X (r - 508)) :
    (∀ p ∈ Gen.pk1_facts2 W, p.2 = pWord X (p.1 - 1677)) ∧
      ∀ p ∈ Gen.pk2_facts1 W, p.2 = pWord X (p.1 - 1677) := by
  constructor <;> intro p hp
  all_goals
    simp only [Gen.pk1_facts2, Gen.pk2_facts1, List.mem_cons, List.not_mem_nil] at hp
    repeat' rcases hp with rfl | hp
    all_goals
      simp (disch := first | decide | decide +kernel) only [
      Gen.pk1_v951_0, Gen.pk1_v951_1, Gen.pk1_v952, Gen.pk1_v953_0, Gen.pk1_v953_1,
      Gen.pk1_v954, Gen.pk1_v955_0, Gen.pk1_v955_1, Gen.pk1_v956, Gen.pk1_v957_0,
      Gen.pk1_v957_1, Gen.pk1_v958, Gen.pk1_v959_0, Gen.pk1_v959_1, Gen.pk1_v960,
      Gen.pk1_v961_0, Gen.pk1_v961_1, Gen.pk1_v962, Gen.pk1_v963_0, Gen.pk1_v963_1,
      Gen.pk1_v964, Gen.pk1_v965_0, Gen.pk1_v965_1, Gen.pk1_v966, Gen.pk1_v967_0,
      Gen.pk1_v967_1, Gen.pk1_v968, Gen.pk1_v969_0, Gen.pk1_v969_1, Gen.pk1_v970,
      Gen.pk1_v971_0, Gen.pk1_v971_1, Gen.pk1_v972, Gen.pk1_v973_0, Gen.pk1_v973_1,
      Gen.pk1_v974, Gen.pk1_v975_0, Gen.pk1_v975_1, Gen.pk1_v976, Gen.pk1_v977_0,
      Gen.pk1_v977_1, Gen.pk1_v978, Gen.pk1_v979_0, Gen.pk1_v979_1, Gen.pk1_v980,
      Gen.pk1_v981_0, Gen.pk1_v981_1, Gen.pk1_v982, Gen.pk1_v983_0, Gen.pk1_v983_1,
      Gen.pk1_v984, Gen.pk1_v985_0, Gen.pk1_v985_1, Gen.pk1_v986, Gen.pk1_v987_0,
      Gen.pk1_v987_1, Gen.pk1_v988, Gen.pk1_v989_0, Gen.pk1_v989_1, Gen.pk1_v990,
      Gen.pk1_v991_0, Gen.pk1_v991_1, Gen.pk1_v992, Gen.pk1_v993_0, Gen.pk1_v993_1,
      Gen.pk1_v994, Gen.pk1_v995_0, Gen.pk1_v995_1, Gen.pk1_v996, Gen.pk1_v997_0,
      Gen.pk1_v997_1, Gen.pk1_v998, Gen.pk2_v1000, Gen.pk2_v1001, Gen.pk2_v1002, Gen.pk2_v1003,
      Gen.pk2_v1004, Gen.pk2_v1005, Gen.pk2_v1006, Gen.pk2_v1007, pairTab, singTab, pWord,
      split_pair, pack_eq, Nat.reduceMul, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod,
      Nat.reduceSub,
      h1, h2, swTab, List.getD_cons_zero, List.getD_cons_succ]

/-- **The words of the store, from the shifted scores**: word `c` of the pack that follows the
exponent window run on the registers `W`. -/
theorem p_words {W : Nat → Value} {X : Nat → EReal} (hx : ∀ r ∈ xRegs, Ev (W r) (X r))
    (hy : ∀ r, 1271 ≤ r → r < 1287 → W r = .float .f32 (pw2 (X (swTab (r - 1271)))))
    {q q' : Bool}
    (hq : W 179 = .pred q) (hq' : W 180 = .pred q') :
    ∀ c < 32, vP2 (vP1 (runE2.V' W)) (1677 + c) = pWord X (1677 + c - 1677) := by
  have e2 : ∀ x ∈ runE2.outs, (1994 ≤ x → x < 2018 → runE2.V' W x = pairTab X (x - 1994)) ∧
      (508 ≤ x → x < 524 → runE2.V' W x = singTab X (x - 508)) := fun x hx' =>
    V'_out runE2 runE2_ok (P := fun r v => (1994 ≤ r → r < 2018 → v = pairTab X (r - 1994)) ∧
      (508 ≤ r → r < 524 → v = singTab X (r - 508))) (W := W)
      (fun p hp => let h := e2_regs hx hy hq hq' p hp; ⟨h.1, h.2.1⟩) hx'
  have m1 : ∀ x, 1994 ≤ x → x < 2018 → x ∈ runE2.outs := by decide +kernel
  have m2 : ∀ x, 508 ≤ x → x < 524 → x ∈ runE2.outs := by decide +kernel
  have h1 : ∀ r, 1994 ≤ r → r < 2018 → runE2.V' W r = pairTab X (r - 1994) := fun r a b =>
    (e2 r (m1 r a b)).1 a b
  have n2 : ∀ x, 508 ≤ x → x < 524 → x ∉ runK1.outs := by decide +kernel
  have n1 : ∀ x, 1994 ≤ x → x < 2018 → x ∉ runK1.outs := by decide +kernel
  have h2 : ∀ r, 508 ≤ r → r < 524 → vP1 (runE2.V' W) r = singTab X (r - 508) := fun r a b => by
    rw [vP1, V'_notin runK1 runK1_ok _ (n2 r a b)]
    exact (e2 r (m2 r a b)).2 a b
  have p1 := pk_words (W := runE2.V' W) h1 (fun r a b => by
    rw [← h2 r a b, vP1, V'_notin runK1 runK1_ok _ (n2 r a b)])
  have p2 := (pk_words (W := vP1 (runE2.V' W)) (fun r a b => by
    rw [vP1, V'_notin runK1 runK1_ok _ (n1 r a b)]; exact h1 r a b) h2).2
  intro c hc
  have hr : 1677 + c ∈ kTm := by
    have : ∀ c < 32, 1677 + c ∈ kTm := by decide +kernel
    exact this c hc
  rcases List.mem_append.mp hr with k1 | k2
  · have hn : 1677 + c ∉ runK2.outs := by
      have : ∀ x ∈ runK1.outs, x ∉ runK2.outs := by decide +kernel
      exact this _ k1
    rw [vP2, V'_notin runK2 runK2_ok _ hn]
    exact V'_out runK1 runK1_ok (P := fun r v => v = pWord X (r - 1677)) p1.1 k1
  · exact V'_out runK2 runK2_ok (P := fun r v => v = pWord X (r - 1677)) p2 k2

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.ExpVal6 -/

section

public section

/-! # The exponent window on exact inputs

From the exact values of the masked scores `xs`, the scale `sc` and the shift `c` (`Ev` of the
registers the window reads), the registers after the window are exact: word `c'` of the
probability store is `pWord X c'` and the row sum (register 1529) is the sum of `pw2 (X r)`, where
`X r = xs (srcTab ((r - 1288) / 2)) * sc + c` is the shifted score of register `r`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof PTX.Assumption

set_option maxRecDepth 100000
noncomputable section

/-- **What the exponent window reads, exactly**. -/
structure ExpInX (V : Nat → Value) (xs : Nat → EReal) (sc c : ℝ) : Prop where
  hs : ∀ r ∈ scoreRegs, Ev (V r) (xs r)
  h498 : Ev (V 498) sc
  pos : 0 < sc
  hc : Ev (Gen.ex1_v1848 V) c
  q179 : ∃ q, V 179 = .pred q
  q180 : ∃ q, V 180 = .pred q

/-- The shifted score of register `r`. -/
@[expose]
def shifted (xs : Nat → EReal) (sc c : ℝ) (r : Nat) : EReal := xs (srcTab ((r - 1288) / 2)) * sc + c

theorem swY_ev {v : Value} {x : EReal} (h : Ev v x) : swY v = .float .f32 (pw2 x) := by
  simp only [swY, h.read, pw2, Real.rpow_eq_pow]

theorem swTab_eq : ∀ i < 16, swX (swPc i) = swTab i := by decide +kernel

theorem vE1_ev {V : Nat → Value} {xs : Nat → EReal} {sc c : ℝ} (h : ExpInX V xs sc c) :
    ∀ r ∈ xRegs, Ev (vE1 V r) (shifted xs sc c r) :=
  fun _ hr => V'_out runE1 runE1_ok (P := fun r v => Ev v (shifted xs sc c r))
    (e1_ev h.hs h.h498 h.pos h.hc) hr

theorem vE2_ev {V : Nat → Value} {xs : Nat → EReal} {sc c : ℝ} (h : ExpInX V xs sc c) :
    (∀ r ∈ xRegs, Ev (vE2 V r) (shifted xs sc c r)) ∧
    (∀ r, 1271 ≤ r → r < 1287 → vE2 V r = .float .f32 (pw2 (shifted xs sc c (swTab (r - 1271))))) ∧
    (∃ q, vE2 V 179 = .pred q) ∧ ∃ q, vE2 V 180 = .pred q := by
  obtain ⟨-, -, -, -, k4, k5⟩ := kE_ok
  refine ⟨fun r hr => ?_, fun r h1 h2 => ?_, ?_, ?_⟩
  · have hn := List.all_eq_true.mp k4 r hr
    rw [vE2, swVs_other fun j hj => by simpa using List.all_eq_true.mp hn j (by simpa using hj)]
    exact vE1_ev h r hr
  · obtain ⟨i, hi, rfl⟩ : ∃ i, i < 16 ∧ r = 1271 + i := ⟨r - 1271, by omega, by omega⟩
    have e : swR (swPc i) = 1271 + i := by
      simpa using List.all_eq_true.mp k5 i (by simpa using hi)
    have hx : swTab i ∈ xRegs := by
      have : ∀ i < 16, swTab i ∈ xRegs := by decide +kernel
      exact this i hi
    have hxe := vE1_ev h (swTab i) hx
    have o := swVs_out (V := vE1 V) hi (le_refl 16)
    rw [e, swTab_eq i hi, swY_ev hxe] at o
    rw [vE2, o, Nat.add_sub_cancel_left]
  · have n : (179 : Nat) ∉ runE1.outs := by decide +kernel
    have s : ∀ j < 16, (179 : Nat) ≠ swR (swPc j) := by decide +kernel
    rw [vE2, swVs_other s, vE1, V'_notin runE1 runE1_ok V n]
    exact h.q179
  · have n : (180 : Nat) ∉ runE1.outs := by decide +kernel
    have s : ∀ j < 16, (180 : Nat) ≠ swR (swPc j) := by decide +kernel
    rw [vE2, swVs_other s, vE1, V'_notin runE1 runE1_ok V n]
    exact h.q180

/-- **The window's words, exactly**: word `c'` of the probability store and the row sum. -/
theorem exp_exact {V : Nat → Value} {xs : Nat → EReal} {sc c : ℝ} (h : ExpInX V xs sc c) :
    (∀ c' < 32, vP2 (vP1 (vE3 V)) (1677 + c') = pWord (shifted xs sc c) c') ∧
      vE3 V 1529 = .float .f32 ((xRegs.map fun r => pw2 (shifted xs sc c r)).sum) := by
  obtain ⟨hx, hy, ⟨q, hq⟩, ⟨q', hq'⟩⟩ := vE2_ev h
  refine ⟨fun c' hc => ?_, ?_⟩
  · have := p_words hx hy hq hq' c' hc
    rwa [Nat.add_sub_cancel_left] at this
  · have m : (1529 : Nat) ∈ runE2.outs := by decide +kernel
    exact V'_out runE2 runE2_ok (P := fun r v => 1529 = r → v = .float .f32
      ((xRegs.map fun r => pw2 (shifted xs sc c r)).sum))
      (fun p hp => (e2_regs hx hy hq hq' p hp).2.2) m rfl

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.AlphaExact -/

section

public section

/-! # The rescale factor on exact inputs

With the running maximum `m` and the round's maximum `mx` (exact words) and the positive scale
`sc`, the rescale window's registers are `SoftFold`'s: the maximum used (register 1523) is
`mSafe`, the test `p168` is `Keep a` and the factor (507) is `1` or `pow2 a`, with
`a = alphaLog2 sc m mx`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open Ref.Vals (mulE okVal setpE subE)
open PTX.V5.Step (mulEReal_coe readEReal_of_valFloat)
open PTX PTX.Proof PTX.Assumption PTX.Kernels.InklingRelDecode.Proof
open Lib.SoftFold Classical

set_option maxRecDepth 100000
noncomputable section

theorem rd_zero : Rd (.bits 32 0) ((0 : ℝ) : EReal) := by
  have hz := classify_bits (fmt := .f32) (n := 0) (x := .zero false) (by decide) (by decide)
  change readEReal.ofDatum (classify .f32 (.bits 32 (BitVec.ofNat 64 0))) = some (.ok 0)
  change classify .f32 (.bits 32 (BitVec.ofNat 64 0)) = .ok (.zero false) at hz
  rw [hz]; rfl

theorem sel_mx_rd {mx : Value} {xE : EReal} (h : Ev mx xE) :
    Rd (if Ref.Vals.predOf
        (.pred (Ref.Vals.okPred (setpE (.ord .eq) false mx (.bits 32 4286578688)))) = true
      then Value.bits 32 0 else mx) ((mSafe xE : ℝ) : EReal) := by
  have hy : readEReal .f32 (.bits 32 4286578688) = some (.ok ⊥) := V5.Core.readEReal_negInf
  rw [Lib.setpE_reads (cmp := .eq) (Or.inl rfl) h.read hy]
  induction xE using EReal.rec with
  | bot => simpa [mSafe, Ref.Vals.okPred, erealCompare, Ref.Vals.predOf] using rd_zero
  | coe r => simpa [mSafe_coe, Ref.Vals.okPred, erealCompare, Ref.Vals.predOf, Rd] using h.read
  | top => exact absurd rfl h.2

theorem mulEReal_real_left {x : EReal} (hx : x ≠ ⊤) {y : ℝ} (hy : 0 < y) :
    mulEReal (y : EReal) x = some (x * y) := by
  induction x using EReal.rec with
  | bot => rw [Proof.mulEReal_coe_bot_pos hy, EReal.bot_mul_coe_of_pos hy]
  | coe r => rw [mulEReal_coe, ← EReal.coe_mul, mul_comm y r]
  | top => exact absurd rfl hx

theorem rd_one : Rd (.bits 32 1065353216) ((1 : ℝ) : EReal) :=
  readEReal_of_valFloat floatWordOne

/-- **The rescale factor, exactly**: with `a = (m - m_safe) * sc`, the test `p168` is `Keep a`, the
maximum used (register 1523) is `m_safe`, and the factor (507) is `1` or `2 ^ a`. -/
theorem alpha_exact {c m mx : Value} {sc : ℝ} {mE xE : EReal} (hc : Ev c sc) (hpos : 0 < sc)
    (hm : Ev m mE) (hmx : Ev mx xE) :
    Rd (Lib.alphaVal c m mx 1523) ((mSafe xE : ℝ) : EReal) ∧
    (Ref.Vals.predOf (Lib.alphaVal c m mx 168) = true ↔ Keep (alphaLog2 sc mE xE)) ∧
    Rd (Lib.alphaVal c m mx 507)
      ((if Keep (alphaLog2 sc mE xE) then 1 else pow2 (alphaLog2 sc mE xE) : ℝ) : EReal) := by
  have hmu := sel_mx_rd hmx
  simp [Lib.alphaVal, Function.update, Lib.alphaIn, Ref.Vals.opndVal]
  generalize (if Ref.Vals.predOf (Value.pred (Ref.Vals.okPred (setpE (FCmp.ord Cmp.eq) false mx
    (Value.bits 32 4286578688#64)))) = true then Value.bits 32 0#64 else mx) = mu at hmu ⊢
  have hS : Ev (okVal (Value.bits 32 0#64) (subE false m mu))
      (mE + (((-(mSafe xE) : ℝ)) : EReal)) :=
    ⟨by rw [Lib.okVal_ok (Lib.subE_reads hm.read hmu (by
        rw [← EReal.coe_neg]; exact addEReal_real hm.2 _))],
      ne_top_add hm.2 _⟩
  have hM : Ev (okVal (Value.bits 32 0#64) (mulE false c (okVal (Value.bits 32 0#64)
      (subE false m mu)))) (alphaLog2 sc mE xE) := by
    have e : alphaLog2 sc mE xE = (mE + (((-(mSafe xE) : ℝ)) : EReal)) * (sc : EReal) := by
      simp only [alphaLog2, sub_eq_add_neg, EReal.coe_neg]
    rw [e]
    refine ⟨?_, ne_top_mul hS.2 hpos⟩
    have hz : mulEReal (sc : EReal) (mE + (((-(mSafe xE) : ℝ)) : EReal)) =
        some ((mE + (((-(mSafe xE) : ℝ)) : EReal)) * (sc : EReal)) :=
      mulEReal_real_left hS.2 hpos
    rw [Lib.okVal_ok (Lib.mulE_reads hc.read hS.read hz)]
  have hP : Ref.Vals.predOf (Value.pred (Ref.Vals.okPred
      (setpE (FCmp.ord Cmp.ge) false (okVal (Value.bits 32 0#64)
      (mulE false c (okVal (Value.bits 32 0#64) (subE false m mu))))
      (Value.bits 32 3238002688#64))))
      = true ↔ Keep (alphaLog2 sc mE xE) := by
    rw [Lib.setpE_reads (cmp := .ge) (Or.inl rfl) hM.read read_m8]
    simp [Ref.Vals.okPred, Ref.Vals.predOf, erealCompare, Keep]
  refine ⟨hmu, hP, ?_⟩
  by_cases hk : Keep (alphaLog2 sc mE xE)
  · simp only [hP.mpr hk, hk, ↓reduceIte]
    exact rd_one
  · simp only [mt hP.mp hk, hk, ↓reduceIte]
    exact (ev_ex2 (fz := true) (d := Value.bits 32 0#64) hM).read

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.ScaleEv -/

section

public section

/-! # The scale word of the launch is exactly `scale * log2 e` -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open Ref.Vals (okVal)
open PTX.V5.Step (erealValue_coe)
open PTX PTX.Proof PTX.Assumption PTX.Kernels.InklingRelDecode

noncomputable section

/-- **The scale word is the float `scale * log2 e`.** -/
theorem scaleW_eq {Q : Params} {L : Launch} {m : Mem0} (hp : Pre Q L m) :
    scaleW L = .float .f32 (Q.scale * log2eF32) := by
  have h := scaleVal_float (L := L) hp
  simp [scaleW, Lib.scaleWord, Lib.mulE_fin h valFloat_log2e, okVal]

/-- **The scale word reads as `scale * log2 e`.** -/
theorem scaleW_ev {Q : Params} {L : Launch} {m : Mem0} (hp : Pre Q L m) :
    Ev (scaleW L) ((Q.scale * log2eF32 : ℝ) : EReal) := by
  refine ⟨?_, EReal.coe_ne_top _⟩
  rw [scaleW_eq hp, erealValue_coe]
  rfl

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.ShiftExact -/

section

public section

/-! # The shift of the exponent window on exact inputs

The first run of the exponent window selects the maximum it subtracts (the running maximum if the
rescale test holds, else the round's `m_safe`) and multiplies it by the negated scale. On exact
inputs the product is `mUse * (-sc)` with `mUse` the maximum of `SoftFold.step`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open Ref.Vals (mulE okVal)
open PTX.V5.Step (erealValue_coe mulEReal_coe)
open PTX PTX.Proof PTX.Assumption PTX.Kernels.InklingRelDecode.Proof
open Lib.SoftFold Classical

noncomputable section

/-- A select of two four-byte words is the one the predicate picks. -/
private theorem selp_val (q : Bool) {x y : Value} (hx : x.bytes = 4) (hy : y.bytes = 4)
    (d : Value) : Ref.Vals.okVal d (Gen.selectFloat x y (.pred q)) = if q then x else y := by
  cases q <;> simp [Gen.selectFloat, hx, hy, pure, Except.pure, Ref.Vals.okVal]

theorem ev_bytes {v : Value} {x : EReal} (h : Ev v x) : v.bytes = 4 := by
  rw [h.1]
  induction x using EReal.rec with
  | bot => rw [V5.Step.erealValue_bot]; rfl
  | coe r => rw [erealValue_coe]; rfl
  | top => exact absurd rfl h.2

theorem ev_mul_rr {fz : Bool} {d a b : Value} {x y : ℝ} (ha : Rd a x) (hb : Rd b y) :
    Ev (okVal d (mulE fz a b)) ((x * y : ℝ) : EReal) := by
  refine ⟨?_, EReal.coe_ne_top _⟩
  rw [Lib.okVal_ok (Lib.mulE_reads ha hb (mulEReal_coe x y)), erealValue_coe]

theorem keep_ne_bot {sc : ℝ} (hpos : 0 < sc) {mE : EReal} (xE : EReal)
    (h : Keep (alphaLog2 sc mE xE)) : mE ≠ ⊥ := by
  rintro rfl
  simp only [alphaLog2, EReal.bot_sub, EReal.bot_mul_coe_of_pos hpos] at h
  exact not_keep_bot h

/-- **The shift constant**: the selected maximum times the negated scale. -/
theorem shift_ev {V : Nat → Value} {sc : ℝ} {mE xE : EReal} {b : Bool} (hpos : 0 < sc)
    (hm : Ev (V 1914) mE) (hmu : Rd (V 1523) (mSafe xE : ℝ)) (h1523 : (V 1523).bytes = 4)
    (hp : V 168 = .pred b) (hb : b = true ↔ Keep (alphaLog2 sc mE xE))
    (h499 : Ev (V 499) ((-sc : ℝ) : EReal)) :
    Ev (Gen.ex1_v1848 V) (((if Keep (alphaLog2 sc mE xE) then mE.toReal else mSafe xE) *
      (-sc) : ℝ) : EReal) := by
  have e : Gen.ex1_v1847 V = if b then V 1914 else V 1523 := by
    unfold Gen.ex1_v1847
    rw [hp]
    exact selp_val b (ev_bytes hm) h1523 _
  unfold Gen.ex1_v1848
  rw [e, exponentMul_eq]
  by_cases hk : Keep (alphaLog2 sc mE xE)
  · have hbt : b = true := hb.mpr hk
    obtain ⟨r, hr⟩ : ∃ r : ℝ, mE = r := by
      induction mE using EReal.rec with
      | bot => exact absurd rfl (keep_ne_bot hpos xE hk)
      | coe r => exact ⟨r, rfl⟩
      | top => exact absurd rfl hm.2
    subst hr
    simp only [hbt, hk, ite_true, EReal.toReal_coe]
    exact ev_mul_rr hm.read h499.read
  · have hbf : b = false := by simpa using mt hb.mp hk
    simp only [hbf, hk, Bool.false_eq_true, ite_false]
    exact ev_mul_rr hmu h499.read

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.ExpInXw -/

section

public section

/-! # The exponent window's exact inputs

From the exact maximum of the state (`Ev`), the exact maximum the round used and the exact scale,
the registers the exponent window reads are exact (`ExpInX`): the scores, the scale, the shift
`(if Keep a then m else m_safe) * (-scale)` and the two predicates. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.V5.Step (erealValue_coe)
open PTX PTX.Proof PTX.Assumption Lib.SoftFold Classical

set_option maxRecDepth 100000
noncomputable section

theorem ev_ni {v : Value} {x : EReal} (h : Ev v x) : (Kd.s .ni).Has v := by
  obtain ⟨rfl, hx⟩ := h
  induction x using EReal.rec with
  | bot => exact Or.inr (V5.Step.erealValue_bot)
  | coe r =>
    rw [erealValue_coe]
    exact Or.inl ⟨V5.Core.clean_float r, r, V5.Core.readEReal_float r⟩
  | top => exact absurd rfl hx

theorem alpha_168 (c m mx : Value) : ∃ b, Lib.alphaVal c m mx 168 = .pred b := by
  simp [Lib.alphaVal, Function.update, Lib.alphaIn, Ref.Vals.opndVal]

/-- **The exponent window's inputs are exact.** -/
theorem expInX_of {V : Nat → Value} {xs : Nat → EReal} {c m mx : Value} {sc : ℝ}
    {mE xE : EReal} (hc : Ev c sc) (hpos : 0 < sc) (hm : Ev m mE) (hmx : Ev mx xE)
    (hV : ∀ r, (r = 168 ∨ r = 498 ∨ r = 1914 ∨ r = 1523) → V r = Lib.alphaVal c m mx r)
    (h499 : Ev (V 499) ((-sc : ℝ) : EReal)) (hs : ∀ r ∈ scoreRegs, Ev (V r) (xs r))
    (q179 : ∃ q, V 179 = .pred q) (q180 : ∃ q, V 180 = .pred q) :
    ExpInX V xs sc ((if Keep (alphaLog2 sc mE xE) then mE.toReal else mSafe xE) * (-sc)) := by
  obtain ⟨hmu, hp, -⟩ := alpha_exact hc hpos hm hmx
  have e1914 : V 1914 = m := by rw [hV 1914 (by simp), alphaVal_m]
  have e1523 : V 1523 = Lib.alphaVal c m mx 1523 := hV 1523 (by simp)
  obtain ⟨b, hb⟩ := alpha_168 c m mx
  have byt : (V 1523).bytes = 4 := by
    rw [e1523]
    obtain ⟨hcl, -⟩ := alpha_mu (c := c) (m := m) (ev_ni hmx)
    obtain ⟨h4, -⟩ := hcl
    exact h4
  refine ⟨hs, by rw [hV 498 (by simp), alphaVal_c]; exact hc, hpos, ?_, q179, q180⟩
  refine shift_ev hpos (by rw [e1914]; exact hm) (by rw [e1523]; exact hmu) byt
    (b := b) (by rw [hV 168 (by simp), hb]) ?_ h499
  simpa only [hb, Ref.Vals.predOf] using hp

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.MExact -/

section

public section

/-! # The running maximum of the rounds is the fold's

With the words of the rounds exact (`Ev`), the words of the carried maximum (`mAfter`) are the
maxima of `SoftFold.run`: round `j` brings the maxima of the two halves of block `j`, whose
maximum is the block's. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open Ref.Vals (maxE okVal)
open PTX PTX.Proof PTX.Assumption PTX.Kernels.InklingRelDecode.Proof
open Lib.SoftFold Classical

set_option maxRecDepth 100000
noncomputable section

theorem ne_top_max {x y : EReal} (hx : x ≠ ⊤) (hy : y ≠ ⊤) : max x y ≠ ⊤ := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption

theorem ev_max3 {d a b c : Value} {x y z : EReal} (ha : Ev a x) (hb : Ev b y) (hc : Ev c z) :
    Ev (okVal d (maxE [a, b, c])) (max (max x y) z) := by
  have e : maxE [a, b, c] = pure (erealValue .f32 (max (max x y) z)) := by
    unfold maxE
    simp only [Ref.Vals.idealMax, ha.read, hb.read, hc.read, bindRead]
  rw [e]
  exact ⟨rfl, ne_top_max (ne_top_max ha.2 hb.2) hc.2⟩

theorem mxWord_ev {m a b : Value} {mE aE bE : EReal} (hm : Ev m mE) (ha : Ev a aE)
    (hb : Ev b bE) : Ev (Lib.mxWord m a b) (max (max mE aE) bE) := by
  simp only [Lib.mxWord]
  exact ev_max3 hm ha hb

/-- **The carried maximum after a round**: the maximum or the new one, by the lazy test. -/
theorem mNext_ev {c m mx : Value} {sc : ℝ} {mE xE : EReal} (hc : Ev c sc) (hpos : 0 < sc)
    (hm : Ev m mE) (hmx : Ev mx xE) :
    Ev (Lib.mNext c m mx) (if Keep (alphaLog2 sc mE xE) then mE else xE) := by
  obtain ⟨-, hp, -⟩ := alpha_exact hc hpos hm hmx
  have e : Lib.mNext c m mx =
      if Ref.Vals.predOf (Lib.alphaVal c m mx 168) = true then m else mx := by
    simp only [Lib.mNext, Ref.Vals.opndVal, alphaVal_m, alphaVal_mx]
  rw [e]
  by_cases hk : Keep (alphaLog2 sc mE xE)
  · simp only [hp.mpr hk, hk, ite_true]; exact hm
  · simp only [mt hp.mp hk, hk, ite_false]; exact hmx

/-- One round of the carried maximum is a step of the fold when the words are the halves'. -/
theorem round_ev {c m a b : Value} {sc : ℝ} {st : St} {aE bE : EReal} {blk : List (ℝ × ℝ)}
    (hc : Ev c sc) (hpos : 0 < sc) (hm : Ev m st.m) (ha : Ev a aE) (hb : Ev b bE)
    (hmax : max aE bE = blockMax blk) :
    Ev (Lib.mNext c m (Lib.mxWord m a b)) (step sc blk st).m := by
  have h := mxWord_ev hm ha hb
  rw [max_assoc, hmax] at h
  have := mNext_ev hc hpos hm h
  simpa only [step] using this

/-- **The carried maximum after the rounds is the fold's.** -/
theorem mAfter_ev {c : Value} {sc : ℝ} (hc : Ev c sc) (hpos : 0 < sc) :
    ∀ (ps : List (Value × Value)) (bs : List (List (ℝ × ℝ))),
      List.Forall₂ (fun p blk => ∃ aE bE, Ev p.1 aE ∧ Ev p.2 bE ∧ max aE bE = blockMax blk) ps bs →
      Ev (mAfter c ps) (Lib.SoftFold.run sc bs).m := by
  have key : ∀ (ps : List (Value × Value)) (bs : List (List (ℝ × ℝ))) (m : Value) (st : St),
      Ev m st.m →
      List.Forall₂ (fun p blk => ∃ aE bE, Ev p.1 aE ∧ Ev p.2 bE ∧ max aE bE = blockMax blk) ps bs →
      Ev (ps.foldl (fun m p => Lib.mNext c m (Lib.mxWord m p.1 p.2)) m)
        (bs.foldl (fun st blk => step sc blk st) st).m := by
    intro ps bs m st hm h
    induction h generalizing m st with
    | nil => exact hm
    | cons hp _ ih =>
      obtain ⟨aE, bE, ha, hb, hmax⟩ := hp
      exact ih _ _ (round_ev hc hpos hm ha hb hmax)
  intro ps bs h
  exact key ps bs _ ⟨⊥, 0, 0⟩ ev_bot h

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.LExact -/

section

public section

/-! # The running sum of the rounds is the fold's

The sum a lane carries (register 1915) takes, at pc 950, the fused product of its old value, the
rescale factor and the round's sum (register 1531, the lane's own sum and its partner's, added at
pc 2235). On exact words, the carried maximum and sum after the rounds are `SoftFold.run`'s. A
round's words are `Lib.Rw`: the halves' maxima and the two sums. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open Ref.Vals (floatE fmaI okVal)
open PTX.V5.Step (addEReal_coe erealValue_coe mulEReal_coe)
open PTX.V5.Core (b32)
open PTX PTX.Proof PTX.Assumption PTX.Kernels.InklingRelDecode.Proof
open Lib.SoftFold Classical

set_option maxRecDepth 100000
noncomputable section

theorem lmAfter_fst (c : Value) (rs : List Lib.Rw) :
    (Lib.lmAfter c rs).1 = mAfter c (rs.map fun w => (w.a, w.b)) := by
  have key : ∀ (rs : List Lib.Rw) (p : Value × Value),
      (rs.foldl (Lib.lmNext c) p).1 = (rs.map fun w => (w.a, w.b)).foldl
        (fun m q => Lib.mNext c m (Lib.mxWord m q.1 q.2)) p.1 := by
    intro rs
    induction rs with
    | nil => intro p; rfl
    | cons w rs ih => intro p; exact ih _
  exact key rs _

theorem ev_fma_rr {fz : Bool} {d a b c : Value} {x y z : ℝ} (ha : Rd a x) (hb : Rd b y)
    (hc : Rd c z) : Ev (okVal d (floatE (fmaI .rn fz) [a, b, c])) ((x * y + z : ℝ) : EReal) := by
  have h : (mulEReal (x : EReal) (y : EReal)).bind (addEReal · (z : EReal)) =
      some (((x * y + z : ℝ)) : EReal) := by
    rw [mulEReal_coe, Option.bind_some, addEReal_coe]
  refine ⟨?_, EReal.coe_ne_top _⟩
  rw [Lib.okVal_ok (Lib.fmaE_reads ha hb hc h), erealValue_coe]

/-- The sum of the lane's and its partner's sums, fused with the old sum and the factor. -/
theorem lNext_ev {l f s r : Value} {x y u w : ℝ} (hl : Rd l x) (hf : Rd f y) (hs : Ev s (u : EReal))
    (hr : Ev r (w : EReal)) : Ev (Lib.lNext l f s r) ((x * y + (u + w) : ℝ) : EReal) := by
  have hsum := ev_add (fz := false) (d := b32 0) hs hr
  rw [Lib.lNext, Lib.lStep_flow, Lib.psWord_flow]
  exact ev_fma_rr hl hf hsum.read

theorem lmNext_ev {c : Value} {sc : ℝ} (hc : Ev c sc) (hpos : 0 < sc) {p : Value × Value}
    {st : St} {w : Lib.Rw} {blk : List (ℝ × ℝ)} (hm : Ev p.1 st.m) (hl : Rd p.2 (st.l : EReal))
    (h : Lib.RoundOk sc st w blk) :
    Ev (Lib.lmNext c p w).1 (step sc blk st).m ∧
      Rd (Lib.lmNext c p w).2 ((step sc blk st).l : EReal) := by
  obtain ⟨aE, bE, u, v, ha, hb, hmax, hs, hr, hsum⟩ := h
  refine ⟨round_ev hc hpos hm ha hb hmax, ?_⟩
  have hmx := mxWord_ev hm ha hb
  rw [max_assoc, hmax] at hmx
  obtain ⟨-, hk, hal⟩ := alpha_exact hc hpos hm hmx
  have := (lNext_ev hl hal hs hr).read
  rw [Lib.step_l, ← hsum]
  exact this

/-- **The carried maximum and sum after the rounds are the fold's.** -/
theorem lmAfter_ev {c : Value} {sc : ℝ} (hc : Ev c sc) (hpos : 0 < sc) :
    ∀ (rs : List Lib.Rw) (bs : List (List (ℝ × ℝ))) (p : Value × Value) (st : St),
      Ev p.1 st.m → Rd p.2 (st.l : EReal) →
      (∀ j st', j < rs.length → st' = (bs.take j).foldl (fun s b => step sc b s) st →
        ∀ w blk, rs[j]? = some w → bs[j]? = some blk → Lib.RoundOk sc st' w blk) →
      rs.length = bs.length →
      Ev (rs.foldl (Lib.lmNext c) p).1 (bs.foldl (fun s b => step sc b s) st).m ∧
      Rd (rs.foldl (Lib.lmNext c) p).2 ((bs.foldl (fun s b => step sc b s) st).l : EReal) := by
  intro rs
  induction rs with
  | nil =>
    intro bs p st hm hl _ hlen
    obtain rfl : bs = [] := List.length_eq_zero_iff.mp hlen.symm
    exact ⟨hm, hl⟩
  | cons w rs ih =>
    intro bs p st hm hl h hlen
    obtain ⟨blk, bs, rfl⟩ : ∃ blk bs', bs = blk :: bs' := by
      cases bs with
      | nil => simp at hlen
      | cons b bs => exact ⟨b, bs, rfl⟩
    have h0 := h 0 st (by simp) rfl w blk rfl rfl
    obtain ⟨hm1, hl1⟩ := lmNext_ev hc hpos hm hl h0
    refine ih bs _ _ hm1 hl1 (fun j st' hj he w' blk' hw hb => ?_) (by simpa using hlen)
    exact h (j + 1) st' (by simpa using hj) (by simpa using he) w' blk' hw hb

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.W1Pair -/

section

public section

/-! # Pairs of exact words

`PE v x y`: the 64-bit pair `v` splits into the exact words of `x` and `y`. The join of two exact
words is one, and the packed fused multiply-add of exact pairs is the pair of the exact results. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open Ref.Vals (okVal)
open PTX.V5.Step (addEReal_coe erealValue_coe mulEReal_coe)
open PTX PTX.Proof PTX.Assumption

noncomputable section

@[expose] def PE (v : Value) (x y : EReal) : Prop :=
  ∃ a b, splitValue 64 v = (a, b) ∧ Ev a x ∧ Ev b y

theorem clean_ev {v : Value} {x : EReal} (h : Ev v x) : V5.Core.Clean v := by
  obtain ⟨rfl, hx⟩ := h
  induction x using EReal.rec with
  | bot => rw [V5.Step.erealValue_bot]; exact ⟨rfl, nofun, by intro w y h; cases h; decide⟩
  | top => exact absurd rfl hx
  | coe r => rw [erealValue_coe]; exact ⟨rfl, nofun, nofun⟩

theorem pe_join {a b : Value} {x y : EReal} (ha : Ev a x) (hb : Ev b y) :
    PE (joinValue a b) x y :=
  ⟨a, b, split_join_clean (clean_ev ha) (clean_ev hb), ha, hb⟩

theorem PE.read {v : Value} {x y : EReal} (h : PE v x y) :
    V5.Step.readPairV v = some (.ok (x, y)) := by
  obtain ⟨a, b, e, ha, hb⟩ := h
  exact Lib.pairRead_of_reads (by rw [e]; exact ha.read) (by rw [e]; exact hb.read)

theorem pe_fma2 {d a b c : Value} {x0 x1 y0 y1 z0 z1 : ℝ} (ha : PE a x0 x1) (hb : PE b y0 y1)
    (hc : PE c z0 z1) :
    PE (okVal d (Gen.biasFma a b c)) ((x0 * y0 + z0 : ℝ) : EReal) ((x1 * y1 + z1 : ℝ) : EReal) := by
  have e := Lib.fma2E_reads (w0 := ((x0 * y0 + z0 : ℝ) : EReal))
    (w1 := ((x1 * y1 + z1 : ℝ) : EReal))
    ha.read hb.read hc.read (by rw [mulEReal_coe, Option.bind_some, addEReal_coe])
    (by rw [mulEReal_coe, Option.bind_some, addEReal_coe])
  rw [Lib.okVal_ok e]
  exact ⟨_, _, rfl, ⟨rfl, EReal.coe_ne_top _⟩, ⟨rfl, EReal.coe_ne_top _⟩⟩

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.W1Max -/

section

public section

/-! # The first window's maximum on exact scores

The last run of the first window (`runM`) takes the maximum of the 64 scores of the 32 pairs
(registers 2447 to 2478). When each score is the exact word of `xs i` (no `+inf`), register 1520
is the exact word of the maximum. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open Ref.Vals (maxE okVal)
open PTX PTX.Proof PTX.Assumption

set_option maxRecDepth 100000
noncomputable section

theorem ev_max2 {d a b : Value} {x y : EReal} (ha : Ev a x) (hb : Ev b y) :
    Ev (okVal d (maxE [a, b])) (max x y) := by
  have e : maxE [a, b] = pure (erealValue .f32 (max x y)) := by
    unfold maxE
    simp only [Ref.Vals.idealMax, ha.read, hb.read, bindRead]
  rw [e]
  exact ⟨rfl, ne_top_max ha.2 hb.2⟩

/-- The pairs the maximum reads: the exact words of `xs`. -/
@[expose] def PairsEv (W : Nat → Value) (xs : Nat → EReal) : Prop :=
  ∀ r, 2447 ≤ r → r < 2479 → PE (W r) (xs (2 * (r - 2447))) (xs (2 * (r - 2447) + 1))

theorem ev_of_eq {v : Value} {x y : EReal} (h : Ev v x) (e : x = y) : Ev v y := e ▸ h

/-- The maximum of the first `n` scores. -/
@[expose] def maxOf (xs : Nat → EReal) (n : Nat) : EReal := (Finset.range n).sup xs

theorem leaf1 {W : Nat → Value} {xs : Nat → EReal} (h : PairsEv W xs) {r : Nat}
    (h1 : 2447 ≤ r) (h2 : r < 2479) :
    Ev (splitValue 64 (W r)).1 (xs (2 * (r - 2447))) := by
  obtain ⟨a, b, e, ha, hb⟩ := h r h1 h2
  rw [e]
  exact ha

theorem leaf2 {W : Nat → Value} {xs : Nat → EReal} (h : PairsEv W xs) {r : Nat}
    (h1 : 2447 ≤ r) (h2 : r < 2479) :
    Ev (splitValue 64 (W r)).2 (xs (2 * (r - 2447) + 1)) := by
  obtain ⟨a, b, e, ha, hb⟩ := h r h1 h2
  rw [e]
  exact hb

private theorem ev_scoreMax2 {d a b : Value} {x y : EReal} (ha : Ev a x) (hb : Ev b y) :
    Ev (Ref.Vals.okVal d (Ref.Vals.maxE [a, b])) (max x y) := by
  exact ev_max2 ha hb

private theorem ev_scoreMax3 {d a b c : Value} {x y z : EReal}
    (ha : Ev a x) (hb : Ev b y) (hc : Ev c z) :
    Ev (Ref.Vals.okVal d (Ref.Vals.maxE [a, b, c])) (max (max x y) z) := by
  exact ev_max3 ha hb hc

theorem m_exact {W : Nat → Value} {xs : Nat → EReal} (h : PairsEv W xs) :
    Ev (runM.V' W 1520) (maxOf xs 64) := by
  show Ev (Gen.w1m_v1837 W) _
  obtain ⟨x, hx, e⟩ : ∃ x, Ev (Gen.w1m_v1837 W) x ∧ x = maxOf xs 64 :=
    ⟨_, by
    repeat' first
      | (apply leaf1 h <;> omega)
      | (apply leaf2 h <;> omega)
      | apply ev_scoreMax3 | apply ev_scoreMax2, by
    refine le_antisymm ?_ (Finset.sup_le fun i hi => ?_)
    · simp only [maxOf, max_le_iff]
      repeat' constructor
      all_goals exact Finset.le_sup (f := xs) (Finset.mem_range.2 (by norm_num))
    · have : i < 64 := Finset.mem_range.1 hi
      interval_cases i <;> simp only [Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd, le_max_iff,
        le_refl, true_or, or_true]⟩
  exact e ▸ hx

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.IntWord -/

section

public section

/-! # 32-bit integer words and the predicate select

`w32 z` is the 32-bit word of the integer `z`. The adds and subtracts of the first window's mask
run (pcs 1467 to 1755) act on such words as on integers, a compare with an immediate reads the
word's signed value, and `selp` with the `-inf` immediate gives the word or `-inf`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof PTX.Assumption

set_option maxRecDepth 100000
noncomputable section

/-- The 32-bit word of an integer. -/
@[expose] def w32 (z : ℤ) : Value := .bits 32 (truncBits 32 (BitVec.ofInt 64 z))

theorem toNat_w (z : ℤ) : (truncBits 32 (BitVec.ofInt 64 z)).toNat = (z % 2 ^ 32).toNat := by
  unfold truncBits
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  have : (2:ℕ) ^ 64 = 2^32 * 2^32 := by norm_num
  have h2 : (0:ℤ) ≤ z % 2 ^ 64 := Int.emod_nonneg _ (by norm_num)
  have h3 : (z % 2 ^ 64) % 2 ^ 32 = z % 2 ^ 32 := Int.emod_emod_of_dvd _ (by norm_num)
  have h4 : 0 ≤ z % 2 ^ 32 := Int.emod_nonneg _ (by norm_num)
  have h5 : z % 2 ^ 32 < 2 ^ 32 := Int.emod_lt_of_pos _ (by norm_num)
  have h6 : z % 2 ^ 64 < 2 ^ 64 := Int.emod_lt_of_pos _ (by norm_num)
  omega

theorem toSigned_w {z : ℤ} (h1 : -2 ^ 31 ≤ z) (h2 : z < 2 ^ 31) :
    toSigned 32 (truncBits 32 (BitVec.ofInt 64 z)) = z := by
  unfold toSigned
  have : (truncBits 32 (BitVec.ofInt 64 z)).toNat % 2 ^ 32 = (z % 2 ^ 32).toNat := by
    rw [toNat_w]
    have h4 : 0 ≤ z % 2 ^ 32 := Int.emod_nonneg _ (by norm_num)
    have h5 : z % 2 ^ 32 < 2 ^ 32 := Int.emod_lt_of_pos _ (by norm_num)
    omega
  rw [this]
  have h4 : 0 ≤ z % 2 ^ 32 := Int.emod_nonneg _ (by norm_num)
  have h5 : z % 2 ^ 32 < 2 ^ 32 := Int.emod_lt_of_pos _ (by norm_num)
  dsimp only
  split_ifs with h <;> omega

theorem trunc_add (x y : ℤ) : truncBits 32 (truncBits 32 (BitVec.ofInt 64 x) +
    truncBits 32 (BitVec.ofInt 64 y)) = truncBits 32 (BitVec.ofInt 64 (x + y)) := by
  apply BitVec.eq_of_toNat_eq
  have hx := toNat_w x
  have hy := toNat_w y
  have hxy := toNat_w (x + y)
  generalize truncBits 32 (BitVec.ofInt 64 x) = A at *
  generalize truncBits 32 (BitVec.ofInt 64 y) = B at *
  rw [hxy]
  unfold truncBits
  rw [BitVec.toNat_ofNat, BitVec.toNat_add, hx, hy]
  have h4 : 0 ≤ x % 2 ^ 32 := Int.emod_nonneg _ (by norm_num)
  have h5 : 0 ≤ y % 2 ^ 32 := Int.emod_nonneg _ (by norm_num)
  have h6 : x % 2 ^ 32 < 2 ^ 32 := Int.emod_lt_of_pos _ (by norm_num)
  have h7 : y % 2 ^ 32 < 2 ^ 32 := Int.emod_lt_of_pos _ (by norm_num)
  have h8 : (x + y) % 2 ^ 32 = ((x % 2 ^ 32) + (y % 2 ^ 32)) % 2 ^ 32 := by
    rw [Int.add_emod]
  omega

theorem trunc_idem (z : ℤ) :
    truncBits 32 (truncBits 32 (BitVec.ofInt 64 z)) = truncBits 32 (BitVec.ofInt 64 z) := by
  apply BitVec.eq_of_toNat_eq
  have h := toNat_w z
  generalize truncBits 32 (BitVec.ofInt 64 z) = A at *
  rw [h]
  unfold truncBits
  rw [BitVec.toNat_ofNat, h]
  have h4 : 0 ≤ z % 2 ^ 32 := Int.emod_nonneg _ (by norm_num)
  have h5 : z % 2 ^ 32 < 2 ^ 32 := Int.emod_lt_of_pos _ (by norm_num)
  omega

theorem trunc_sub (x y : ℤ) : truncBits 32 (truncBits 32 (BitVec.ofInt 64 x) -
    truncBits 32 (BitVec.ofInt 64 y)) = truncBits 32 (BitVec.ofInt 64 (x - y)) := by
  apply BitVec.eq_of_toNat_eq
  have hx := toNat_w x
  have hy := toNat_w y
  have hxy := toNat_w (x - y)
  generalize truncBits 32 (BitVec.ofInt 64 x) = A at *
  generalize truncBits 32 (BitVec.ofInt 64 y) = B at *
  rw [hxy]
  unfold truncBits
  rw [BitVec.toNat_ofNat, BitVec.toNat_sub, hx, hy]
  have h4 : 0 ≤ x % 2 ^ 32 := Int.emod_nonneg _ (by norm_num)
  have h5 : 0 ≤ y % 2 ^ 32 := Int.emod_nonneg _ (by norm_num)
  have h6 : x % 2 ^ 32 < 2 ^ 32 := Int.emod_lt_of_pos _ (by norm_num)
  have h7 : y % 2 ^ 32 < 2 ^ 32 := Int.emod_lt_of_pos _ (by norm_num)
  have h8 : (x - y) % 2 ^ 32 = ((x % 2 ^ 32) - (y % 2 ^ 32)) % 2 ^ 32 := by
    rw [Int.sub_emod]
  omega

theorem add_w (x y : ℤ) :
    Gen.valOrZero (Gen.addColumns (w32 x) (w32 y)) = w32 (x + y) := by
  simp [Gen.addColumns, Gen.word32, w32, Gen.valOrZero, Ref.Vals.okVal, bind, Except.bind,
    pure, Except.pure, trunc_idem, trunc_add]

theorem sub_w (x y : ℤ) :
    Gen.valOrZero (Gen.subColumns (w32 x) (w32 y)) = w32 (x - y) := by
  simp [Gen.subColumns, Gen.word32, w32, Gen.valOrZero, Ref.Vals.okVal, bind, Except.bind,
    pure, Except.pure, trunc_idem, trunc_sub]

/-- The signed value of the 32-bit word of an integer. -/
@[expose] def sg (z : ℤ) : ℤ := toSigned 32 (truncBits 32 (BitVec.ofInt 64 z))

theorem sg_eq {z : ℤ} (h1 : -2 ^ 31 ≤ z) (h2 : z < 2 ^ 31) : sg z = z := toSigned_w h1 h2

theorem setp_gt_w (z : ℤ) :
    Gen.valOrZero (Gen.compareWords .gt .s (w32 z) (Gen.immWord (-1))) =
      .pred (decide (0 ≤ sg z)) := by
  have hm : sg (-1) = -1 := sg_eq (by norm_num) (by norm_num)
  simp only [Gen.compareWords, Gen.word32, w32, Gen.valOrZero, Ref.Vals.okVal,
    bind, Except.bind, pure, Except.pure, trunc_idem, compare]
  change Value.pred (decide (sg (-1) < sg z)) = _
  rw [hm]
  exact congrArg Value.pred (decide_eq_decide.mpr (by omega))

theorem setp_lt_w (z : ℤ) :
    Gen.valOrZero (Gen.compareWords .lt .s (w32 z) (Gen.immWord 0)) =
      .pred (decide (sg z < 0)) := by
  have hm : sg 0 = 0 := sg_eq (by norm_num) (by norm_num)
  simp only [Gen.compareWords, Gen.word32, w32, Gen.valOrZero, Ref.Vals.okVal,
    bind, Except.bind, pure, Except.pure, trunc_idem, compare]
  change Value.pred (decide (sg z < sg 0)) = _
  rw [hm]

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.W1Bias -/

section

public section

/-! # The bias run on exact scores

The bias run of the first window (`runA`, pcs 1303 to 1465) adds the bias to the score pairs:
score pair `2447 + i` becomes `bias * (1 / scale) + S` on its two columns, the bias halves of the
pack `1916 + i` widened from `bf16`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof PTX.Assumption

set_option maxRecDepth 100000
noncomputable section

/-- **What the bias run reads, exactly**: the scores `S`, the biases `β` (as `bf16` halves of the
packs) and the reciprocal `isc` of the scale. -/
structure BiasIn (V : Nat → Value) (S β : Nat → ℝ) (isc : ℝ) : Prop where
  score : ∀ r, 2447 ≤ r → r < 2479 →
    PE (V r) ((S (2 * (r - 2447)) : ℝ) : EReal) ((S (2 * (r - 2447) + 1) : ℝ) : EReal)
  lo : ∀ r, 1916 ≤ r → r < 1948 →
    readEReal .bf16 (splitValue 32 (V r)).1 = some (.ok ((β (2 * (r - 1916)) : ℝ) : EReal))
  hi : ∀ r, 1916 ≤ r → r < 1948 →
    readEReal .bf16 (splitValue 32 (V r)).2 = some (.ok ((β (2 * (r - 1916) + 1) : ℝ) : EReal))
  step : PE (V 1960) (isc : EReal) (isc : EReal)

theorem BiasIn.lo' {V S β isc} (h : BiasIn V S β isc) {r : Nat} (h1 : 1916 ≤ r) (h2 : r < 1948) :
    readEReal .bf16 (splitValue 32 (V r)).1 = some (.ok ((β (2 * (r - 1916)) : ℝ) : EReal)) :=
  h.lo r h1 h2

theorem BiasIn.hi' {V S β isc} (h : BiasIn V S β isc) {r : Nat} (h1 : 1916 ≤ r) (h2 : r < 1948) :
    readEReal .bf16 (splitValue 32 (V r)).2 =
      some (.ok ((β (2 * (r - 1916) + 1) : ℝ) : EReal)) :=
  h.hi r h1 h2

/-- The score of a column after the bias. -/
@[expose] def biased (S β : Nat → ℝ) (isc : ℝ) (j : Nat) : ℝ := β j * isc + S j

theorem ev_widen {d h : Value} {b : ℝ}
    (e : readEReal .bf16 h = some (.ok (b : EReal))) :
    Ev (Ref.Vals.okVal d (Gen.widenBias h)) (b : EReal) := by
  have he : Gen.widenBias h = .ok (erealValue .f32 (b : EReal)) := by
    simp only [Gen.widenBias, e]
  rw [he]
  exact ⟨rfl, EReal.coe_ne_top _⟩

private theorem pe_biasFma {d a b c : Value} {x0 x1 y0 y1 z0 z1 : ℝ}
    (ha : PE a x0 x1) (hb : PE b y0 y1) (hc : PE c z0 z1) :
    PE (Ref.Vals.okVal d (Gen.biasFma a b c))
      ((x0 * y0 + z0 : ℝ) : EReal) ((x1 * y1 + z1 : ℝ) : EReal) := by
  exact pe_fma2 ha hb hc

theorem a_exact {V : Nat → Value} {S β : Nat → ℝ} {isc : ℝ} (h : BiasIn V S β isc) :
    ∀ r, 2447 ≤ r → r < 2479 → PE (runA.V' V r) ((biased S β isc (2 * (r - 2447)) : ℝ) : EReal)
      ((biased S β isc (2 * (r - 2447) + 1) : ℝ) : EReal) := by
  intro r h1 h2
  have hm : r ∈ runA.outs := by
    have : ∀ r, 2447 ≤ r → r < 2479 → r ∈ runA.outs := by decide +kernel
    exact this r h1 h2
  refine V'_out runA runA_ok (P := fun r v => 2447 ≤ r → r < 2479 →
    PE v ((biased S β isc (2 * (r - 2447)) : ℝ) : EReal)
      ((biased S β isc (2 * (r - 2447) + 1) : ℝ) : EReal)) ?_ hm h1 h2
  intro p hp
  change p ∈ Gen.w1a_facts6 V at hp
  simp only [Gen.w1a_facts6, List.mem_cons, List.not_mem_nil, or_false] at hp
  repeat' (rcases hp with rfl | hp)
  all_goals first
    | (intro h1 h2; dsimp only at h1 h2; exfalso; omega)
    | (intro _ _
       dsimp only
       refine pe_biasFma (pe_join ?_ ?_) h.step (h.score _ (by omega) (by omega))
       · apply ev_widen; apply BiasIn.lo' h <;> omega
       · apply ev_widen; apply BiasIn.hi' h <;> omega)

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.MaskExact -/

section

public section

/-! # The mask runs on exact scores

The mask of the first window (`runB`, pcs 1467 to 1599, and `runC`, pcs 1600 to 1755) keeps the
score of column `c` of the thread's 64 when `cO + b + c <= P`, with `cO` the thread's column
offset (registers 1901), `b` the block's first key (1912) and `P` the last visible key (the
constants of registers 1961 to 1992 hold `P - 2u` and `P - 2u - 1`, the odd one of the first
pair as `cO - P`). The runs compute the signed 32-bit differences and select the score or `-inf`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof PTX.Assumption

set_option maxRecDepth 100000
noncomputable section

/-- The word is that of the integer. -/
@[expose] def IW (v : Value) (z : ℤ) : Prop := v = w32 z

/-- The difference column `c` is tested with (the odd column of the first pair is special). -/
@[expose] def zc (cO b P : ℤ) (c : Nat) : ℤ := if c = 1 then cO - P + b else P - c - (cO + b)

/-- Whether column `c` passes the test. -/
@[expose] def vis (cO b P : ℤ) (c : Nat) : Bool :=
  if c = 1 then decide (sg (zc cO b P 1) < 0) else decide (0 ≤ sg (zc cO b P c))

/-- The column a predicate register 98 to 133 tests. -/
@[expose] def colOfPred (p : Nat) : Nat := 62 - 2 * ((p - 98) / 2) + (p - 98) % 2

/-- The registers of the differences of the first 28 columns. -/
@[expose] def IsSub (r : Nat) : Prop :=
  r = 1014 ∨ r = 1015 ∨ r = 1018 ∨ (1021 ≤ r ∧ r ≤ 1066 ∧ (r - 1021) % 4 < 2)

instance : DecidablePred IsSub := fun r => by unfold IsSub; infer_instance

/-- The column a difference register belongs to. -/
@[expose] def colOfSub (r : Nat) : Nat :=
  if r = 1018 then 0 else if r = 1015 then 2 else if r = 1014 then 3
  else 2 * ((r - 1021) / 4) + (if (r - 1021) % 4 = 0 then 5 else 4)

/-- **What the mask runs read**: the column offset, the block's first key, the constants. -/
structure MaskIn (W : Nat → Value) (cO b P : ℤ) : Prop where
  col : IW (W 1901) cO
  base : IW (W 1912) b
  cst : ∀ u < 32, W (1961 + u) = joinValue (w32 (P - 2 * u))
    (w32 (if u = 0 then cO - P else P - 2 * u - 1))

theorem gt_p {x : Value} {z : ℤ} {b : Bool} (hx : IW x z) (hb : decide (0 ≤ sg z) = b) :
    Gen.valOrZero (Gen.compareWords .gt .s x (Gen.immWord (-1))) = .pred b := by
  rw [hx, setp_gt_w, hb]

theorem lt_p {x : Value} {z : ℤ} {b : Bool} (hx : IW x z) (hb : decide (sg z < 0) = b) :
    Gen.valOrZero (Gen.compareWords .lt .s x (Gen.immWord 0)) = .pred b := by
  rw [hx, setp_lt_w, hb]

theorem clean_w32 (z : ℤ) : V5.Core.Clean (w32 z) := by
  refine ⟨rfl, nofun, ?_⟩
  intro w x h
  have e : x = truncBits 32 (BitVec.ofInt 64 z) := (Value.bits.inj h).2.symm
  rw [e, toNat_w]
  have h5 : z % 2 ^ 32 < 2 ^ 32 := Int.emod_lt_of_pos _ (by norm_num)
  have h4 : 0 ≤ z % 2 ^ 32 := Int.emod_nonneg _ (by norm_num)
  omega

theorem lo_iw {W : Nat → Value} {cO b P : ℤ} (h : MaskIn W cO b P) {r : Nat} (h1 : 1961 ≤ r)
    (h2 : r < 1993) : IW (splitValue 64 (W r)).1 (P - 2 * ((r : ℤ) - 1961)) := by
  have e := h.cst (r - 1961) (by omega)
  rw [show 1961 + (r - 1961) = r by omega] at e
  rw [e, split_join_clean (clean_w32 _) (clean_w32 _)]
  unfold IW
  dsimp only
  congr 1
  omega

theorem hi_iw {W : Nat → Value} {cO b P : ℤ} (h : MaskIn W cO b P) {r : Nat} (h1 : 1961 ≤ r)
    (h2 : r < 1993) : IW (splitValue 64 (W r)).2
      (if r = 1961 then cO - P else P - 2 * ((r : ℤ) - 1961) - 1) := by
  have e := h.cst (r - 1961) (by omega)
  rw [show 1961 + (r - 1961) = r by omega] at e
  rw [e, split_join_clean (clean_w32 _) (clean_w32 _)]
  unfold IW
  dsimp only
  congr 1
  split_ifs <;> omega

theorem pe_lo {v : Value} {x y : EReal} (h : PE v x y) : Ev (splitValue 64 v).1 x := by
  obtain ⟨a, b, e, ha, -⟩ := h
  rw [e]; exact ha

theorem pe_hi {v : Value} {x y : EReal} (h : PE v x y) : Ev (splitValue 64 v).2 y := by
  obtain ⟨a, b, e, -, hb⟩ := h
  rw [e]; exact hb

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.W1Fin -/

section

public section

/-! # The first window's word on the paths without a mask

On the path that skips the bias (`pick96`) register 1520 at pc 1838 is the maximum of the scores;
on the path that adds the bias without a mask (`pick97`) it is the maximum of the biased scores. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof PTX.Assumption

set_option maxRecDepth 100000
noncomputable section

theorem vP_bias {V : Nat → Value} {x : Nat} (h1 : 1916 ≤ x) (h2 : x < 1948) : vP V x = V x :=
  V'_pass runP runP_ok (by decide +kernel) V h1 h2

theorem vP_score {V : Nat → Value} {x : Nat} (h1 : 2447 ≤ x) (h2 : x < 2479) : vP V x = V x :=
  V'_pass runP runP_ok (by decide +kernel) V h1 h2

theorem vP_step {V : Nat → Value} : vP V 1960 = V 1960 :=
  V'_pass runP runP_ok (lo := 1960) (hi := 1961) (by decide +kernel) V (by omega) (by omega)

theorem vT_score {W : Nat → Value} {x : Nat} (h1 : 2447 ≤ x) (h2 : x < 2479) :
    runT.V' W x = W x :=
  V'_pass runT runT_ok (by decide +kernel) W h1 h2

theorem fin96 {V : Nat → Value} {xs : Nat → EReal}
    (h : PairsEv V xs) (h96 : pick96 V = true) : Ev (vFin V 1520) (maxOf xs 64) := by
  have : vFin V 1520 = runM.V' (vP V) 1520 := by simp [vFin, h96, vS]
  rw [this]
  exact m_exact fun r h1 h2 => by rw [vP_score h1 h2]; exact h r h1 h2

theorem biasIn_vP {V : Nat → Value} {S β : Nat → ℝ} {isc : ℝ} (h : BiasIn V S β isc) :
    BiasIn (vP V) S β isc :=
  { score := fun r h1 h2 => by rw [vP_score h1 h2]; exact h.score r h1 h2
    lo := fun r h1 h2 => by rw [vP_bias h1 h2]; exact h.lo r h1 h2
    hi := fun r h1 h2 => by rw [vP_bias h1 h2]; exact h.hi r h1 h2
    step := by rw [vP_step]; exact h.step }

theorem fin97 {V : Nat → Value} {S β : Nat → ℝ} {isc : ℝ} (h : BiasIn V S β isc)
    (h96 : pick96 V = false) (h97 : pick97 V = true) :
    Ev (vFin V 1520) (maxOf (fun j => ((biased S β isc j : ℝ) : EReal)) 64) := by
  have : vFin V 1520 = runM.V' (runT.V' (vA V)) 1520 := by simp [vFin, h96, h97, vU]
  rw [this]
  exact m_exact fun r h1 h2 => by rw [vT_score h1 h2]; exact a_exact (biasIn_vP h) r h1 h2

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.MaskB -/

section

public section

/-! # The differences run of the mask

The run of pcs 1467 to 1599 writes, for each of the 64 columns of the thread, either the predicate
of the column's test (columns 28 to 63) or the signed difference the next run tests (the others). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof PTX.Assumption

set_option maxRecDepth 100000
noncomputable section

/-- **What the run writes**: the predicates and the differences. -/
@[expose] def BOut (cO b P : ℤ) (r : Nat) (v : Value) : Prop :=
  (98 ≤ r → r < 134 → v = .pred (vis cO b P (colOfPred r))) ∧
  (IsSub r → IW v (zc cO b P (colOfSub r))) ∧ (r = 1139 → IW v (zc cO b P 1))

theorem iw_of {v : Value} {z z' : ℤ} (h : IW v z) (e : z = z') : IW v z' := e ▸ h

theorem addColumns_iw {x y : Value} {p q : ℤ} (hx : IW x p) (hy : IW y q) :
    IW (Gen.valOrZero (Gen.addColumns x y)) (p + q) := by
  rw [hx, hy]
  exact add_w p q

theorem subColumns_iw {x y : Value} {p q : ℤ} (hx : IW x p) (hy : IW y q) :
    IW (Gen.valOrZero (Gen.subColumns x y)) (p - q) := by
  rw [hx, hy]
  exact sub_w p q

private theorem columnGeZero {x : Value} {z : ℤ} {q : Bool}
    (hx : IW x z) (hq : decide (0 ≤ sg z) = q) :
    Gen.valOrZero (Gen.compareWords .gt .s x (Gen.immWord (-1))) = .pred q :=
  gt_p hx hq

theorem mask_b {W : Nat → Value} {cO b P : ℤ} (m : MaskIn W cO b P) {r : Nat}
    (hr : r ∈ runB.outs) : BOut cO b P r (runB.V' W r) := by
  refine V'_out runB runB_ok (P := BOut cO b P) (fun p hp => ?_) hr
  change p ∈ Gen.w1b_facts5 W at hp
  simp only [Gen.w1b_facts5, List.mem_cons, List.not_mem_nil, or_false] at hp
  repeat' (rcases hp with rfl | hp)
  all_goals refine ⟨fun h1 h2 => ?_, fun h1 => ?_, fun h => ?_⟩
  all_goals dsimp only at *
  all_goals try (exfalso; first | omega | (simp only [IsSub] at *; omega))
  all_goals first
    | (apply columnGeZero
       · repeat' first
           | apply subColumns_iw | apply addColumns_iw | exact m.col | exact m.base
           | apply lo_iw m | apply hi_iw m | decide
       · simp only [vis, zc, colOfPred]
         first | (norm_num; done) | (norm_num; ring_nf))
    | (apply iw_of
       · repeat' first
           | apply subColumns_iw | apply addColumns_iw | exact m.col | exact m.base
           | apply lo_iw m | apply hi_iw m | decide
       · simp only [zc, colOfSub]
         first | (norm_num; done) | (norm_num; omega))

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.MaskC -/

section

public section

/-! # The select run of the mask

The run of pcs 1600 to 1755 replaces the score of each column by `-inf` unless its test passed. On
exact scores `xs` and the differences and predicates the previous run left, the pairs are exact
pairs of the scores of the columns that pass (`vis`) and `-inf`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.V5.Step (erealValue_coe)
open PTX PTX.Proof PTX.Assumption

set_option maxRecDepth 100000
noncomputable section

private theorem maskScore_ev {p w : Value} {q : Bool} {x : EReal}
    (hp : p = .pred q) (hw : Ev w x) :
    Ev (Gen.valOrZero (Gen.maskScore w p)) (if q then x else ⊥) := by
  subst p
  cases q
  · exact ev_bot
  · have hb : w.bytes = 4 := by
      obtain ⟨rfl, hx⟩ := hw
      induction x using EReal.rec with
      | bot => rw [V5.Step.erealValue_bot]; rfl
      | coe a => rw [erealValue_coe]; rfl
      | top => exact absurd rfl hx
    simpa [Gen.maskScore, pure, Except.pure, Ref.Vals.okVal, hb] using hw

private theorem maskGt {x : Value} {z : ℤ} {q : Bool}
    (hx : IW x z) (hq : decide (0 ≤ sg z) = q) :
    Gen.valOrZero (Gen.compareWords .gt .s x (Gen.immWord (-1))) = .pred q :=
  gt_p hx hq

private theorem maskLt {x : Value} {z : ℤ} {q : Bool}
    (hx : IW x z) (hq : decide (sg z < 0) = q) :
    Gen.valOrZero (Gen.compareWords .lt .s x (Gen.immWord 0)) = .pred q :=
  lt_p hx hq

/-- **The select run on exact scores.** -/
theorem mask_c {V : Nat → Value} {cO b P : ℤ} {xs : Nat → EReal}
    (hs : ∀ r, IsSub r → IW (V r) (zc cO b P (colOfSub r))) (h1139 : IW (V 1139) (zc cO b P 1))
    (hp : ∀ r, 98 ≤ r → r < 134 → V r = .pred (vis cO b P (colOfPred r)))
    (hx : PairsEv V xs) : PairsEv (runC.V' V) (fun c => if vis cO b P c then xs c else ⊥) := by
  intro r h1 h2
  have hm : r ∈ runC.outs := by
    have : ∀ r, 2447 ≤ r → r < 2479 → r ∈ runC.outs := by decide +kernel
    exact this r h1 h2
  refine V'_out runC runC_ok (P := fun r v => 2447 ≤ r → r < 2479 →
    PE v ((fun c => if vis cO b P c then xs c else ⊥) (2 * (r - 2447)))
      ((fun c => if vis cO b P c then xs c else ⊥) (2 * (r - 2447) + 1))) ?_ hm h1 h2
  intro p hq
  change p ∈ Gen.w1c_facts5 V at hq
  simp only [Gen.w1c_facts5, List.mem_cons, List.not_mem_nil, or_false] at hq
  repeat' (rcases hq with rfl | hq)
  all_goals
    intro _ _
    dsimp only
    refine pe_join ?_ ?_ <;> apply maskScore_ev
    all_goals first
      | exact pe_lo (hx _ (by norm_num) (by norm_num))
      | exact pe_hi (hx _ (by norm_num) (by norm_num))
      | exact hp _ (by norm_num) (by norm_num)
      | (apply maskGt
         · exact hs _ (by decide)
         · simp only [vis, zc, colOfSub]
           norm_num)
      | (apply maskLt
         · exact h1139
         · rfl)

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.MaskFin -/

section

public section

/-! # The first window's maximum on the masked path

On the path that adds the bias and masks, register 1520 at pc 1838 is the exact maximum of the
biased scores of the columns whose key is visible: `cO + b + c <= P`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof PTX.Assumption

set_option maxRecDepth 100000
noncomputable section

/-- **The test is the key comparison** on 32-bit words that do not wrap. -/
theorem vis_iff {cO b P : ℤ} (h0 : 0 ≤ cO) (h1 : 0 ≤ b) (h2 : cO + b + 64 ≤ 2 ^ 31) (h3 : 0 ≤ P)
    (h4 : P < 2 ^ 31) {c : Nat} (hc : c < 64) : vis cO b P c = decide (cO + b + c ≤ P) := by
  unfold vis zc
  by_cases e : c = 1
  · subst e
    simp only [↓reduceIte, sg_eq (z := cO - P + b) (by omega) (by omega)]
    exact decide_eq_decide.mpr (by omega)
  · simp only [e, ↓reduceIte, sg_eq (z := P - c - (cO + b)) (by omega) (by omega)]
    exact decide_eq_decide.mpr (by omega)

theorem vB_score {W : Nat → Value} {x : Nat} (h1 : 2447 ≤ x) (h2 : x < 2479) :
    runB.V' W x = W x :=
  V'_pass runB runB_ok (by decide +kernel) W h1 h2

theorem isSub_out {r : Nat} (h : IsSub r) : r ∈ runB.outs := by
  have : ∀ r < 1067, IsSub r → r ∈ runB.outs := by decide +kernel
  exact this r (by unfold IsSub at h; omega) h

theorem pred_out {r : Nat} (h1 : 98 ≤ r) (h2 : r < 134) : r ∈ runB.outs := by
  have : ∀ r, 98 ≤ r → r < 134 → r ∈ runB.outs := by decide +kernel
  exact this r h1 h2

theorem mask_fin {V : Nat → Value} {S β : Nat → ℝ} {isc : ℝ} {cO b P : ℤ}
    (h : BiasIn V S β isc) (h96 : pick96 V = false) (h97 : pick97 V = false)
    (m : MaskIn (vA V) cO b P) :
    Ev (vFin V 1520) (maxOf (fun c => if vis cO b P c then ((biased S β isc c : ℝ) : EReal)
      else ⊥) 64) := by
  have e : vFin V 1520 = runM.V' (runT.V' (runC.V' (runB.V' (vA V)))) 1520 := by
    simp [vFin, h96, h97, vM]
  rw [e]
  have hB : PairsEv (runB.V' (vA V)) (fun c => ((biased S β isc c : ℝ) : EReal)) :=
    fun r h1 h2 => by rw [vB_score h1 h2]; exact a_exact (biasIn_vP h) r h1 h2
  have hC := mask_c (V := runB.V' (vA V)) (cO := cO) (b := b) (P := P)
    (fun r hr => (mask_b m (isSub_out hr)).2.1 hr)
    ((mask_b m (r := 1139) (by decide +kernel)).2.2 rfl)
    (fun r h1 h2 => (mask_b m (pred_out h1 h2)).1 h1 h2) hB
  exact m_exact fun r h1 h2 => by rw [vT_score h1 h2]; exact hC r h1 h2

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.MaskConst -/

section

public section

/-! # The constants the mask reads, from the entry

At the wait of the score load the registers the mask runs read are the column offset
(`t / 16 % 2 * 64` for thread `t`, register 1956 and its 32-bit copy 1901), the block's first key
(register 1912, `128 * (split + i * splits)`) and the 32 pairs of constants (registers 1961 to
1992) the setup code derives from the words past the first token (`P0`, register 482) and the
thread's token (register 496): `P = P0 + token`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open RegisterFacts (lookupD lookup_some)
open PTX.V5.Core (b32 b64)
open PTX PTX.Proof PTX.Assumption Control

set_option maxRecDepth 100000
noncomputable section
variable {e : Entry} {L : Launch} {g : Nat}

theorem en496 {V : Nat → Value} {t : Nat} (ht : t < 256) (h : V 462 = b32 t) :
    Gen.en_v583 V = b32 (token t) := by
  have : ∀ t < 256, Gen.en_v583 (fun r => if r = 462 then b32 t else b32 0) = b32 (token t) := by
    decide +kernel
  rw [← this t ht]
  simp only [Gen.en_v583, Gen.en_v582, Gen.en_v581, Gen.en_v580, Gen.en_v579, Gen.en_v578,
    Gen.en_v577, Gen.en_v576, h, ↓reduceIte]

theorem en798 {V : Nat → Value} {t : Nat} (ht : t < 256) (h : V 462 = b32 t) :
    Gen.en_v588 V = b32 (t / 16 % 2 * 64) := by
  have : ∀ t < 256, Gen.en_v588 (fun r => if r = 462 then b32 t else b32 0) =
      b32 (t / 16 % 2 * 64) := by decide +kernel
  rw [← this t ht]
  simp only [Gen.en_v588, Gen.en_v587, h, ↓reduceIte]

theorem add_imm_w (k x : ℤ) :
    Gen.valOrZero (Gen.addColumns (w32 x) (Gen.entryImm 32 k)) = w32 (x + k) :=
  addColumns_iw (q := k) rfl rfl

/-- The pair of two words of integers. -/
@[expose] def JW (v : Value) (x y : ℤ) : Prop := v = joinValue (w32 x) (w32 y)

theorem jw_join {a b : Value} {x y : ℤ} (ha : IW a x) (hb : IW b y) : JW (joinValue a b) x y := by
  rw [ha, hb]; rfl

theorem add_imm_iw {x : Value} {p : ℤ} (k : ℤ) (hx : IW x p) :
    IW (Gen.valOrZero (Gen.addColumns x (Gen.entryImm 32 k))) (p + k) :=
  addColumns_iw hx rfl

theorem io_cst {V : Nat → Value} {cO P : ℤ} (h810 : IW (V 810) P) (h811 : IW (V 811) (cO - P)) :
    ∀ p ∈ Gen.io_facts3 V, 1961 ≤ p.1 → p.1 < 1993 →
      JW p.2 (P - 2 * ((p.1 : ℤ) - 1961))
        (if p.1 = 1961 then cO - P else P - 2 * ((p.1 : ℤ) - 1961) - 1) := by
  intro p hp
  simp only [Gen.io_facts3, List.mem_cons, List.not_mem_nil, or_false] at hp
  repeat' (rcases hp with rfl | hp)
  all_goals first
    | (intro h1 h2; dsimp only at h1 h2; exfalso; omega)
    | (intro _ _
       dsimp only
       apply jw_join
       all_goals first
         | (refine iw_of h810 ?_; omega)
         | (refine iw_of h811 ?_; split_ifs <;> omega)
         | (refine iw_of (add_imm_iw _ h810) ?_; omega))


theorem g4_496 (ht : g % L.block < 256) : lookupD (G4 e L g) 496 = b32 (token (g % L.block)) := by
  have : lookupD (G4 e L g) 496 = Gen.en_v583 (lookupD (G0 e L g)) := by
    simp [G4, G3, G2, G1, lookupD, Gen.ng_facts1, Gen.e8_facts1, Gen.dv_facts1, Gen.en_facts1,
      List.lookup]
  rw [this]
  exact en496 ht (by simp [G0, lookupD])

theorem g4_798 (ht : g % L.block < 256) :
    lookupD (G4 e L g) 798 = b32 (g % L.block / 16 % 2 * 64) := by
  have : lookupD (G4 e L g) 798 = Gen.en_v588 (lookupD (G0 e L g)) := by
    simp [G4, G3, G2, G1, lookupD, Gen.ng_facts1, Gen.e8_facts1, Gen.dv_facts1, Gen.en_facts1,
      List.lookup]
  rw [this]
  exact en798 ht (by simp [G0, lookupD])

theorem g4_482 : lookupD (G4 e L g) 482 = e.prior := by
  simp [G4, G3, G2, G1, G0, lookupD, Gen.ng_facts1, Gen.e8_facts1, Gen.dv_facts1, Gen.en_facts1,
    List.lookup]


theorem b32_iw {n : Nat} (h : n < 2 ^ 32) : IW (b32 n) n := by
  unfold IW w32 b32
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [toNat_w]
  simp only [BitVec.toNat_ofNat]
  have h1 : ((n : ℤ) % 2 ^ 32).toNat = n := by omega
  rw [h1]
  omega

theorem g5_810 {P0 : ℤ} (hp : e.prior = w32 P0) (ht : g % L.block < 256) :
    IW (lookupD (G5 e L g) 810) (P0 + (token (g % L.block) : Nat)) := by
  have : lookupD (G5 e L g) 810 = Gen.ie_v814 (lookupD (G4 e L g)) := by
    simp [G5, lookupD, Gen.ie_facts1]
  rw [this]
  apply addColumns_iw
  · rw [g4_482]; exact hp
  · rw [g4_496 ht]; exact b32_iw (by unfold token row; omega)

theorem g5_811 {P0 : ℤ} (hp : e.prior = w32 P0) (ht : g % L.block < 256) :
    IW (lookupD (G5 e L g) 811)
      ((g % L.block / 16 % 2 * 64 : Nat) - (P0 + (token (g % L.block) : Nat))) := by
  have : lookupD (G5 e L g) 811 = Gen.ie_v815 (lookupD (G4 e L g)) := by
    simp [G5, lookupD, Gen.ie_facts1, List.lookup]
  rw [this]
  apply subColumns_iw
  · rw [g4_798 ht]; exact b32_iw (by omega)
  · apply addColumns_iw
    · rw [g4_482]; exact hp
    · rw [g4_496 ht]; exact b32_iw (by unfold token row; omega)

theorem derV_cst {P0 : ℤ} (hp : e.prior = w32 P0) (ht : g % L.block < 256) {r : Nat}
    (h1 : 1961 ≤ r) (h2 : r < 1993) :
    JW (derV e L g r) (P0 + (token (g % L.block) : Nat) - 2 * ((r : ℤ) - 1961))
      (if r = 1961 then ((g % L.block / 16 % 2 * 64 : Nat) : ℤ) - (P0 + (token (g % L.block) : Nat))
        else P0 + (token (g % L.block) : Nat) - 2 * ((r : ℤ) - 1961) - 1) := by
  have hk : r ∈ (Gen.io_facts3 (lookupD (G5 e L g))).map Prod.fst := by
    simp only [Gen.io_facts3, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false]
    omega
  obtain ⟨v, hv⟩ := lookup_some hk
  have e6 : derV e L g r = v := by
    simp [derV, G6, lookupD, lookup_app_left hv]
  have := io_cst (g5_810 hp ht) (g5_811 hp ht) (r, v) (mem_of_lookupK hv) h1 h2
  rw [e6]
  exact this


theorem w1V_1912 {d : D} (hs : d.c.site = .waitLd) :
    w1V e L g d 1912 = u32 ((e.split + d.c.i * e.splits) * 128) := by
  rw [w1V_eq hs (by decide +kernel)]
  unfold lookupD baseF
  simp only [lookup_append_eq, waitControlFacts, lookup_factsFrom]
  have h : 1912 ∈ waitControlRegs := by decide +kernel
  simp [h]
  simp [valueOf, scalarValue]

theorem w1V_1956 {d : D} (hs : d.c.site = .waitLd) :
    w1V e L g d 1956 = b64 (g % L.block / 16 % 2 * 64) := by
  rw [w1V_eq hs (by decide +kernel)]
  unfold lookupD baseF
  simp only [lookup_append_eq, waitControlFacts, lookup_factsFrom]
  have h : 1956 ∈ waitControlRegs := by decide +kernel
  simp [h]
  simp [valueOf, scalarValue]

theorem w1V_cst {d : D} (hs : d.c.site = .waitLd) {r : Nat} (h1 : 1961 ≤ r) (h2 : r < 1993) :
    w1V e L g d r = derV e L g r := by
  rw [w1V_eq hs (by simp only [kW1, List.mem_append, List.mem_range'_1]; omega)]
  unfold lookupD baseF
  simp only [lookup_append_eq, waitControlFacts, lookup_factsFrom]
  have h : r ∉ waitControlRegs := by
    have : ∀ r, 1961 ≤ r → r < 1993 → r ∉ waitControlRegs := by decide +kernel
    exact this r h1 h2
  have h' : r ∈ keysC := by
    simp only [keysC, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inr ⟨r - 1960, by omega, by omega⟩
  simp [dF, dFS, startF, pF, wF, wFS, hs, inRound, derF, lookup_factsFrom, h, h']
  simp only [List.lookup, beq_false_of_ne (show r ≠ 498 by omega),
    beq_false_of_ne (show r ≠ 1914 by omega), beq_false_of_ne (show r ≠ 482 by omega),
    beq_false_of_ne (show r ≠ 484 by omega), beq_false_of_ne (show r ≠ 483 by omega),
    beq_false_of_ne (show r ≠ 199 by omega), Option.getD_none]
theorem cvt_1901 (x : Nat) (v : Value) :
    IW (Ref.Vals.okVal v (Gen.narrowIndex (b64 x))) x := by
  have e : Gen.narrowIndex (b64 x) = .ok (.bits 32 (truncBits 32 (BitVec.ofNat 64 x))) := by
    simp only [Gen.narrowIndex, Gen.word64, b64, Except.map]
    have h64 : truncBits 64 (BitVec.ofNat 64 x) = BitVec.ofNat 64 x := by
      apply BitVec.eq_of_toNat_eq
      simp [truncBits, BitVec.toNat_ofNat]
    rw [h64]
  rw [e]
  unfold Ref.Vals.okVal IW w32
  congr 1

/-- **The mask's inputs at the wait of the score load.** -/
theorem maskIn_w1 {d : D} (hs : d.c.site = .waitLd) {P0 : ℤ} (hp : e.prior = w32 P0)
    (ht : g % L.block < 256) (hb : (e.split + d.c.i * e.splits) * 128 < 2 ^ 32) :
    MaskIn (vA (w1V e L g d)) ((g % L.block / 16 % 2 * 64 : Nat) : ℤ)
      (((e.split + d.c.i * e.splits) * 128 : Nat) : ℤ)
      (P0 + (token (g % L.block) : Nat)) := by
  have p1956 : vP (w1V e L g d) 1956 = b64 (g % L.block / 16 % 2 * 64) := by
    rw [vP, V'_notin runP runP_ok _ (by decide +kernel), w1V_1956 hs]
  refine ⟨?_, ?_, fun u hu => ?_⟩
  · refine V'_out runA runA_ok
      (P := fun r v => r = 1901 → IW v ((g % L.block / 16 % 2 * 64 : Nat) : ℤ))
      (fun q hq => ?_) (show 1901 ∈ runA.outs by decide +kernel) rfl
    change q ∈ Gen.w1a_facts6 (vP (w1V e L g d)) at hq
    simp only [Gen.w1a_facts6, List.mem_cons, List.not_mem_nil, or_false] at hq
    repeat' (rcases hq with rfl | hq)
    all_goals first
      | (intro h; dsimp only at h; omega)
      | (intro _
         show IW (Gen.valOrZero (Gen.narrowIndex (vP (w1V e L g d) 1956))) _
         rw [p1956]
         exact cvt_1901 _ _)
  · rw [vA, V'_notin runA runA_ok _ (by decide +kernel), vP,
      V'_notin runP runP_ok _ (by decide +kernel), w1V_1912 hs]
    unfold u32
    rw [Nat.mod_eq_of_lt hb]
    exact b32_iw hb
  · have h1 : 1961 + u < 1993 := by omega
    rw [vA, V'_notin runA runA_ok _ (by
      have : ∀ r, 1961 ≤ r → r < 1993 → r ∉ runA.outs := by decide +kernel
      exact this _ (by omega) h1), vP, V'_notin runP runP_ok _ (by
      have : ∀ r, 1961 ≤ r → r < 1993 → r ∉ runP.outs := by decide +kernel
      exact this _ (by omega) h1), w1V_cst hs (by omega) h1]
    have := derV_cst (e := e) (L := L) (g := g) hp ht (r := 1961 + u) (by omega) h1
    unfold JW at this
    rw [this]
    congr 2 <;> omega

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.PredIn -/

section

public section

/-! # The two predicates the first window leaves are predicates

Registers 179 and 180 are copies of the head predicates (registers 1 and 2) when the window skips
the bias, and the conjunctions of the window's tests (`runT`) on the other paths; either way the
exponent window selects on predicates. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof PTX.Assumption

set_option maxRecDepth 100000
noncomputable section

theorem runT_preds {W : Nat → Value} (h1901 : ∃ w x, W 1901 = .bits w x)
    (h1912 : ∃ w x, W 1912 = .bits w x) (h484 : ∃ w x, W 484 = .bits w x) :
    (∃ q, Gen.w1t_v1762 W = .pred q) ∧ ∃ q, Gen.w1t_v1763 W = .pred q := by
  obtain ⟨w1, x1, e1⟩ := h1901
  obtain ⟨w2, x2, e2⟩ := h1912
  obtain ⟨w3, x3, e3⟩ := h484
  obtain ⟨y, e58⟩ : ∃ y, Gen.w1t_v1758 W = .bits 32 y := by
    rw [Gen.w1t_v1758, e2]
    exact ⟨_, rfl⟩
  obtain ⟨p9, e59⟩ : ∃ q, Gen.w1t_v1759 W = .pred q := by
    rw [Gen.w1t_v1759, e58, e3]
    exact ⟨_, rfl⟩
  obtain ⟨p0, e60⟩ : ∃ q, Gen.w1t_v1760 W = .pred q := by
    rw [Gen.w1t_v1760, e58]
    exact ⟨_, rfl⟩
  have e61 : Gen.w1t_v1761 W = .pred (p9 && p0) := by
    rw [Gen.w1t_v1761, e59, e60]
    rfl
  constructor
  · obtain ⟨p7, e57⟩ : ∃ q, Gen.w1t_v1757 W = .pred q := by
      rw [Gen.w1t_v1757, e1]
      exact ⟨_, rfl⟩
    rw [Gen.w1t_v1762, e57, e61]
    exact ⟨_, rfl⟩
  · obtain ⟨p6, e56⟩ : ∃ q, Gen.w1t_v1756 W = .pred q := by
      rw [Gen.w1t_v1756, e1]
      exact ⟨_, rfl⟩
    rw [Gen.w1t_v1763, e56, e61]
    exact ⟨_, rfl⟩

theorem runT_q {W : Nat → Value} (h1901 : ∃ w x, W 1901 = .bits w x)
    (h1912 : ∃ w x, W 1912 = .bits w x) (h484 : ∃ w x, W 484 = .bits w x) :
    (∃ q, runT.V' W 179 = .pred q) ∧ ∃ q, runT.V' W 180 = .pred q := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := runT_preds h1901 h1912 h484
  constructor
  · refine ⟨a, ?_⟩
    refine V'_out runT runT_ok (P := fun r v => r = 179 → v = .pred a) (fun p hp => ?_)
      (show 179 ∈ runT.outs by decide +kernel) rfl
    change p ∈ Gen.w1t_facts1 W at hp
    simp only [Gen.w1t_facts1, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · intro _; exact ha
    · intro h; dsimp only at h; omega
  · refine ⟨b, ?_⟩
    refine V'_out runT runT_ok (P := fun r v => r = 180 → v = .pred b) (fun p hp => ?_)
      (show 180 ∈ runT.outs by decide +kernel) rfl
    change p ∈ Gen.w1t_facts1 W at hp
    simp only [Gen.w1t_facts1, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · intro h; dsimp only at h; omega
    · intro _; exact hb

/-- **The predicates the exponent window selects on** exist on every path. -/
theorem fin_q {V : Nat → Value} (h1 : ∃ q, V 1 = .pred q) (h2 : ∃ q, V 2 = .pred q)
    (hA : ∃ w x, vA V 1901 = .bits w x) (hB : ∃ w x, vA V 1912 = .bits w x)
    (hC : ∃ w x, vA V 484 = .bits w x) :
    (∃ q, vFin V 179 = .pred q) ∧ ∃ q, vFin V 180 = .pred q := by
  have n179 : (179 : Nat) ∉ runM.outs := by decide +kernel
  have n180 : (180 : Nat) ∉ runM.outs := by decide +kernel
  by_cases h96 : pick96 V = true
  · simp only [vFin, h96, ↓reduceIte, vS, V'_notin runM runM_ok _ n179,
      V'_notin runM runM_ok _ n180]
    obtain ⟨q1, e1⟩ := h1
    obtain ⟨q2, e2⟩ := h2
    constructor
    · refine ⟨q1, ?_⟩
      refine V'_out runP runP_ok (P := fun r v => r = 179 → v = .pred q1) (fun p hp => ?_)
        (show 179 ∈ runP.outs by decide +kernel) rfl
      change p ∈ Gen.w1p_facts1 V at hp
      simp only [Gen.w1p_facts1, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      all_goals first
        | (intro h; dsimp only at h; omega)
        | (intro _; exact Gen.w1p_copy_left _ _ e1)
    · refine ⟨q2, ?_⟩
      refine V'_out runP runP_ok (P := fun r v => r = 180 → v = .pred q2) (fun p hp => ?_)
        (show 180 ∈ runP.outs by decide +kernel) rfl
      change p ∈ Gen.w1p_facts1 V at hp
      simp only [Gen.w1p_facts1, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      all_goals first
        | (intro h; dsimp only at h; omega)
        | (intro _; exact Gen.w1p_copy_right _ _ e2)
  · by_cases h97 : pick97 V = true
    · simp only [vFin, h96, h97, vU, ↓reduceIte, V'_notin runM runM_ok _ n179,
        V'_notin runM runM_ok _ n180]
      exact runT_q hA hB hC
    · simp only [vFin, h96, h97, vM, ↓reduceIte, V'_notin runM runM_ok _ n179,
        V'_notin runM runM_ok _ n180, Bool.false_eq_true]
      refine runT_q ?_ ?_ ?_
      · rwa [V'_notin runC runC_ok _ (by decide +kernel),
          V'_notin runB runB_ok _ (by decide +kernel)]
      · rwa [V'_notin runC runC_ok _ (by decide +kernel),
          V'_notin runB runB_ok _ (by decide +kernel)]
      · rwa [V'_notin runC runC_ok _ (by decide +kernel),
          V'_notin runB runB_ok _ (by decide +kernel)]

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.W1Score -/

section

public section

/-! # The scores the first window leaves, exactly

Whatever path the first window takes, the 64 score registers it leaves (`scoreRegs`) hold the exact
word of the score of their column: the raw score without a bias (`pick96`), the biased score
(`pick97`) or the biased score of the visible columns and `-inf` of the others. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof PTX.Assumption

set_option maxRecDepth 100000
noncomputable section

/-- The column a score register holds. -/
@[expose] def colOfSrc (r : Nat) : Nat := ((List.range 64).map srcTab).idxOf r

/-- The exact score of a column on the path the predicates choose. -/
@[expose] def w1Score (V : Nat → Value) (S β : Nat → ℝ) (isc : ℝ) (cO b P : ℤ) (c : Nat) : EReal :=
  if pick96 V = true then ((S c : ℝ) : EReal)
  else if pick97 V = true then ((biased S β isc c : ℝ) : EReal)
  else if vis cO b P c then ((biased S β isc c : ℝ) : EReal) else ⊥

theorem scores_ev {W : Nat → Value} {xs : Nat → EReal} (h : PairsEv W xs) :
    ∀ r ∈ scoreRegs, Ev (runM.V' W r) (xs (colOfSrc r)) := by
  intro r hr
  refine V'_out runM runM_ok (P := fun r v => r ∈ scoreRegs → Ev v (xs (colOfSrc r)))
    (fun p hp => ?_) (scoreRegs_runM r hr) hr
  change p ∈ Gen.w1m_facts3 W at hp
  simp only [Gen.w1m_facts3, List.mem_cons, List.not_mem_nil, or_false] at hp
  repeat' (rcases hp with rfl | hp)
  all_goals first
    | (intro h1; dsimp only at h1; exfalso; revert h1; decide +kernel)
    | (intro _
       first
         | exact pe_lo (h _ (by norm_num) (by norm_num))
         | exact pe_hi (h _ (by norm_num) (by norm_num)))

/-- **The first window's registers are those of the exact scores**, on every path. -/
theorem w1_pairs {V : Nat → Value} {S β : Nat → ℝ} {isc : ℝ} {cO b P : ℤ}
    (h : BiasIn V S β isc) (m : MaskIn (vA V) cO b P) :
    ∃ W, vFin V = runM.V' W ∧ PairsEv W (w1Score V S β isc cO b P) := by
  by_cases h96 : pick96 V = true
  · refine ⟨vP V, by funext r; simp [vFin, h96, vS], fun r h1 h2 => ?_⟩
    simp only [w1Score, h96, ↓reduceIte]
    rw [vP_score h1 h2]
    exact h.score r h1 h2
  by_cases h97 : pick97 V = true
  · have hA := a_exact (biasIn_vP h)
    refine ⟨runT.V' (vA V), by funext r; simp [vFin, h96, h97, vU], fun r h1 h2 => ?_⟩
    simp only [w1Score, h96, h97, ↓reduceIte]
    rw [vT_score h1 h2]
    exact hA r h1 h2
  · have hB : PairsEv (runB.V' (vA V)) (fun c => ((biased S β isc c : ℝ) : EReal)) :=
      fun r h1 h2 => by rw [vB_score h1 h2]; exact a_exact (biasIn_vP h) r h1 h2
    have hC := mask_c (V := runB.V' (vA V)) (cO := cO) (b := b) (P := P)
      (fun r hr => (mask_b m (isSub_out hr)).2.1 hr)
      ((mask_b m (r := 1139) (by decide +kernel)).2.2 rfl)
      (fun r h1 h2 => (mask_b m (pred_out h1 h2)).1 h1 h2) hB
    have hk : w1Score V S β isc cO b P = fun c =>
        if vis cO b P c then ((biased S β isc c : ℝ) : EReal) else ⊥ := by
      funext c
      simp [w1Score, h96, h97]
    refine ⟨runT.V' (runC.V' (runB.V' (vA V))), by funext r; simp [vFin, h96, h97, vM],
      fun r h1 h2 => ?_⟩
    rw [hk, vT_score h1 h2]
    exact hC r h1 h2

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end
