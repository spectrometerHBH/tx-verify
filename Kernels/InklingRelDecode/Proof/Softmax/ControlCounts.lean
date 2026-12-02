-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Lib.TcDataEvent
public import Kernels.InklingRelDecode.Proof.Softmax.Data.HeldSnapshot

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
