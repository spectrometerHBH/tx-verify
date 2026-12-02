-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Common.LaneEvent
public import Kernels.InklingRelDecode.Proof.Common.LaunchLane
public import Kernels.InklingRelDecode.Proof.Lib.TcDataEvent
import Kernels.InklingRelDecode.Proof.Cert.Shard5

/-! ## Common.LaunchRounds -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX.V5.Core (b32)
open PTX PTX.Proof Loader.Word32

noncomputable section
variable {Q : Params} {L : Launch} {g : Nat} {m : Mem0} {X : Execution}

/-- The sequence word used to initialize the Softmax loop is the one read from
the launch arrays. Its positive trip count equals the CTA's shared schedule count. -/
theorem handoff_limit {w d} (hp : Pre Q L m) (hg : g<L.threads)
    (known : Prologue.Known Q ((L.ctaidOf (g/L.block)).get .z) d) (site : d.site=.exit) :
    (dataEntry Q L g w d).limit = Lib.blocksOf Q L (g/L.block) := by
  have seq := known.seq (by rw [site]; decide)
  have v := Prologue.published_iters (w := w) hp hg seq
  have bound := Lib.blocksOf_lt hp hg
  have bits := Value.bits.inj v
  change (Prologue.Control.positive _).toNat = _
  rw [bits.2]
  simp only [BitVec.toNat_ofNat]
  omega

/-- The epilogue skips its load exactly when the loop count is zero. -/
theorem skip_iff_limit (z : Int) :
    decide ((intBits 32 z).toNat = 0 ∨ 2^31 ≤ (intBits 32 z).toNat) =
      decide ((Prologue.Control.positive (intBits 32 z)).toNat = 0) := by
  have h : (intBits 32 z).toNat < 2^32 := by
    simp only [intBits, truncBits, BitVec.toNat_ofNat]; exact lt_of_le_of_lt (Nat.mod_le _ _)
      (Nat.mod_lt _ (by norm_num : 0 < 2^32))
  generalize intBits 32 z = b at h ⊢
  unfold Prologue.Control.positive
  simp only [scmpi, r32, truncBits, BitVec.toNat_ofNat, PTX.compare, toSigned, i32]
  have e0 : (BitVec.ofInt 64 0).toNat = 0 := by decide
  have m : b.toNat % 2^32 = b.toNat := Nat.mod_eq_of_lt h
  simp only [e0, m, Nat.zero_mod]
  split_ifs <;> simp_all <;> omega

/-- The numbers a Softmax entry carries are the launch's: the request's first token and length. -/
@[expose]
def EntryNumbers (Q : Params) (L : Launch) (g : Nat) (w : Value) (ent : Softmax.Control.Entry) :
    Prop :=
  (∃ d, ent = dataEntry Q L g w d) ∧
    ent.firstWord = b32 (Q.qStart ((L.ctaidOf (g/L.block)).get .z)) ∧
    ent.qlen = Q.qLen ((L.ctaidOf (g/L.block)).get .z)

/-- The request words the entry was built from are the launch's. -/
@[expose]
def EntryWords (Q : Params) (L : Launch) (g : Nat) (w : Value) (ent : Softmax.Control.Entry) :
    Prop :=
  ∃ d, ent = dataEntry Q L g w d ∧ d.seq = b32 (Q.seqK ((L.ctaidOf (g/L.block)).get .z)) ∧
    d.last = b32 (Q.qStart ((L.ctaidOf (g/L.block)).get .z + 1))

private def valid : (thread Q L g).D → Prop
  | (.inr ⟨.inl (.prologue w),.inr ⟨ent,_⟩⟩,_) => (ent.limit = Lib.blocksOf Q L (g/L.block) ∧
      decide (ent.blocks = 0 ∨ 2^31 ≤ ent.blocks) = decide (ent.limit = 0)) ∧
      EntryNumbers Q L g w ent ∧ EntryWords Q L g w ent
  | _ => True

/-- At the exit the entry's request words are the launch's. -/
private theorem handoff_numbers {w d} (hp : Pre Q L m) (hg : g<L.threads)
    (known : Prologue.Known Q ((L.ctaidOf (g/L.block)).get .z) d) (site : d.site=.exit) :
    EntryNumbers Q L g w (dataEntry Q L g w d) := by
  have f := known.first (by rw [site]; decide)
  have l := known.last (by rw [site]; decide)
  refine ⟨⟨d,rfl⟩,f,?_⟩
  have fine := Lib.qStart_mono hp (r := ((L.ctaidOf (g/L.block)).get .z)+1) (r' := Q.b)
    (by have := (Lib.coordinate_bounds hp hg).2.2; omega) le_rfl
  have mono := Lib.qStart_le hp (r := ((L.ctaidOf (g/L.block)).get .z))
    (by have := (Lib.coordinate_bounds hp hg).2.2; omega)
  have end_ := hp.cuEnd
  have nt := hp.nTokRange
  change (Prologue.Control.qlen d).toNat = _
  unfold Prologue.Control.qlen Prologue.Control.subValue
  rw [f,l]
  simp only [Params.qLen, Lib.word, Ref.Mma.wordBits, b32, sub32, truncBits, Option.getD_some,
    BitVec.toNat_ofNat, BitVec.toNat_sub,]
  omega

private theorem enter_valid (s : Startup.D) (n : Cls → Nat) :
    valid (Q := Q) (L := L) (g := g) (V5.SiteMachine.enter (Ref.Startup.machine Q L g).toDeferred
      (fragV Q L g)
      (T5.gatedExit Startup.enterOf (sel L g)) s,n) := by
  obtain ⟨site,tm,x,w⟩ := s
  cases site <;> first | trivial | (rename_i r; cases r <;> trivial)

private theorem next_valid {s sn : (thread Q L g).D} {ev k} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hg : g<L.threads) (hk : k≤(X.tr g).length)
    (he : X.get (g,k)=some ev)
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some s)) (old : valid s)
    (hn : (thread Q L g).next s ev = some (some sn)) : valid sn := by
  obtain ⟨s,n⟩ := s
  obtain ⟨sn,nn⟩ := sn
  obtain ⟨step,_⟩ := thread_counted_next hn
  rcases s with init | ⟨r,d⟩
  · obtain ⟨_,_,rfl⟩ := thread_start_next step
    exact enter_valid ..
  obtain ⟨dn,sub,rfl⟩ := thread_role_next step
  rcases r with r|r
  · cases r with
    | dispatch => trivial
    | prologue w =>
      change (dataCode5 Q L g w).next _ _ = _ at sub
      rcases d with d|⟨ent,d⟩
      · obtain ⟨dt,localStep,rfl⟩ := T5.branch_inl_some sub
        unfold V5.SiteMachine.enter
        split
        · rename_i en eq
          change dataExit5 Q L g w dt = some en at eq
          unfold dataExit5 at eq
          split at eq <;> cases eq
          rename_i exit
          have known := pro_known_step hp hX he hs (pro_known hp hX hk hs) localStep
          refine ⟨⟨handoff_limit hp hg known exit,?_⟩,handoff_numbers hp hg known exit,
            ⟨dt,rfl,known.seq (by rw [exit]; decide),known.last (by rw [exit]; decide)⟩⟩
          exact skip_iff_limit _
        · trivial
      · obtain ⟨_,_,rfl⟩ := T5.branch_inr_some sub
        exact old
  · cases sub

/-- Every reached data-role state after the prologue carries the launch trip count,
including the states entered after the last Softmax poll, and the epilogue's skip of the load
is the zero trip count. -/
theorem reached_both {k w ent s n} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hg : g<L.threads) (hk : k≤(X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some
      (.inr ⟨.inl (.prologue w),.inr ⟨ent,s⟩⟩,n))) : (ent.limit = Lib.blocksOf Q L (g/L.block) ∧
      decide (ent.blocks = 0 ∨ 2^31 ≤ ent.blocks) = decide (ent.limit = 0)) ∧
      EntryNumbers Q L g w ent ∧ EntryWords Q L g w ent := by
  suffices allValid : ∀ j ≤ (X.tr g).length, ∀ d, V5.Frame.stateAt (thread Q L) X g j =
      some (some d) → valid d by exact allValid k hk _ hs
  intro j
  induction j with
  | zero =>
    intro _ d reached
    rw [V5.Frame.stateAt_zero] at reached
    cases reached
    exact enter_valid ..
  | succ j ih =>
    intro len d reached
    have get := List.getElem?_eq_getElem (l := X.tr g) (i := j) (by omega)
    rw [V5.Frame.stateAt_succ get] at reached
    rcases prev : V5.Frame.stateAt (thread Q L) X g j with _|_|old <;> rw [prev] at reached <;>
      try solve | cases reached
    exact next_valid hp hX hg (by omega) get prev (ih (by omega) _ prev) reached

theorem reached_loop {k w ent s n} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hg : g<L.threads) (hk : k≤(X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some
      (.inr ⟨.inl (.prologue w),.inr ⟨ent,s⟩⟩,n))) : ent.limit = Lib.blocksOf Q L (g/L.block) ∧
      decide (ent.blocks = 0 ∨ 2^31 ≤ ent.blocks) = decide (ent.limit = 0) :=
  (reached_both hp hX hg hk hs).1

theorem reached_numbers {k w ent s n} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hg : g<L.threads) (hk : k≤(X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some
      (.inr ⟨.inl (.prologue w),.inr ⟨ent,s⟩⟩,n))) : EntryNumbers Q L g w ent :=
  (reached_both hp hX hg hk hs).2.1

theorem reached_words {k w ent s n} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hg : g<L.threads) (hk : k≤(X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some
      (.inr ⟨.inl (.prologue w),.inr ⟨ent,s⟩⟩,n))) : EntryWords Q L g w ent :=
  (reached_both hp hX hg hk hs).2.2

theorem reached_limit {k w ent s n} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hg : g<L.threads) (hk : k≤(X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some
      (.inr ⟨.inl (.prologue w),.inr ⟨ent,s⟩⟩,n))) : ent.limit = Lib.blocksOf Q L (g/L.block) :=
  (reached_loop hp hX hg hk hs).1

end
end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.ResourceSites -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5 PTX.Tmem.Pair

theorem tmem_op_pc {L m X g k ev} (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get (g,k)=some ev) (res : isTmemOp ev=true) : ev.pc ∈ Lib.resPcs := by
  obtain ⟨_,grp,dst,act,rfl⟩ := tmemOp_resource res
  obtain ⟨_,bad⟩|⟨_,_,_,_,hc,fire⟩ := V5.Core.get_source hX he
  · cases bad
  · exact Lib.res_pc' hc fire rfl

private theorem worker_sites {Q L g w x} (s : (workerCode5 Q L g w x).D)
    (hi : (workerCode5 Q L g w x).inv s) (high : 128≤g%L.block) :
    (workerCode5 Q L g w x).pc s ∉ Lib.resPcs := by
  rcases s with ⟨s,r⟩|⟨i,s⟩
  · change s.pc ∉ Lib.resPcs
    cases s <;> try decide
    have low := hi.1 rfl
    omega
  · cases i
    all_goals change s.site.pc ∉ Lib.resPcs
    all_goals generalize s.site=site
    all_goals cases site <;> repeat' first | decide +kernel | (rename_i j; revert j)

theorem worker_no_resource {Q L m X g k w x s n ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (he : X.get (g,k)=some ev)
    (hu : ∀ f, ev.kind≠.ub f) (hs : V5.Frame.stateAt (thread Q L) X g k =
      some (some (.inr ⟨.inl (.dispatch w x),s⟩,n))) : isTmemOp ev=false := by
  cases h : isTmemOp ev with
  | false => rfl
  | true =>
    have pc := event_pcU (fun g hg => thread_sound hp hg) hX he hs hu
    have hi := (reached_table hf (lt_of_get hX he) (noUbBefore_of_get hX he) hs).1
    have high := (worker_warp hp hX (List.getElem?_eq_some_iff.mp he).1.le hs).1
    exact (worker_sites s hi high ((show ev.pc = (workerCode5 Q L g w x).pc s from pc) ▸ tmem_op_pc
        hX he h)).elim

private theorem data_sites {Q L g w} (s : (dataCode5 Q L g w).D) :
    (dataCode5 Q L g w).pc s ∈ Lib.resPcs → (dataCode5 Q L g w).pc s=2851 := by
  rcases s with s|⟨_,s|⟨_,s⟩⟩
  · have h := s.site.pc_range
    change s.site.pc ∈ Lib.resPcs → s.site.pc=2851
    simp only [Lib.resPcs,List.mem_cons,List.not_mem_nil,or_false]; omega
  · rcases s.site.pc_range with h|h
    · change s.site.pc ∈ Lib.resPcs → s.site.pc=2851
      simp only [Lib.resPcs,List.mem_cons,List.not_mem_nil,or_false]; omega
    · change s.site.pc ∈ Lib.resPcs → s.site.pc=2851
      rw [h]; decide
  · change s.site.pc ∈ Lib.resPcs → s.site.pc=2851
    generalize s.site=site
    cases site <;> repeat' first | decide +kernel | (rename_i j; revert j)

theorem data_resource {Q L m X g k w s n ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some ev)
    (hu : ∀ f, ev.kind≠.ub f) (hs : V5.Frame.stateAt (thread Q L) X g k =
      some (some (.inr ⟨.inl (.prologue w),s⟩,n))) :
    isTmemOp ev = decide ((dataCode5 Q L g w).pc s=2851) := by
  have pc := event_pcU (fun g hg => thread_sound hp hg) hX he hs hu
  change ev.pc=(dataCode5 Q L g w).pc s at pc
  by_cases hd : (dataCode5 Q L g w).pc s=2851
  · rw [decide_eq_true hd]
    obtain ⟨t,ins,o,ht,_,hc,fire⟩ := fired_siteU (fun g hg => thread_sound hp hg) hX he hs hu
    change kernel.code[(dataCode5 Q L g w).pc s]?=_ at hc
    change Fires ((dataCode5 Q L g w).pc s) _ ev o at fire
    rw [hd] at hc fire
    obtain rfl := Option.some.inj (hc.symm.trans (code_at% 2851))
    obtain ⟨_,eq⟩|⟨_,_,eq⟩ := V5.Domain.fires_tmemTmpl V5.Domain.tmemTmpl_dealloc fire
    · cases eq; exact (hu _ rfl).elim
    · cases ev; cases eq; rfl
  · rw [decide_eq_false hd]
    cases e : isTmemOp ev with
    | false => rfl
    | true => exact (hd (data_sites s (pc ▸ tmem_op_pc hX he e))).elim

end PTX.Kernels.InklingRelDecode.Proof

end
end
