-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Dispatch.Machine
public import Kernels.InklingRelDecode.Proof.Lib.Strict5
public import Kernels.InklingRelDecode.Proof.Lib.Frame5
public import Lemmas.V5.Core.Values
import Mathlib.Tactic.FinCases
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrictV5Regs
public import Kernels.InklingRelDecode.Assumptions
import Kernels.InklingRelDecode.Proof.Lib.TcOperands
import Kernels.InklingRelDecode.Proof.Cert.Shard4
import Kernels.InklingRelDecode.Proof.Cert.Shard5
import Tactics.KernelRfl

/-! ## Dispatch.Meta -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Dispatch
open PTX

@[expose] def publicationOffset : Site → Nat
  | .head | .sync => 0
  | .idleSyncAgain | .badSyncAgain => 2
  | .idleInc => 3
  | _ => 1

@[expose] def publicationPhase (d : D) := 3*d.round + publicationOffset d.site

private theorem site_hit_1 (s : Site) : s.pc ∈ Lib.barOneSites ↔
    s = .sync ∨ s = .idleSync ∨ s = .idleSyncAgain ∨ s = .badSync ∨ s = .badSyncAgain := by
  cases s <;> decide

private theorem target_phase_1 (n) : publicationOffset (target n) = 1 := by
  unfold target
  split <;> rfl

private theorem read_phase_1 {bs s} (h : readTarget bs = some s) : publicationOffset s = 1 := by
  unfold readTarget at h
  cases hr : (rebuild 3 bs).toOption with
  | none => simp [hr] at h
  | some v =>
    cases hx : (extendLoaded (.zero 32) 8 v).toOption with
    | none => simp [hr,hx] at h
    | some x =>
      simp [hr,hx] at h
      split at h <;> try contradiction
      cases h
      exact target_phase_1 _

theorem publication_next {L g d ev dn} (hn : next L g d ev = some (some dn)) :
    publicationPhase dn = publicationPhase d +
      (if d.site.pc ∈ Lib.barOneSites then 1 else 0) := by
  simp only [site_hit_1]
  obtain ⟨s,r⟩ := d
  cases s
  case read =>
    simp only [next] at hn
    split at hn <;> try contradiction
    rename_i bs _
    cases hr : readTarget bs with
    | none => simp [hr] at hn
    | some dest =>
      simp only [hr,Option.map_some,Option.some.injEq] at hn
      subst dn
      change 3*r + publicationOffset dest = 3*r + 1 + 0
      rw [read_phase_1 hr,Nat.add_zero]
  all_goals simp only [next] at hn
  all_goals repeat' split at hn
  all_goals cases hn
  all_goals simp [publicationPhase,publicationOffset,Nat.mul_add]

end PTX.Kernels.InklingRelDecode.Proof.Dispatch
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Dispatch
open PTX

/-- Requests of a round before a site: the head's, then the role's. -/
@[expose] def requestOffset : Site → Nat
  | .head => 0
  | .idleSync | .idleSyncAgain | .idleInc => 2
  | _ => 1

@[expose] def requestPhase (d : D) := 3*d.round + requestOffset d.site

private theorem site_hit_2 (s : Site) : s.pc ∈ Lib.requestPcs ↔
    s = .head ∨ s = .idleDec ∨ s = .idleInc ∨ s = .loaderEntry ∨ s = .mmaEntry := by
  cases s <;> decide

private theorem target_phase_2 (n) : requestOffset (target n) = 1 := by
  unfold target
  split <;> rfl

private theorem read_phase_2 {bs s} (h : readTarget bs = some s) : requestOffset s = 1 := by
  unfold readTarget at h
  cases hr : (rebuild 3 bs).toOption with
  | none => simp [hr] at h
  | some v =>
    cases hx : (extendLoaded (.zero 32) 8 v).toOption with
    | none => simp [hr,hx] at h
    | some x =>
      simp [hr,hx] at h
      split at h <;> try contradiction
      cases h
      exact target_phase_2 _

/-- The retry after an invalid role byte repeats the head's request without the round's other
two, so the count is exact only where that path is not taken. -/
theorem request_next {L g d ev dn} (ok : d.site ≠ .badSyncAgain)
    (hn : next L g d ev = some (some dn)) :
    requestPhase dn = requestPhase d +
      (if d.site.pc ∈ Lib.requestPcs then 1 else 0) := by
  simp only [site_hit_2]
  obtain ⟨s,r⟩ := d
  cases s
  case badSyncAgain => exact (ok rfl).elim
  case read =>
    simp only [next] at hn
    split at hn <;> try contradiction
    rename_i bs _
    cases hr : readTarget bs with
    | none => simp [hr] at hn
    | some dest =>
      simp only [hr,Option.map_some,Option.some.injEq] at hn
      subst dn
      change 3*r + requestOffset dest = 3*r + 1 + 0
      rw [read_phase_2 hr,Nat.add_zero]
  all_goals simp only [next] at hn
  all_goals repeat' split at hn
  all_goals cases hn
  all_goals simp [requestPhase,requestOffset,Nat.mul_add]

end PTX.Kernels.InklingRelDecode.Proof.Dispatch
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Dispatch
open PTX

theorem reg_ledger (s : Site) (n : Nat)
    (early : s = .idleDec ∨ s = .idleSync ∨ s = .idleSyncAgain ∨ s = .idleInc ∨
      s = .loaderEntry ∨ s = .mmaEntry → n = 0)
    (late : s = .exitSync ∨ s = .exitDealloc ∨ s = .ret → 1 ≤ n)
    (good : s ≠ .badSync ∧ s ≠ .badSyncAgain) :
    Lib.ledgerOk s.pc (publicationPhase ⟨s,n⟩) (requestPhase ⟨s,n⟩) = true := by
  obtain ⟨g1,g2⟩ := good
  have ne0 : 3*n ≠ 0 → n ≠ 0 := by omega
  cases s <;> simp [Lib.ledgerOk,Lib.requestPcs,Lib.barOneSites,publicationPhase,requestPhase,
    publicationOffset,requestOffset,Site.pc] at * <;> omega

theorem request_group (s : Site) (h : s.pc ∈ Lib.requestPcs) : Lib.workerReq s.pc = true := by
  revert h
  cases s <;> decide

end PTX.Kernels.InklingRelDecode.Proof.Dispatch
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Dispatch
open PTX

private theorem target_post (n) : Lib.afterFinal (target n).pc = 0 := by
  unfold target
  split <;> rfl

private theorem read_post {bs s} (h : readTarget bs = some s) : Lib.afterFinal s.pc = 0 := by
  unfold readTarget at h
  cases hr : (rebuild 3 bs).toOption with
  | none => simp [hr] at h
  | some v =>
    cases hx : (extendLoaded (.zero 32) 8 v).toOption with
    | none => simp [hr,hx] at h
    | some x =>
      simp [hr,hx] at h
      split at h <;> try contradiction
      cases h
      exact target_post _

theorem final_step {L g d ev dn} (hn : next L g d ev = some (some dn)) :
    Lib.afterFinal dn.site.pc = Lib.afterFinal d.site.pc + (Lib.finalSync d.site.pc).toNat := by
  obtain ⟨s,r⟩ := d
  cases s
  case read =>
    simp only [next] at hn
    split at hn <;> try contradiction
    rename_i bs _
    cases hr : readTarget bs with
    | none => simp [hr] at hn
    | some dest =>
      simp only [hr,Option.map_some,Option.some.injEq] at hn
      subst dn
      exact read_post hr
  all_goals simp only [next] at hn
  all_goals repeat' split at hn
  all_goals cases hn
  all_goals rfl

end PTX.Kernels.InklingRelDecode.Proof.Dispatch
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Dispatch
open PTX PTX.Proof

theorem inv_next {L g d dn ev} (step : next L g d ev=some (some dn)) :
    dn.site=.exitDealloc → g%L.block<32 := by
  obtain ⟨s,r⟩ := d
  cases s
  case read =>
    simp only [next] at step
    split at step <;> try contradiction
    obtain ⟨dest,h,eq⟩ := Option.map_eq_some_iff.mp step
    cases eq
    unfold readTarget at h
    rename_i bs _
    cases h₁ : (rebuild 3 bs).toOption with
    | none => simp [h₁] at h
    | some v =>
      cases h₂ : (extendLoaded (.zero 32) 8 v).toOption with
      | none => simp [h₁,h₂] at h
      | some x =>
        simp [h₁,h₂] at h
        split at h <;> try contradiction
        cases h
        change target _=.exitDealloc → _
        unfold target
        split <;> nofun
  all_goals simp only [next] at step
  all_goals repeat' split at step
  all_goals cases step
  all_goals simp_all

end PTX.Kernels.InklingRelDecode.Proof.Dispatch
end

section
namespace PTX.Kernels.InklingRelDecode.Proof.Dispatch
open PTX

/-- No event payload stops an active Dispatch fragment. -/
public theorem no_stop {L g d e} (live : d.site ≠ .loaderEntry ∧ d.site ≠ .mmaEntry) :
    next L g d e ≠ some none := by
  intro stop
  cases hs : d.site <;> simp only [next,hs] at stop
  all_goals repeat' first | (solve | cases stop) | (solve | simp [hs] at live) | split at stop
  all_goals rename_i bs _; cases h : readTarget bs <;> simp [h] at stop

end PTX.Kernels.InklingRelDecode.Proof.Dispatch
end

end

/-! ## Dispatch.Rounds -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Dispatch
open PTX PTX.Proof
open PTX.V5.Core (b32)

/-- Decode a single byte extracted from either publication, with its original
32-bit memory provenance. Indices 0 and 1 belong to the two idle warps. -/
theorem role_target (i : Fin 4) (initial : Bool) :
    readTarget [(b32 (if initial then 16777730 else 50529027)).toBytes[i.val]?] =
      some (if initial then (if i.val=2 then .loaderEntry else
        if i.val=3 then .mmaEntry else .idleDec) else .exitSync) := by
  fin_cases i <;> cases initial <;>
    simp [readTarget,b32,rebuild,rebuild.halves,Value.byteAt,intByte,rebuildBits,littleEndianBits,
      byteBits,Value.bitPattern,Value.bytes,Value.toBytes,pure,Except.pure,extendLoaded,
      MemExt.extendBits,target,truncBits,Except.toOption]

@[expose] def Called (warp : Nat) (d : D) : Prop :=
  (d.site=.loaderEntry → warp=6 ∧ d.round=0) ∧ (d.site=.mmaEntry → warp=7 ∧ d.round=0)

/-- The site a read of the role word leads to. -/
theorem read_dst {L g r ev dn} (low : 4≤g%L.block/32) (high : g%L.block/32<8)
    (read : ∀ a bs, ev.kind=.rd a bs →
      bs=[(b32 (if r=0 then 16777730 else 50529027)).toBytes[g%L.block/32-4]?])
    (step : next L g ⟨.read,r⟩ ev=some (some dn)) :
    dn = ⟨if r=0 then (if g%L.block/32=6 then .loaderEntry else if g%L.block/32=7 then .mmaEntry
      else .idleDec) else .exitSync, r⟩ := by
  simp only [next] at step
  split at step <;> try contradiction
  rename_i a bs kind
  have bytes := read a bs kind
  let i : Fin 4 := ⟨g%L.block/32-4,by omega⟩
  have choose := role_target i (decide (r=0))
  simp only [decide_eq_true_eq] at choose
  rw [bytes,choose] at step
  simp only [Option.map_some,Option.some.injEq] at step
  subst dn
  have h2 : i.val=2 ↔ g%L.block/32=6 := by dsimp [i]; omega
  have h3 : i.val=3 ↔ g%L.block/32=7 := by dsimp [i]; omega
  simp only [h2,h3]

theorem called_next {L g d ev dn} (low : 4≤g%L.block/32) (high : g%L.block/32<8)
    (read : ∀ a bs, d.site=.read → ev.kind=.rd a bs →
      bs=[(b32 (if d.round=0 then 16777730 else 50529027)).toBytes[g%L.block/32-4]?])
    (step : next L g d ev=some (some dn)) : Called (g%L.block/32) dn := by
  obtain ⟨s,r⟩ := d
  cases s
  case read =>
    have dst := read_dst low high (fun a bs kd => read a bs rfl kd) step
    subst dst
    by_cases init : r=0 <;> by_cases w6 : g%L.block/32=6 <;> by_cases w7 : g%L.block/32=7 <;>
      simp_all [Called]
  all_goals simp only [next] at step
  all_goals repeat' split at step
  all_goals try contradiction
  all_goals cases step
  all_goals simp [Called]

theorem round_mono {L g d dn ev} (move : next L g d ev=some (some dn)) : d.round≤dn.round := by
  obtain ⟨s,r⟩ := d
  cases s
  case read =>
    simp only [next] at move
    split at move <;> try contradiction
    obtain ⟨_,_,h⟩ := Option.map_eq_some_iff.mp move
    cases h
    rfl
  all_goals simp only [next] at move
  all_goals repeat' split at move
  all_goals cases move
  all_goals simp

end PTX.Kernels.InklingRelDecode.Proof.Dispatch
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Dispatch
open PTX PTX.Proof
open PTX.V5.Core (b32)

/-- The sites a worker's dispatch round can stand at: round 0 reads the launch's role word, so
the retry path (`badSync`) is not taken; round 1 reads the exit word. -/
@[expose] def round0 : List Site :=
  [.head, .sync, .read, .idleDec, .idleSync, .idleSyncAgain, .idleInc, .loaderEntry, .mmaEntry]

@[expose] def round1 : List Site := [.head, .sync, .read, .exitSync, .exitDealloc, .ret]

@[expose] def Allowed (d : D) : Prop :=
  (d.round = 0 ∧ d.site ∈ round0) ∨ (d.round = 1 ∧ d.site ∈ round1)

/-- The final rendezvous (pc 2853) is behind the state. -/
@[expose] def finalDone (d : D) : Nat := if d.site = .exitDealloc ∨ d.site = .ret then 1 else 0

theorem allowed_init : Allowed ⟨.head, 0⟩ := .inl ⟨rfl, by decide⟩

theorem allowed_back : Allowed ⟨.head, 1⟩ := .inr ⟨rfl, by decide⟩

theorem allowed_next {L g d ev dn} (low : 4≤g%L.block/32) (high : g%L.block/32<8)
    (read : ∀ a bs, d.site=.read → ev.kind=.rd a bs →
      bs=[(b32 (if d.round=0 then 16777730 else 50529027)).toBytes[g%L.block/32-4]?])
    (old : Allowed d) (step : next L g d ev=some (some dn)) : Allowed dn := by
  obtain ⟨s,r⟩ := d
  cases s
  case read =>
    simp only [next] at step
    split at step <;> try contradiction
    rename_i a bs kd
    have hb := read a bs rfl kd
    let idx : Fin 4 := ⟨g%L.block/32-4,by omega⟩
    have pick := role_target idx (decide (r=0))
    rw [hb] at step
    simp only [decide_eq_true_eq] at pick
    rw [pick] at step
    simp only [Option.map_some, Option.some.injEq] at step
    subst dn
    rcases old with ⟨hr,-⟩|⟨hr,-⟩ <;> subst hr
    · by_cases h2 : idx.val=2 <;> by_cases h3 : idx.val=3 <;>
        simp [Allowed, round0, h2, h3]
    · simp [Allowed, round1]
  all_goals simp only [next] at step
  all_goals repeat' split at step
  all_goals try contradiction
  all_goals cases step
  all_goals simp [Allowed, round0, round1] at old ⊢
  all_goals omega

private theorem target_open (n : Nat) : target n ≠ .exitDealloc ∧ target n ≠ .ret := by
  unfold target
  split <;> simp

private theorem read_open {bs s} (h : readTarget bs = some s) : s ≠ .exitDealloc ∧ s ≠ .ret := by
  unfold readTarget at h
  cases hr : (rebuild 3 bs).toOption with
  | none => simp [hr] at h
  | some v =>
    cases hx : (extendLoaded (.zero 32) 8 v).toOption with
    | none => simp [hr, hx] at h
    | some x =>
      simp [hr, hx] at h
      split at h <;> try contradiction
      cases h
      exact target_open _

theorem finalDone_next {L g d ev dn} (step : next L g d ev=some (some dn)) :
    finalDone dn = finalDone d + (if d.site.pc = 2853 then 1 else 0) := by
  obtain ⟨s,r⟩ := d
  cases s
  case read =>
    simp only [next] at step
    split at step <;> try contradiction
    obtain ⟨dest, found, h⟩ := Option.map_eq_some_iff.mp step
    cases h
    obtain ⟨h1, h2⟩ := read_open found
    simp [finalDone, Site.pc, h1, h2]
  all_goals simp only [next] at step
  all_goals repeat' split at step
  all_goals cases step
  all_goals simp [finalDone, Site.pc]

/-- The loader and the MMA warp are never at an idle site in the first round: their byte calls
a role. -/
@[expose] def Busy (warp : Nat) (d : D) : Prop :=
  (warp = 6 ∨ warp = 7) → d.round = 0 →
    d.site = .head ∨ d.site = .sync ∨ d.site = .read ∨ d.site = .loaderEntry ∨
      d.site = .mmaEntry

theorem busy_init (warp : Nat) : Busy warp ⟨.head, 0⟩ := fun _ _ => .inl rfl

theorem busy_next {L g d ev dn} (low : 4≤g%L.block/32) (high : g%L.block/32<8)
    (read : ∀ a bs, d.site=.read → ev.kind=.rd a bs →
      bs=[(b32 (if d.round=0 then 16777730 else 50529027)).toBytes[g%L.block/32-4]?])
    (old : Busy (g%L.block/32) d) (step : next L g d ev=some (some dn)) :
    Busy (g%L.block/32) dn := by
  obtain ⟨s,r⟩ := d
  cases s
  case read =>
    have dst := read_dst low high (fun a bs kd => read a bs rfl kd) step
    subst dst
    intro w z
    by_cases init : r=0 <;> by_cases w6 : g%L.block/32=6 <;> by_cases w7 : g%L.block/32=7 <;>
      simp_all
  all_goals simp only [next] at step
  all_goals repeat' split at step
  all_goals try contradiction
  all_goals cases step
  all_goals intro w z
  all_goals simp_all [Busy]

/-- The first three sites stay in their round. -/
theorem round_stay {L g d ev dn} (h : d.site = .head ∨ d.site = .sync ∨ d.site = .read)
    (step : next L g d ev=some (some dn)) : dn.round = d.round := by
  obtain ⟨s,r⟩ := d
  simp only at h
  rcases h with rfl | rfl | rfl
  · cases step; rfl
  · cases step; rfl
  · simp only [next] at step
    split at step <;> try contradiction
    obtain ⟨_,_,h⟩ := Option.map_eq_some_iff.mp step
    cases h
    rfl

/-- A step of the loader or MMA warp in its first round stays in it. -/
theorem busy_round {L g w d ev dn} (b : Busy w d) (hw : w = 6 ∨ w = 7) (z : d.round = 0)
    (step : next L g d ev=some (some dn)) : dn.round = 0 := by
  rcases b hw z with h | h | h | h | h
  · exact (round_stay (.inl h) step).trans z
  · exact (round_stay (.inr (.inl h)) step).trans z
  · exact (round_stay (.inr (.inr h)) step).trans z
  all_goals
    obtain ⟨s, r⟩ := d
    simp only at h
    subst h
    simp [next] at step

end PTX.Kernels.InklingRelDecode.Proof.Dispatch
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Dispatch
open PTX PTX.Proof
open PTX.V5.Core (b32)

/-- The idle sites of a round are the idle warps' (warps 4 and 5). -/
@[expose] def IdleLow (warp : Nat) (d : D) : Prop :=
  (d.site=.idleDec ∨ d.site=.idleSync ∨ d.site=.idleSyncAgain ∨ d.site=.idleInc) → warp<6

private theorem read_idle {L : Launch} {g r bs dest} (low : 4≤g%L.block/32) (high : g%L.block/32<8)
    (bytes : bs=[(b32 (if r=0 then 16777730 else 50529027)).toBytes[g%L.block/32-4]?])
    (h : readTarget bs=some dest) (idle : dest=.idleDec ∨ dest=.idleSync ∨
      dest=.idleSyncAgain ∨ dest=.idleInc) : g%L.block/32<6 := by
  have choose := role_target ⟨g%L.block/32-4,by omega⟩ (decide (r=0))
  simp only [decide_eq_true_eq] at choose
  rw [bytes] at h
  have h := choose.symm.trans h
  simp only [Option.some.injEq] at h
  by_cases init : r=0
  · by_contra warp
    rcases (show g%L.block/32-4=2 ∨ g%L.block/32-4=3 by omega) with t | t <;>
      simp [init,t] at h <;> subst h <;> simp at idle
  · simp [init] at h
    subst h
    simp at idle

theorem idle_next {L g d ev dn} (low : 4≤g%L.block/32) (high : g%L.block/32<8)
    (read : ∀ a bs, d.site=.read → ev.kind=.rd a bs →
      bs=[(b32 (if d.round=0 then 16777730 else 50529027)).toBytes[g%L.block/32-4]?])
    (old : IdleLow (g%L.block/32) d) (step : next L g d ev=some (some dn)) :
    IdleLow (g%L.block/32) dn := by
  obtain ⟨s,r⟩ := d
  cases s
  case read =>
    simp only [next] at step
    cases hk : ev.kind <;> simp only [hk] at step <;> try contradiction
    rename_i a bs
    obtain ⟨dest,found,eq⟩ := Option.map_eq_some_iff.mp step
    cases Option.some.inj eq
    exact fun site => read_idle low high (read a bs rfl hk) found site
  all_goals simp only [next] at step
  all_goals repeat' split at step
  all_goals try contradiction
  all_goals cases step
  all_goals simp_all [IdleLow]

end PTX.Kernels.InklingRelDecode.Proof.Dispatch
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Dispatch
open PTX PTX.Proof
open PTX.V5.Core (b32)

/-- Room for either worker loop before the final dispatch. The role machines
have 32-bit counters and fewer than 32 observable sites per iteration. -/
@[expose] def callBound := 32*(2^32+3)

@[expose] def measure (d : D) : Nat :=
  let high := if d.round=0 then callBound+12 else 6
  match d.site with
  | .head => high+2 | .sync => high+1 | .read => high
  | .loaderEntry | .mmaEntry => callBound+10
  | .idleDec => 14 | .idleSync => 13 | .idleSyncAgain => 12 | .idleInc => 11
  | .badSync => 12 | .badSyncAgain => 11
  | .exitSync => 3 | .exitDealloc => 2 | .ret => 1

theorem measure_bound (d : D) : measure d≤callBound+14 := by
  obtain ⟨s,r⟩ := d
  cases s <;> simp [measure,callBound] <;> split_ifs <;> omega

theorem measure_next {L g d dn ev} (later : d.site=.read → d.round≠0 →
    ∀ a bs, ev.kind=.rd a bs → readTarget bs=some .exitSync)
    (step : next L g d ev=some (some dn)) : measure dn<measure d := by
  obtain ⟨s,r⟩ := d
  cases s
  case read =>
    simp only [next] at step
    split at step <;> try contradiction
    rename_i a bs kind
    obtain ⟨dest,select,eq⟩ := Option.map_eq_some_iff.mp step
    cases eq
    by_cases h : r=0
    · have safe : dest≠.head ∧ dest≠.sync ∧ dest≠.read := by
        unfold readTarget at select
        cases hr : (rebuild 3 bs).toOption with
        | none => simp [hr] at select
        | some v =>
          cases hx : (extendLoaded (.zero 32) 8 v).toOption with
          | none => simp [hr,hx] at select
          | some y =>
            simp [hr,hx] at select
            split at select <;> try contradiction
            cases select
            unfold target
            split <;> decide
      cases dest <;> simp_all [measure,callBound]
    · rw [later rfl h a bs kind] at select
      cases select
      simp [measure,h]
  all_goals simp only [next] at step
  all_goals repeat' split at step
  all_goals cases step
  all_goals simp [measure]

end PTX.Kernels.InklingRelDecode.Proof.Dispatch
end

end

/-! ## Dispatch.Safe -/

section

public section

/-! # The sites of dispatch are not undefined behaviour

At a concrete state of the native dispatch the template of each of the fourteen sites is not
undefined behaviour (`safe_site`), and the machine stops only on the exit (`live_site`): the byte
read at 2340 is the warp's byte of a published role word, which decodes. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Dispatch
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.InklingRelDecode.Proof.NoUb5
open Ref.Dispatch (D Site.pc next readTarget)

noncomputable section

private def roleLoad : MemAccess :=
  { kind := .load, space := some (.shared .cta), sem := .weak, elem := .int .b 8,
    ext := .zero 32, addr := ⟨.reg 536 32, 213332⟩, dsts := [some 535] }

private theorem role_ok {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {v : Nat}
    (reg : t.regs 536 = some (b32 v)) (small : v + 213332 < 2 ^ 32) (sub : t.sub = 0)
    (f : Fault) : eventTmpl A L g t (.mem roleLoad) ≠ .ub f := by
  have rule : roleLoad.rule = some .threadAccess := rfl
  have space : roleLoad.locSpace? = none := rfl
  have bits := readBits_b32 (L := L) (g := g) reg (show v < 2 ^ 32 by omega)
  have wrap : wrapAddr 32 (BitVec.ofNat 64 v) 213332 = v + 213332 := by
    simp only [wrapAddr, BitVec.ofInt_ofNat, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add]
    omega
  have bound : v % 2 ^ 64 < 2 ^ 32 := by omega
  simp only [eventTmpl, memTmpl, rule, space, accessTmpl]
  rw [accessAcc_of_weak (a := roleLoad) rfl]
  simp only [roleLoad, accessLoc, readReg, reg, b32, bits, bind, Except.bind, pure, Except.pure,
    BitVec.toNat_ofNat, bound, wrap, elemAcc, sub, Loc.at, DType.width]
  simp only [↓reduceIte, show (false || ({ } : CacheHints).globalOnly || 1 == 8 ||
    1 == 4 && 8 == 64) = false by decide, Bool.false_and, Bool.false_eq_true]
  have ok : ¬(8 / 8 = 0 ∨ (v + 213332) % (8 / 8 * 1) ≠ 0) := by omega
  simp only [ok, ↓reduceIte]
  intro h; cases h

variable {L : Launch} {g first w : Nat} {regs : Nat → Value} {x : BitVec 64}

private theorem roleAddr_eq : Ref.Dispatch.regRoleAddr = 536 := by kernel_rfl

/-- **The template of a site of dispatch is not undefined behaviour**, at a concrete state of
the native dispatch, for the warp index `xw` of a worker warp and an allocation word with a bit
pattern at the deallocation. -/
theorem safe_site {Keep : (Nat → Option Value) → Prop} {xw : Nat} (hb : L.block % 32 = 0)
    (hr : L.sharedBase + 213340 ≤ 2 ^ 18) (hx : xw < 8) {d : D} {t : TState} {ins : Instr}
    (hat : Ref.Dispatch.AtD Keep L g xw d t)
    (w : d.site = .exitDealloc → ∃ n y, t.regs 463 = some (.bits n y))
    (hc : kernel.code[d.site.pc]? = some ins)
    (f : Fault) : eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  obtain ⟨s, rd⟩ := d
  have hsub : t.sub = 0 := hat.2.1
  cases s
  case head =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_setMaxReg_4)
    exact plainOk_tmpl hb (by decide) f
  case idleInc =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_setMaxReg_3)
    exact plainOk_tmpl hb (by decide) f
  case loaderEntry =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_setMaxReg_5)
    exact plainOk_tmpl hb (by decide) f
  case mmaEntry =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_setMaxReg_7)
    exact plainOk_tmpl hb (by decide) f
  case idleDec =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_setMaxReg_2)
    exact plainOk_tmpl hb (by decide) f
  case sync =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_bar_27)
    exact barSync_imm_ok (by decide) f
  case idleSync =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_bar_25)
    exact barSync_imm_ok (by decide) f
  case idleSyncAgain =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_bar_26)
    exact barSync_imm_ok (by decide) f
  case badSync =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_bar_42)
    exact barSync_imm_ok (by decide) f
  case badSyncAgain =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_bar_43)
    exact barSync_imm_ok (by decide) f
  case exitSync =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard5.code_bar_47)
    exact barSync_imm_ok (by decide) f
  case ret =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard5.code_exit_0)
    exact plainOk_tmpl hb (by decide) f
  case exitDealloc =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard5.code_tc_17)
    obtain ⟨n, y, h⟩ := w rfl
    exact tcDealloc_imm_ok hb h f
  case read =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_load_203)
    have h : t.regs 536 = some (b32 ((L.sharedBase + xw) % 2 ^ 32)) := by
      have h' := hat.2.2.2.2.2.2.2.2
      rwa [roleAddr_eq] at h'
    exact role_ok h (by omega) hsub f

/-- **Dispatch stops only on the exit**: the byte read is the warp's byte of a published word,
which decodes, and the return fires the exit. -/
theorem live_site {d : D} {t : TState} {ins : Instr} {o : Option TState} {v : Event}
    (low : 4 ≤ w) (high : w < 8) (initial : Bool) (hu : ∀ f, v.kind ≠ .ub f)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hfi : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) v o)
    (words : d.site = .read → ∀ ac bs, v.kind = .rd ac bs →
      bs = [(b32 (if initial then 16777730 else 50529027)).toBytes[w - 4]?])
    (hn : next L g d v = none) : v.kind = .exit := by
  obtain ⟨s, rd⟩ := d
  cases s
  case read =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_load_203)
    have h : readTarget [(b32 (if initial then 16777730 else 50529027)).toBytes[w - 4]?] =
        some (if initial then (if w - 4 = 2 then .loaderEntry else
          if w - 4 = 3 then .mmaEntry else .idleDec) else .exitSync) :=
      role_target ⟨w - 4, by omega⟩ initial
    refine absurd hn (shape_cont (P := fun e => (∀ f, e.kind ≠ .ub f) →
      (∀ ac bs, e.kind = .rd ac bs →
        bs = [(b32 (if initial then 16777730 else 50529027)).toBytes[w - 4]?]) →
      next L g ⟨.read, rd⟩ e ≠ none) hfi ⟨nofun, nofun⟩ ?_ (fun f hu' => absurd rfl (hu' f))
      hu (words rfl))
    intro u hf hu' words'
    obtain ⟨a, bs, rfl, -⟩ := fires_accessLoad (by rfl) (by rfl) (by rfl) hf
    simp only [next, words' a bs rfl, h, Option.map_some]
    nofun
  case ret =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard5.code_exit_0)
    simp only [eventTmpl, Fires] at hfi
    rw [hfi.1]
  all_goals simp [next] at hn

end
end PTX.Kernels.InklingRelDecode.Proof.Dispatch

end
end
