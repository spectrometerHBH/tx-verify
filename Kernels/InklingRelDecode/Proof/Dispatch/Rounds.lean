-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Dispatch.Machine
public import Kernels.InklingRelDecode.Proof.Lib.RegLedger
import Mathlib.Tactic.FinCases

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Dispatch
open PTX PTX.Flow PTX.Proof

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
open PTX PTX.Flow PTX.Proof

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
open PTX PTX.Flow PTX.Proof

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
open PTX PTX.Flow PTX.Proof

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
