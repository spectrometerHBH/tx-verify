-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Dispatch.Machine
public import Kernels.InklingRelDecode.Proof.Lib.BarOne
public import Kernels.InklingRelDecode.Proof.Lib.RegLedger
public import Kernels.InklingRelDecode.Proof.Lib.BarSync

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
open PTX PTX.Flow PTX.Proof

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
open PTX PTX.Flow

/-- No event payload stops an active Dispatch fragment. -/
public theorem no_stop {L g d e} (live : d.site ≠ .loaderEntry ∧ d.site ≠ .mmaEntry) :
    next L g d e ≠ some none := by
  intro stop
  cases hs : d.site <;> simp only [next,hs] at stop
  all_goals repeat' first | (solve | cases stop) | (solve | simp [hs] at live) | split at stop
  all_goals rename_i bs _; cases h : readTarget bs <;> simp [h] at stop

end PTX.Kernels.InklingRelDecode.Proof.Dispatch
end
