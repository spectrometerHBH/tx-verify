-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Common.Follow
public import Kernels.InklingRelDecode.Proof.Common.ReadFacts
public import Lemmas.Flow.PollRounds
import Kernels.InklingRelDecode.Proof.Common.RoleView.Loader

namespace PTX.Kernels.InklingRelDecode.Proof.Loader.Export
open PTX PTX.Flow PTX.Frame PTX.Proof

private def sites := [2378,2389,2391,2394,2396,2404,2406,2410,2412]

private def position (pc : Nat) := [2,6,7,10,11,15,16,19,20][sites.idxOf pc]!

private theorem site_info (s : Site) (h : s.pc ∈ sites) :
    (s=.arrive ∨ ∃ p b, s=.copy p b) ∧ s.position=position s.pc := by
  cases s <;> first
    | exact False.elim ((by decide : ¬ _ ∈ sites) h)
    | exact ⟨.inl rfl,rfl⟩
    | (rename_i p b; exact ⟨.inr ⟨p,b,rfl⟩,by fin_cases p <;> cases b <;> rfl⟩)
    | (rename_i p; fin_cases p <;> contradiction)

/-- Only lane zero of the loader warp announces a packet. -/
public theorem announce_lane {Q L m X g k obj tx n rel sc} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (warp : g%L.block/32=6) (he : X.get (g,k)=some ⟨2378,.arrive obj tx n rel sc⟩) :
    laneOf L g=0 :=
  (Common.RoleView.loader_packet_visit hp hX hf warp he (by simp)
    (by decide : 2344 < 2378) (by decide : 2378 < 2422)
    (fun s h => (site_info s (h ▸ (by decide : 2378 ∈ sites))).1)).1 rfl

/-- One event per packet site and successful poll ordinal, including on partial traces. -/
public theorem packet_unique {Q L m X g j k e v} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (warp : g%L.block/32=6) (first : X.get (g,j)=some e) (last : X.get (g,k)=some v)
    (pc : e.pc ∈ [2378,2389,2391,2394,2396,2404,2406,2410,2412]) (same : e.pc=v.pc)
    (nu : ∀ f, e.kind≠.ub f) (nv : ∀ f, v.kind≠.ub f) (ec : e.counts) (vc : v.counts)
    (ord : pollRound 2374 ((X.tr g).take j)=pollRound 2374 ((X.tr g).take k)) : j=k := by
  have bound : ∀ p ∈ sites, 2344 < p ∧ p < 2422 := by decide
  obtain ⟨_, d1, h1, hpc1, hd1, hc1, hl1⟩ :=
    Common.RoleView.loader_packet_visit hp hX hf warp first nu
      (bound _ pc).1 (bound _ pc).2 (fun s h => (site_info s (h ▸ pc)).1)
  obtain ⟨_, d2, h2, hpc2, hd2, hc2, hl2⟩ :=
    Common.RoleView.loader_packet_visit hp hX hf warp last nv
      (bound _ (same ▸ pc)).1 (bound _ (same ▸ pc)).2
      (fun s h => (site_info s (h ▸ same ▸ pc)).1)
  have hpos1 := (site_info d1.site (hpc1 ▸ pc)).2
  have hpos2 := (site_info d2.site (hpc2 ▸ same ▸ pc)).2
  exact Common.RoleView.loader_unique_by_rank hp hX hf words first last ec vc h1 h2 hd1 hd2
    (by rw [hc1, hc2, hl1, hl2, ord]) (by rw [hpos1, hpos2, ← hpc1, ← hpc2, same])

end PTX.Kernels.InklingRelDecode.Proof.Loader.Export
