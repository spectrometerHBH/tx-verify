-- SPDX-License-Identifier: Apache-2.0
module

public import Core.Assembly.Execution

@[expose] public section

/-! # Static event-site classification certificate over a unified Site enum

Replaces per-role `MbarRow`, `BarRow`, `MemRow`, and `TmemRow` files with a single decidable
table over the kernel's unified `Site` type. -/

namespace PTX.V5.Cert

/-- Decide whether every site in `sites` whose listed tags overlap `fam` satisfies `ok`. -/
def checkSiteTags {σ U : Type} (sites : List σ) (tags : σ → List (Nat × U))
    (fam : List Nat) (ok : U → Bool) : Bool :=
  sites.all fun s => (tags s).all fun p => !(fam.contains p.1) || ok p.2

theorem checkSiteTags_sound {σ U : Type} {sites : List σ} {tags : σ → List (Nat × U)}
    {fam : List Nat} {ok : U → Bool} (hchk : checkSiteTags sites tags fam ok = true)
    {s : σ} (hs : s ∈ sites) {id : Nat} {u : U} (ht : (id, u) ∈ tags s) (hf : id ∈ fam) :
    ok u = true := by
  have h1 := List.all_eq_true.mp hchk s hs
  have h2 := List.all_eq_true.mp h1 (id, u) ht
  have hc : fam.contains id = true := List.contains_iff_mem.mpr hf
  simp only [hc, Bool.not_true, Bool.false_or] at h2
  exact h2

/-- No site in `sites` tags any identifier in `fam`. -/
def checkSiteDisjoint {σ U : Type} (sites : List σ) (tags : σ → List (Nat × U))
    (fam : List Nat) : Bool :=
  checkSiteTags sites tags fam (fun _ => false)

theorem checkSiteDisjoint_sound {σ U : Type} {sites : List σ} {tags : σ → List (Nat × U)}
    {fam : List Nat} (hchk : checkSiteDisjoint sites tags fam = true)
    {s : σ} (hs : s ∈ sites) {id : Nat} {u : U} (ht : (id, u) ∈ tags s) (hf : id ∈ fam) :
    False := by
  have h := checkSiteTags_sound hchk hs ht hf
  cases h

end PTX.V5.Cert
