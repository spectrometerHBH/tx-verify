-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Iface.Values
public import Kernels.TmlFa4Fwd.Proof.Lib.Geom

public section

/-! # The tiles of the CTAs (`Ref/Tiles.lean`)

A CTA's work item is the scheduler's (`tileMap`): its request is the one whose work interval
holds the CTA (`Work`), its first row and head are the assigned coordinates
(`Epilogue.assignedCoordinates`), and its K/V blocks are those of the used keys and of the keys
up to the tile's last row (`tileBlocks`). The map covers every query row of every head exactly
once (`tileCover`).

Pure schedule arithmetic over `Lib/Geom.lean`. Ported from the old
`Protocol/Values/TileGeom.lean` (`Work`, `workTile`, `tileOf`, `tileOk`) and
`LdWarp/TileNum.lean` (`tileBlocks`). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Thread
open PTX
open PTX.Kernels.TmlFa4Fwd.Proof.Iface (Tile TileOk TileMap TileCover)

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0}

/-- The K/V blocks of tile `t` of request `b`: the blocks of the used keys and of the keys up to
the tile's last row. -/
@[expose] def tileBlocks (p : Params) (b t : Nat) : Nat :=
  min ((p.kLength b + 127) / 128) ((256 * t + p.kLength b - p.qLength b + 256 + 127) / 128)

/-- The work interval of request `b` holds CTA `c`. -/
@[expose] def Work (p : Params) (c b : Nat) : Prop :=
  b < p.batch ∧ tilePrefix p b * p.heads ≤ c ∧ c < tilePrefix p (b + 1) * p.heads

theorem Work.unique {c b b' : Nat} (h : Work p c b) (h' : Work p c b') : b = b' := by
  obtain ⟨-, h1, h2⟩ := h
  obtain ⟨-, h1', h2'⟩ := h'
  rcases lt_trichotomy b b' with hlt | hlt | hlt
  · have := Nat.mul_le_mul_right p.heads (tilePrefix_mono p (show b + 1 ≤ b' from hlt))
    omega
  · exact hlt
  · have := Nat.mul_le_mul_right p.heads (tilePrefix_mono p (show b' + 1 ≤ b from hlt))
    omega

/-- The tile of CTA `c` in request `b`. -/
@[expose] def workTile (p : Params) (c b : Nat) : Tile where
  batch := b
  head := (Epilogue.assignedCoordinates p b c).2
  row := 256 * (Epilogue.assignedCoordinates p b c).1
  n := tileBlocks p b (Epilogue.assignedCoordinates p b c).1

open Classical in
/-- **The tile of each CTA** (`none` past the scheduled work). -/
@[expose] def tileMap (p : Params) (L : Launch) : TileMap := fun c =>
  if h : c < L.grid ∧ ∃ b, Work p c b then some (workTile p c h.2.choose) else none

theorem tileMap_eq {c b : Nat} (hc : c < L.grid) (h : Work p c b) :
    tileMap p L c = some (workTile p c b) := by
  have hh : c < L.grid ∧ ∃ b, Work p c b := ⟨hc, b, h⟩
  unfold tileMap
  rw [dite_eq_left hh, hh.2.choose_spec.unique h]

theorem tileMap_some {c : Nat} {t : Tile} (h : tileMap p L c = some t) :
    c < L.grid ∧ ∃ b, Work p c b ∧ t = workTile p c b := by
  unfold tileMap at h
  split at h
  · rename_i hh
    exact ⟨hh.1, _, hh.2.choose_spec, (Option.some.inj h).symm⟩
  · cases h

/-- **The tile of a CTA is in range**, and its blocks hold its rows' keys. -/
theorem tileOk (hp : Pre p L m) {c : Nat} {t : Tile} (h : tileMap p L c = some t) :
    c < L.grid ∧ TileOk p t := by
  obtain ⟨hc, b, ⟨hb, hlo, hhi⟩, rfl⟩ := tileMap_some h
  obtain ⟨hv1, hv2⟩ := Epilogue.assignedCoordinates_valid hp hlo hhi
  obtain ⟨-, hl, -⟩ := hp.lengths b hb
  refine ⟨hc, hb, hv2, ?_, fun st hst ρ hρ hv => ?_⟩
  · simp only [workTile, tileBlocks]
    omega
  · simp only [workTile, Iface.Tile.Valid, Iface.Tile.rowOf] at hv ⊢
    simp only [tileBlocks, Params.keyCount]
    omega

/-- Two tiles of the map holding the same row of the same head are one CTA's, at one place. -/
theorem tile_unique (hp : Pre p L m) {c c' : Nat} {t t' : Tile} {st st' ρ ρ' : Nat}
    (hT : tileMap p L c = some t) (hT' : tileMap p L c' = some t') (hst : st < 2)
    (hst' : st' < 2) (hρ : ρ < 128) (hρ' : ρ' < 128) (_ : t.Valid p st ρ)
    (hb : t.batch = t'.batch) (hh : t.head = t'.head) (hr : t.rowOf st ρ = t'.rowOf st' ρ') :
    c = c' ∧ st = st' ∧ ρ = ρ' := by
  obtain ⟨-, b, hW, rfl⟩ := tileMap_some hT
  obtain ⟨-, b', hW', rfl⟩ := tileMap_some hT'
  simp only [workTile] at hb hh hr
  subst hb
  simp only [Iface.Tile.rowOf] at hr
  have hHeads : 0 < p.heads := by
    unfold Params.heads
    have := hp.shape.2.2.1
    omega
  have hw := sectionWidth_pos (tiles := requestTiles p b) hHeads
  have hIn : ∀ {c}, Work p c b → c - tilePrefix p b * p.heads < requestTiles p b * p.heads := by
    intro c₀ hW
    have := hW.2.1
    have := hW.2.2
    rw [tilePrefix_succ, Nat.add_mul] at this
    omega
  obtain ⟨-, -, he⟩ := sectionItem_coords hw (hIn hW)
  obtain ⟨-, -, he'⟩ := sectionItem_coords hw (hIn hW')
  have h1 : (Epilogue.assignedCoordinates p b c).1 = (Epilogue.assignedCoordinates p b c').1 :=
    by omega
  have hst : st = st' := by omega
  refine ⟨?_, hst, by omega⟩
  unfold Epilogue.assignedCoordinates at h1 hh
  rw [h1, hh] at he
  have := hW.2.1
  have := hW'.2.1
  omega


/-- **The tile map covers every query row of every head once.** -/
theorem tileCover (hp : Pre p L m) : TileCover p L (tileMap p L) where
  ok _ _ h := tileOk hp h
  cover b hb h hh r hr := by
    obtain ⟨hc, hlo, hhi, hco⟩ := hp.row_workItem hb hr hh
    refine ⟨_, _, r % 256 / 128, r % 128, tileMap_eq hc ⟨hb, hlo, hhi⟩, rfl, ?_, by omega,
      by omega, ?_⟩
    · show (Epilogue.assignedCoordinates p b _).2 = h
      rw [Epilogue.assignedCoordinates, hco]
    · show 256 * (Epilogue.assignedCoordinates p b _).1 + 128 * (r % 256 / 128) + r % 128 = r
      rw [Epilogue.assignedCoordinates, hco]
      omega
  unique := tile_unique hp
  row_align h := by
    obtain ⟨-, b, -, rfl⟩ := tileMap_some h
    simp only [workTile]
    omega

end
end PTX.Kernels.TmlFa4Fwd.Proof.Thread
