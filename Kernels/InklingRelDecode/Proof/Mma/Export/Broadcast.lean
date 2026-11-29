-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Common.Follow
public import Kernels.InklingRelDecode.Proof.Common.ReadFacts
public import Lemmas.Flow.PollRounds
import Kernels.InklingRelDecode.Proof.Mma.Export.ShuffleTotal
import Kernels.InklingRelDecode.Proof.Common.RoleView.Mma
import Kernels.InklingRelDecode.Flow.Code.Part038
import Kernels.InklingRelDecode.Flow.Code.Part039
import Lemmas.Flow.ShflOps

namespace PTX.Kernels.InklingRelDecode.Proof.Mma.Export
open PTX PTX.Proof PTX.Flow PTX.Frame

private theorem sent {Q L m X g k pc md a b c recv ok} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (warp : g%L.block/32=7)
    (he : X.get (g,k)=some ⟨pc,.shfl md a b c recv ok⟩) (sites : pc=2464 ∨ pc=2512) :
    a=b32 7 := by
  obtain ⟨d, t, ins, o, key, pos, hc, fire⟩ :=
    Common.RoleView.mma_event_warp_reg hp hX hf warp he (by simp)
      (by change 2422<pc; omega) (by change pc<2557; omega)
  have only (s : Site) : (s.pc=2464 → s=.qkShfl) ∧ (s.pc=2512 → s=.pvShfl) := by
    cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)
  obtain ⟨s,i,v⟩ := d
  change pc=s.pc at pos
  have hb : L.block%32=0 := by rw [hp.block]
  rcases sites with rfl|rfl
  · obtain rfl := (only s).1 pos.symm
    obtain rfl := Option.some.inj (hc.symm.trans Flow.code_2464)
    have reg := key (by decide : 464 ∈ Flow.live 2464)
    rw [warp] at reg
    obtain ⟨_,_,eq⟩ := fires_shflTmpl (mode := .idx) (d := 546) (p := none)
      (a := .reg 464) (b := .imm 0) (c := .imm 31) (mask := .imm (-1))
      (g := g) (t := t) (av := b32 7) rfl
      (by simp [readValue,readReg,reg,pure,Except.pure]) rfl rfl rfl hb rfl fire
    exact (Kind.shfl.inj (congrArg Event.kind eq)).2.1
  · obtain rfl := (only s).2 pos.symm
    obtain rfl := Option.some.inj (hc.symm.trans Flow.code_2512)
    have reg := key (by decide : 464 ∈ Flow.live 2512)
    rw [warp] at reg
    obtain ⟨_,_,eq⟩ := fires_shflTmpl (mode := .idx) (d := 563) (p := none)
      (a := .reg 464) (b := .imm 0) (c := .imm 31) (mask := .imm (-1))
      (g := g) (t := t) (av := b32 7) rfl
      (by simp [readValue,readReg,reg,pure,Except.pure]) rfl rfl rfl hb rfl fire
    exact (Kind.shfl.inj (congrArg Event.kind eq)).2.1

private theorem ordinal {Q L m X g k pc md a b c recv ok} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (_warp : g%L.block/32=7)
    (he : X.get (g,k)=some ⟨pc,.shfl md a b c recv ok⟩) (site : pc=2464 ∨ pc=2512) :
    let ord := ((X.tr g).take k).countP Execution.isShfl
    0<ord ∧ ord<1+2*Lib.blocksOf Q L (g/L.block) := by
  obtain ⟨⟨s, i, v⟩, -, pcEq, -, loop, ref, q, p, bal⟩ :=
    Common.RoleView.mma_state_view hp hX hf he (by simp)
      (by change 2422 < pc; omega) (by change pc < 2557; omega)
  have only (s : Site) : (s.pc=2464 → s=.qkShfl) ∧ (s.pc=2512 → s=.pvShfl) := by
    cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)
  change pc = s.pc at pcEq
  rcases site with rfl|rfl
  · obtain rfl := (only _).1 pcEq.symm
    change i<low v ∧ _ at loop
    change pollRound 2462 _=i+1 at q
    change pollRound 2510 _=i-1 at p
    have lim : low v=Lib.blocksOf Q L (g/L.block) := ref_count ref rfl
    change ((X.tr g).take k).countP Execution.isShfl + 1 = _ at bal
    dsimp only; omega
  · obtain rfl := (only _).2 pcEq.symm
    change 0 < i ∧ i ≤ low v ∧ _ at loop
    change pollRound 2462 _=min (i+1) (low v) at q
    change pollRound 2510 _=i at p
    have lim : low v=Lib.blocksOf Q L (g/L.block) := ref_count ref rfl
    change ((X.tr g).take k).countP Execution.isShfl + 1 = _ at bal
    dsimp only; omega

public theorem broadcast_seven {Q L m X g k pc md a b c recv ok} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (warp : g%L.block/32=7) (he : X.get (g,k)=some ⟨pc,.shfl md a b c recv ok⟩)
    (site : pc=2464 ∨ pc=2512) : recv=b32 7 := by
  let n := ((X.tr g).take k).countP Execution.isShfl
  have ⟨pos,lt⟩ := ordinal hp hX hf warp he site
  have hb : L.block%32=0 := by rw [hp.block]
  have src := Step.shflSource_lt md (show laneOf L g<32 from Nat.mod_lt _ (by decide)) b c
  obtain ⟨_,hw,cta,_,_⟩ := lane_facts hb (lt_of_get hX he) warp src
  obtain ⟨_,hit|ex⟩ := hX.shfl _ _ n _ _ _ _ _ _ _ he ⟨⟨_,_,_,_,_,_,_,he⟩,rfl⟩
  · obtain ⟨j,p,b',c',r',o',rank,get⟩ := hit
    have pos' := rank.2
    apply sent hp hX hf hw get
    exact Common.RoleView.mma_shfl_region hp hX hf hw get (pos' ▸ pos)
  · obtain ⟨j,p,get,late⟩ := ex
    have total := exited_shuffles hp hX hf words (NoUbLane.of_exit hX get) hw get
    rw [cta] at total
    dsimp [n] at late
    omega

end PTX.Kernels.InklingRelDecode.Proof.Mma.Export
