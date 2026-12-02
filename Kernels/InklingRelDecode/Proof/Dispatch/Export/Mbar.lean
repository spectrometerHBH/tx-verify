-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Iface.Objects
public import Kernels.InklingRelDecode.Proof.Common.Staged.Early
public import Kernels.InklingRelDecode.Proof.Lib.Frame5
public import Kernels.InklingRelDecode.Proof.Common.WorkerBalance
public import Kernels.InklingRelDecode.Proof.Lib.TcOperands
import Kernels.InklingRelDecode.Proof.Common.RoleView.Loader
public import Lemmas.V5.Core.Exec
public import Kernels.InklingRelDecode.Spec
public import Kernels.InklingRelDecode.Assumptions
import Kernels.InklingRelDecode.Proof.Cert.Shard4
import Kernels.InklingRelDecode.Proof.Lib.WarpVisits

/-! ## Dispatch.Export.Mbar -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Dispatch.Export
open PTX MbarRow RowCert

public theorem mbarRow {Q L m X} (_hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (_hf : Follow Q L X) : MbarRow.Dispatch Q L X := by
  intro g k e l _ he hat hm
  obtain ⟨_,h | h | h⟩ := hat
  · obtain ⟨_,hs,_⟩ := region_source dispatch_sites hX he hm h.1 h.2
    contradiction
  · obtain ⟨_,hs,_⟩ := region_source dispatch_sites_1 hX he hm h.1 h.2
    contradiction
  · obtain ⟨_,hs,_⟩ := region_source dispatch_sites_2 hX he hm h.1 h.2
    contradiction

end PTX.Kernels.InklingRelDecode.Proof.Dispatch.Export

end

/-! ## Dispatch.Export.CollLast -/

section

public section

/-! # What follows a blocking event of the dispatch loop

A blocking event of the dispatch loop (the rendezvous of the idle rounds and of the exit) is
followed by a state at no collective. The machine does not stop after it. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Dispatch.Export
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

private theorem blk_sites : ∀ s : Dispatch.Site, s ≠ .loaderEntry → s ≠ .mmaEntry →
    s.pc ∈ Lib.blockPcs → s = .idleDec ∨ s = .idleSync ∨ s = .idleSyncAgain ∨ s = .idleInc ∨
      s = .head ∨ s = .sync ∨ s = .badSync ∨ s = .badSyncAgain ∨ s = .exitSync ∨
      s = .exitDealloc := by
  intro s
  cases s <;> decide +kernel

private theorem next_block {L g} (d : Dispatch.D) (e : Event) (h1 : d.site ≠ .loaderEntry)
    (h2 : d.site ≠ .mmaEntry) (hb : d.site.pc ∈ Lib.blockPcs) :
    ∃ d', Dispatch.next L g d e = some (some d') ∧
      d'.site ≠ .loaderEntry ∧ d'.site ≠ .mmaEntry ∧
      (isWarpAt d'.site.pc = true → (d.site.pc, d'.site.pc) ∈ Lib.pairs) := by
  rcases blk_sites _ h1 h2 hb with h | h | h | h | h | h | h | h | h | h <;>
    simp only [Dispatch.next, h]
  all_goals first
    | exact ⟨_, rfl, nofun, nofun,
        by intro h; dsimp only at h ⊢; revert h; decide +kernel⟩
    | (repeat' split
       all_goals exact ⟨_, rfl, nofun, nofun,
         by intro h; dsimp only at h ⊢; revert h; decide +kernel⟩)

public theorem block {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g, k) = some e) (hu : ∀ f, e.kind ≠ .ub f) (nu : NoUbBefore X g k)
    (hr : 2333 ≤ e.pc ∧ e.pc ≤ 2338 ∨ e.pc = 2557 ∨ e.pc = 2558 ∨ 2853 ≤ e.pc ∧ e.pc ≤ 2854)
    (hb : e.pc ∈ Lib.blockPcs) :
    Lib.BlockFacts (thread Q L) (CollAt Q L) X g k e :=
  Common.RoleView.dispatch_block hp hX hf he hu nu hr hb
    (fun d h1 h2 hpc => next_block d e h1 h2 (hpc ▸ hb))

end PTX.Kernels.InklingRelDecode.Proof.Dispatch.Export

end
end

/-! ## Dispatch.Export.RoleAddress -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Dispatch.Export
open PTX.V5.Core (b32)
open PTX PTX.Proof

private def roleLoad : MemAccess :=
  { kind := .load, space := some (.shared .cta), sem := .weak, elem := .int .b 8,
    ext := .zero 32, addr := ⟨.reg 536 32,213332⟩, dsts := [some 535] }

private theorem access {A L g t o a bs v}
    (reg : t.regs 536=some (b32 v)) (small : v+213332<2^32) (sub : t.sub=0)
    (fire : Fires 2340 (eventTmpl A L g t (.mem roleLoad)) ⟨2340,.rd a bs⟩ o) :
    a.loc=⟨.shared,g/L.block,v+213332⟩ ∧ a.size=1 := by
  have rule : roleLoad.rule=some .threadAccess := rfl
  have space : roleLoad.locSpace?=none := rfl
  have bits := V5.Core.readBits_b32 (L := L) (g := g) reg (show v<2^32 by omega)
  have wrap : wrapAddr 32 (BitVec.ofNat 64 v) 213332=v+213332 := by
    simp only [wrapAddr,BitVec.ofInt_ofNat,truncBits,BitVec.toNat_ofNat,BitVec.toNat_add]
    omega
  have bound : v % 2^64 < 2^32 := by omega
  simp only [eventTmpl,memTmpl,rule,space,accessTmpl] at fire
  rw [accessAcc_of_weak (a := roleLoad) rfl] at fire
  simp only [roleLoad,accessLoc,
    readReg,reg,b32,bits,bind,Except.bind,pure,Except.pure,BitVec.toNat_ofNat,bound,wrap,elemAcc,
    sub,Loc.at,DType.width] at fire
  simp only [↓reduceIte,show (false || ({ } : CacheHints).globalOnly || 1 == 8 ||
    1 == 4 && 8 == 64)=false by decide,Bool.false_and,Bool.false_eq_true] at fire
  simp only [Nat.reduceDiv,Nat.mul_one,Nat.mod_one,show ¬(1=0 ∨ (0:Nat)≠0) by decide,
    ↓reduceIte] at fire
  obtain ⟨_,_,eq,_⟩ := fire
  cases eq
  exact ⟨rfl,rfl⟩

/-- Each worker warp reads its own byte of the role word at both dispatch rounds. -/
public theorem role_address {Q L m X g k a bs} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some ⟨2340,.rd a bs⟩) :
    4≤g%L.block/32 ∧ g%L.block/32<8 ∧ a.size=1 ∧
    a.loc=⟨.shared,g/L.block,L.sharedBase+213336+(g%L.block/32-4)⟩ := by
  obtain ⟨low, t, ins, o, hc, fire, sub, reg⟩ :=
    Common.RoleView.dispatch_read_fired hp hX he
  change kernel.code[2340]?=some ins at hc
  obtain rfl := Option.some.inj (hc.symm.trans (code_at% 2340))
  have room := hp.sharedRange
  change L.sharedBase+213340≤2^18 at room
  change 128≤g%L.block at low
  have high : g%L.block<256 := by rw [hp.block]; omega
  change Fires 2340 (eventTmpl Assumptions.all L g t (.mem roleLoad)) _ _ at fire
  generalize Assumptions.all = A at fire
  have get := access (L := L) (g := g) (A := A) (a := a) (bs := bs) (o := o)
    reg (by omega) sub
  obtain ⟨loc,size⟩ := get fire
  refine ⟨by omega,by omega,size,?_⟩
  rw [loc]
  exact congrArg (Loc.mk .shared (g/L.block)) (by omega)

end PTX.Kernels.InklingRelDecode.Proof.Dispatch.Export

end
