-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Ref.Defs

public section

/-! # The prologue's concrete-state predicate (Flow-free)

`AtD L g d t` states the prologue's registers the thread still needs at site `d.site`, as
semantic register equalities: the parameter words (`ParamRegs`), the shared base, the broadcast
warp index, the CTA's parity and the barrier addresses computed so far (`Stage`), and at each
site the operands of its own event (the shuffles' sources, the initializations' counts, the
warp tests a branch after the event reads).

The register indices are named after the PTX registers they hold (`Cert.Regs` anchors; the
implementation `PrologueV5.lean` checks each name against its anchor). The abstract states,
`next` and `Inv` are those of `Ref/Defs.lean`. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Prologue
open PTX PTX.Proof PTX.V5.Core

noncomputable section

/-! ### Register names -/

/-- `%r330`: `seqlen_k`. -/
abbrev rSk : Nat := 665
/-- `%r331`, `%r332`: the query-block divisor and its multiplier. -/
abbrev rNb : Nat := 666
abbrev rNbMul : Nat := 667
/-- `%r333`, `%r334`: the head divisor and its multiplier. -/
abbrev rH : Nat := 668
abbrev rHMul : Nat := 669
/-- `%rs2 .. %rs5`: the divisors' shift bytes. -/
abbrev rNbS1 : Nat := 309
abbrev rNbS2 : Nat := 310
abbrev rHS1 : Nat := 311
abbrev rHS2 : Nat := 312
/-- `%rd1 .. %rd4`: the tensor-map parameter addresses (`param_7 .. param_4`). -/
abbrev rMapO : Nat := 3941
abbrev rMapV : Nat := 3942
abbrev rMapK : Nat := 3943
abbrev rMapQ : Nat := 3944
/-- `%r335`: the dynamic shared base, the first shuffle's source. -/
abbrev rSmemSym : Nat := 670
/-- `%r2`: the broadcast shared base. -/
abbrev rSmem : Nat := 337
/-- `%r343`, `%r344`: the warp index and its first broadcast. -/
abbrev rWarpTid : Nat := 678
abbrev rWarpBc : Nat := 679
/-- `%r1`: the broadcast warp index. -/
abbrev rWarp : Nat := 336
/-- `%r3`: the CTA's parity in its pair. -/
abbrev rPar : Nat := 338
/-- `%r621`: the handshake barrier (`+320`). -/
abbrev rBar320 : Nat := 956
/-- `%r347`: the handshake barrier's count. -/
abbrev rCnt320 : Nat := 682
/-- `%p5`: the test `warp ≠ 0` before the first fence. -/
abbrev pFence0 : Nat := 5
/-- `%r421`: `+16`. -/
abbrev rBar16 : Nat := 756
/-- `%p11`, `%r352`: the test `warp ≠ 0` and the cluster rank before its broadcast. -/
abbrev pShfl3 : Nat := 11
abbrev rRankSrc : Nat := 687
/-- `%r4`: the broadcast cluster rank. -/
abbrev rRank : Nat := 339
/-- `%rs1`: the multicast mask. -/
abbrev rMask : Nat := 308
/-- `%r354`, `%r355`: the rank's rounding terms. -/
abbrev rRankSum : Nat := 689
abbrev rRankEven : Nat := 690
/-- `%r5`, `%r6`, `%r600`: `+128`, `+144`, `+160`. -/
abbrev rBar128 : Nat := 340
abbrev rBar144 : Nat := 341
abbrev rBar160 : Nat := 935
/-- `%r7`: the leader CTA's rank. -/
abbrev rLead : Nat := 342
/-- `%r2915`, `%r635`, `%r8`, `%r2916`: `+192`, `+256`, `+240`, `+272`. -/
abbrev rBar192 : Nat := 3250
abbrev rBar256 : Nat := 970
abbrev rBar240 : Nat := 343
abbrev rBar272 : Nat := 3251
/-- `%r3601`: the cluster index. -/
abbrev rCluster : Nat := 3936

/-- The count register of election `e`'s initializations (`%r349`, `%r351`, `%r363`, ...). -/
@[expose] def rInitCnt (e : Fin 14) : Nat :=
  match e.val with
  | 0 => 684 | 1 => 686 | 2 => 698 | 3 => 700 | 4 => 702 | 5 => 704 | 6 => 709
  | 7 => 711 | 8 => 713 | 9 => 715 | 10 => 717 | 11 => 719 | 12 => 721 | _ => 723

/-! ### Register groups -/

/-- The parameter words and the tensor-map parameter addresses. -/
@[expose] def ParamRegs (L : Launch) (t : TState) : Prop :=
  t.regs rSk = some (b32 (skOf L)) ∧
  t.regs rNb = some (b32 (divWord L "11" 0)) ∧
  t.regs rNbMul = some (b32 (divWord L "11" 1)) ∧
  t.regs rH = some (b32 (divWord L "12" 0)) ∧
  t.regs rHMul = some (b32 (divWord L "12" 1)) ∧
  t.regs rNbS1 = some (.bits 16 (BitVec.ofNat 64 (divShift L "11" 0))) ∧
  t.regs rNbS2 = some (.bits 16 (BitVec.ofNat 64 (divShift L "11" 1))) ∧
  t.regs rHS1 = some (.bits 16 (BitVec.ofNat 64 (divShift L "12" 0))) ∧
  t.regs rHS2 = some (.bits 16 (BitVec.ofNat 64 (divShift L "12" 1))) ∧
  t.regs rMapO = some (.ptr 64 false (.param (param "7")) 0) ∧
  t.regs rMapV = some (.ptr 64 false (.param (param "6")) 0) ∧
  t.regs rMapK = some (.ptr 64 false (.param (param "5")) 0) ∧
  t.regs rMapQ = some (.ptr 64 false (.param (param "4")) 0)

/-- The registers after the warp-index broadcast: the parameters, the shared base, the warp
index, the CTA's parity and the handshake barrier. -/
@[expose] def Common (L : Launch) (g : Nat) (t : TState) : Prop :=
  ParamRegs L t ∧
  t.regs rSmem = some (sb L 0) ∧
  t.regs rWarp = some (b32 (warpOf L g)) ∧
  t.regs rPar = some (b32 (ctaOf L g % 2)) ∧
  t.regs rBar320 = some (sb L 320)

/-- The registers after the rank broadcast: the rank, the multicast mask and `+16`. -/
@[expose] def Ranked (L : Launch) (g : Nat) (t : TState) : Prop :=
  Common L g t ∧
  t.regs rBar16 = some (sb L 16) ∧
  t.regs rRank = some (b32 (rankOf L g)) ∧
  t.regs rMask = some (.bits 16 (BitVec.ofNat 64 3))

/-- The registers live at the elections and initializations of warp 0, by the barrier
addresses computed so far (`k`: `1` before `+16`, `2` before the rank broadcast, `3` before
`+128`, `4` before `+144`, `5` before `+160`, `6` before `+192`, `7` before `+240/+256`, `8`
before `+272`, `9` after). -/
@[expose] def Stage (L : Launch) (g : Nat) (k : Nat) (t : TState) : Prop :=
  match k with
  | 0 | 1 => Common L g t
  | 2 => Common L g t ∧ t.regs rBar16 = some (sb L 16)
  | 3 => Ranked L g t ∧
    t.regs rRankSum = some (b32 (rankOf L g)) ∧ t.regs rRankEven = some (b32 0)
  | 4 => Ranked L g t ∧
    t.regs rRankSum = some (b32 (rankOf L g)) ∧ t.regs rRankEven = some (b32 0) ∧
    t.regs rBar128 = some (sb L 128)
  | 5 => Ranked L g t ∧
    t.regs rRankSum = some (b32 (rankOf L g)) ∧ t.regs rRankEven = some (b32 0) ∧
    t.regs rBar128 = some (sb L 128) ∧ t.regs rBar144 = some (sb L 144)
  | 6 => Ranked L g t ∧
    t.regs rBar128 = some (sb L 128) ∧ t.regs rBar160 = some (sb L 160) ∧
    t.regs rLead = some (b32 0)
  | 7 => Ranked L g t ∧
    t.regs rBar128 = some (sb L 128) ∧ t.regs rBar160 = some (sb L 160) ∧
    t.regs rLead = some (b32 0) ∧ t.regs rBar192 = some (sb L 192)
  | 8 => Ranked L g t ∧
    t.regs rBar128 = some (sb L 128) ∧ t.regs rBar160 = some (sb L 160) ∧
    t.regs rLead = some (b32 0) ∧ t.regs rBar192 = some (sb L 192) ∧
    t.regs rBar256 = some (sb L 256) ∧ t.regs rBar240 = some (sb L 240)
  | _ => Ranked L g t ∧
    t.regs rBar128 = some (sb L 128) ∧ t.regs rBar160 = some (sb L 160) ∧
    t.regs rLead = some (b32 0) ∧ t.regs rBar192 = some (sb L 192) ∧
    t.regs rBar256 = some (sb L 256) ∧ t.regs rBar240 = some (sb L 240) ∧
    t.regs rBar272 = some (sb L 272)

/-- The stage of election `e`. -/
@[expose] def electStage (e : Fin 14) : Nat :=
  match e.val with
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 | 4 => 4 | 5 => 5 | 6 => 6 | 7 | 8 | 9 | 10 => 7
  | 11 | 12 => 8 | _ => 9

/-! ### The concrete-state predicate -/

/-- The registers the thread needs at prologue site `s`. -/
@[expose] def Regs (L : Launch) (g : Nat) (s : Site) (t : TState) : Prop :=
  match s with
  | .shfl0 => ParamRegs L t ∧ t.regs rSmemSym = some (sb L 0)
  | .shfl1 => ParamRegs L t ∧ t.regs rSmem = some (sb L 0) ∧
    t.regs rWarpTid = some (b32 (warpOf L g))
  | .shfl2 => ParamRegs L t ∧ t.regs rSmem = some (sb L 0) ∧
    t.regs rWarpBc = some (b32 (warpOf L g))
  | .elect12 => Common L g t
  | .init320 => Common L g t ∧ t.regs rCnt320 = some (b32 32)
  | .fence0 => Common L g t ∧ t.regs pFence0 = some (.pred (decide (warpOf L g ≠ 0)))
  | .elect e => Stage L g (electStage e) t
  | .init j => Stage L g (electStage (groupOf j)) t ∧
    t.regs (rInitCnt (groupOf j)) = some (b32 (FBar.ofInit j).count)
  | .shfl3 => Common L g t ∧ t.regs rBar16 = some (sb L 16) ∧
    t.regs pShfl3 = some (.pred (decide (warpOf L g ≠ 0))) ∧
    t.regs rRankSrc = some (b32 (rankOf L g))
  | .fence1 | .clArrive | .clWait => Stage L g 9 t

/-- **A thread at prologue state `d`**: at the site's instruction, no pending sub-step, and the
registers the rest of the prologue and the roles' entries read. -/
@[expose] def AtD (L : Launch) (g : Nat) (d : D) (t : TState) : Prop :=
  t.pc = d.site.pc ∧ t.sub = 0 ∧ t.acc = [] ∧ t.fault = none ∧ Regs L g d.site t

theorem atD_pc {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD L g d t) :
    t.pc = d.site.pc := h.1

theorem atD_sub {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD L g d t) :
    t.sub = 0 := h.2.1

theorem atD_acc {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD L g d t) :
    t.acc = [] := h.2.2.1

theorem atD_fault {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD L g d t) :
    t.fault = none := h.2.2.2.1

/-! ### The event classes of the prologue's sites -/

/-- The event a prologue site fires, when the machine continues. -/
@[expose] def EvOk (L : Launch) (g : Nat) : Site → Kind → Prop
  | .shfl0, k | .shfl1, k | .shfl2, k | .shfl3, k => ∃ md a b c r ok, k = .shfl md a b c r ok
  | .elect12, k | .elect _, k => ∃ i l, k = .elect 4294967295 i l
  | .init j, k => k = .mbInit (FBar.loc L (ctaOf L g) (FBar.ofInit j)) (FBar.ofInit j).count
  | .init320, k => k = .mbInit (FBar.loc L (ctaOf L g) .dealloc) FBar.dealloc.count
  | .fence0, k | .fence1, k => k = .fenceMbarInit
  | .clArrive, k | .clWait, k => ∃ op, k = .cluster op

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Prologue
