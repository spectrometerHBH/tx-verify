-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Ref.Sites
public import Kernels.FlashAttn4Fwd.Proof.Contracts
public import Kernels.FlashAttn4Fwd.Proof.Bars

public section

/-! # Flow-free abstract states shared by the V5 thread machine

* The roles (`RoleKind`, `RoleKind.ofWarp`, `RoleKind.entry`).
* The prologue's abstract states (`Prologue.Site`, `Prologue.D`, `Prologue.Inv`, `Prologue.next`)
  and the registers it hands to every role at the cluster wait (`Prologue.Base`).
* The static schedule of the loader and the epilogue (`Work`): the launch data the roles read,
  and the 32-bit words the code computes from them (`workW`, `qbW`, ...).

The definitions are those of the Flow-based thread layer, restated over `Lemmas.V5` (`b32` is
`PTX.V5.Core.b32`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.V5.Core

noncomputable section

/-- The roles a thread takes after the prologue. -/
inductive RoleKind where
  | loader | mma | store | softmax | corr | idle
  deriving DecidableEq

/-- The role of warp `w`: warps 0-7 compute the softmax, 8-11 correct, 12 issues the MMAs, 13
stores the output, 14 loads, 15 idles. -/
@[expose] def RoleKind.ofWarp (w : Nat) : RoleKind :=
  if w = 14 then .loader
  else if w = 15 then .idle
  else if w = 12 then .mma
  else if w = 13 then .store
  else if w < 8 then .softmax
  else .corr

/-- The role's first instruction, its `setmaxnreg`. -/
@[expose] def RoleKind.entry : RoleKind → Nat
  | .idle => Ref.Sites.setMaxReg_0
  | .loader => Ref.Sites.setMaxReg_1
  | .mma => Ref.Sites.setMaxReg_2
  | .store => Ref.Sites.setMaxReg_3
  | .softmax => Ref.Sites.setMaxReg_4
  | .corr => Ref.Sites.setMaxReg_5

namespace Prologue

/-- The prologue's sites. -/
inductive Site where
  | shfl0 | shfl1 | shfl2
  /-- Warp 12's election and its leader's initialization of the handshake barrier. -/
  | elect12 | init320
  | fence0
  /-- Warp 0's election `e` (`elect_{e+1}`). -/
  | elect (e : Fin 14)
  /-- Warp 0's initialization `j` (`mbarInit_{j+1}`), of `FBar.ofInit j`. -/
  | init (j : Fin 36)
  | shfl3 | fence1 | clArrive | clWait
  deriving DecidableEq

@[expose] def Site.pc : Site → Nat
  | .shfl0 => Ref.Sites.shfl_0
  | .shfl1 => Ref.Sites.shfl_1
  | .shfl2 => Ref.Sites.shfl_2
  | .elect12 => Ref.Sites.elect_0
  | .init320 => Ref.Sites.mbarInit_0
  | .fence0 => Ref.Sites.fenceMbarInit_0
  | .elect e => Ref.Sites.elect.getD (e.val + 1) 0
  | .init j => Ref.Sites.mbarInit.getD (j.val + 1) 0
  | .shfl3 => Ref.Sites.shfl_3
  | .fence1 => Ref.Sites.fenceMbarInit_1
  | .clArrive => Ref.Sites.clusterArrive_0
  | .clWait => Ref.Sites.clusterWait_0

/-- A prologue state: the next event. -/
structure D where
  site : Site

/-! ### Warp 0's elections and their initialization groups -/

/-- The election whose leader performs initialization `j`: elections 0, 1 initialize two
barriers each, elections 2, 3 six each, the others two each. -/
@[expose] def groupOf (j : Fin 36) : Fin 14 :=
  ⟨if j.val < 4 then j.val / 2 else if j.val < 16 then 2 + (j.val - 4) / 6
    else 4 + (j.val - 16) / 2, by split_ifs <;> omega⟩

/-- The first initialization of election `e`'s group. -/
@[expose] def groupStart (e : Fin 14) : Fin 36 :=
  ⟨if e.val < 2 then 2 * e.val else if e.val < 4 then 4 + 6 * (e.val - 2)
    else 16 + 2 * (e.val - 4), by split_ifs <;> omega⟩

/-- The size of election `e`'s group. -/
@[expose] def groupSize (e : Fin 14) : Nat := if e.val = 2 ∨ e.val = 3 then 6 else 2

/-- Where warp 0 goes after election `e`'s group, or after the election for the lanes it did
not elect: the next election, the rank broadcast after election 1, the fence after the last. -/
@[expose] def afterGroup (e : Fin 14) : Site :=
  if e.val = 1 then .shfl3
  else if h : e.val + 1 < 14 then .elect ⟨e.val + 1, h⟩
  else .fence1

/-- The site after initialization `j`: the next of its group, or the site after the group. -/
@[expose] def initNext (j : Fin 36) : Site :=
  if h : j.val + 1 < 36 ∧ j.val + 1 < (groupStart (groupOf j)).val + groupSize (groupOf j) then
    .init ⟨j.val + 1, h.1⟩
  else afterGroup (groupOf j)

/-! ### Register values -/

/-- A shared address `off` bytes above the dynamic shared base. -/
@[expose] def sb (L : Launch) (off : Nat) : Value := b32 (L.sharedBase + off)

/-- The registers every thread holds at the cluster wait (`clWait`), the prologue's hand-off to
the roles: the parameter words, the four tensor-map parameter addresses, the shared base and the
barrier addresses above it, the warp index `w`, the CTA's parity, the cluster rank `rk`, the
multicast mask, the leader rank and the cluster index. These are the registers live there. -/
structure Base (L : Launch) (g w rk : Nat) (t : TState) : Prop where
  sk : t.regs 665 = some (b32 (skOf L))
  nbDiv : t.regs 666 = some (b32 (divWord L "11" 0))
  nbMul : t.regs 667 = some (b32 (divWord L "11" 1))
  hDiv : t.regs 668 = some (b32 (divWord L "12" 0))
  hMul : t.regs 669 = some (b32 (divWord L "12" 1))
  nbS1 : t.regs 309 = some (.bits 16 (BitVec.ofNat 64 (divShift L "11" 0)))
  nbS2 : t.regs 310 = some (.bits 16 (BitVec.ofNat 64 (divShift L "11" 1)))
  hS1 : t.regs 311 = some (.bits 16 (BitVec.ofNat 64 (divShift L "12" 0)))
  hS2 : t.regs 312 = some (.bits 16 (BitVec.ofNat 64 (divShift L "12" 1)))
  map7 : t.regs 3941 = some (.ptr 64 false (.param (param "7")) 0)
  map6 : t.regs 3942 = some (.ptr 64 false (.param (param "6")) 0)
  map5 : t.regs 3943 = some (.ptr 64 false (.param (param "5")) 0)
  map4 : t.regs 3944 = some (.ptr 64 false (.param (param "4")) 0)
  smem : t.regs 337 = some (sb L 0)
  warp : t.regs 336 = some (b32 w)
  parity : t.regs 338 = some (b32 (ctaOf L g % 2))
  rank : t.regs 339 = some (b32 rk)
  mask : t.regs 308 = some (.bits 16 (BitVec.ofNat 64 3))
  lead : t.regs 342 = some (b32 0)
  cluster : t.regs 3936 = some (b32 (clusterOf L g))
  bar16 : t.regs 756 = some (sb L 16)
  bar128 : t.regs 340 = some (sb L 128)
  bar160 : t.regs 935 = some (sb L 160)
  bar192 : t.regs 3250 = some (sb L 192)
  bar240 : t.regs 343 = some (sb L 240)
  bar256 : t.regs 970 = some (sb L 256)
  bar272 : t.regs 3251 = some (sb L 272)
  bar320 : t.regs 956 = some (sb L 320)

/-- Only warp 0 runs the elections and initializations of the 36 barriers, only warp 12 the
handshake barrier's. -/
structure Inv (L : Launch) (g : Nat) (d : D) : Prop where
  warp0 : (∃ e, d.site = .elect e) ∨ (∃ j, d.site = .init j) → warpOf L g = 0
  warp12 : d.site = .elect12 ∨ d.site = .init320 → warpOf L g = 12

/-- The abstract successor after event `e`; at the cluster wait, the thread's role. -/
@[expose] def next (L : Launch) (g : Nat) (d : D) (e : Event) : Option (Option (D ⊕ RoleKind)) :=
  match d.site with
  | .shfl0 =>
    match e.kind with
    | .shfl _ _ _ _ (.bits wd v) _ =>
      some (if wd = 32 ∧ v = BitVec.ofNat 64 L.sharedBase then some (.inl ⟨.shfl1⟩) else none)
    | .shfl .. => some none
    | _ => none
  | .shfl1 =>
    match e.kind with
    | .shfl _ _ _ _ (.bits wd v) _ =>
      some (if wd = 32 ∧ v = BitVec.ofNat 64 (warpOf L g) then some (.inl ⟨.shfl2⟩) else none)
    | .shfl .. => some none
    | _ => none
  | .shfl2 =>
    match e.kind with
    | .shfl _ _ _ _ (.bits wd v) _ =>
      some (if wd = 32 ∧ v = BitVec.ofNat 64 (warpOf L g) then
        some (.inl ⟨if warpOf L g = 12 then .elect12 else .fence0⟩) else none)
    | .shfl .. => some none
    | _ => none
  | .elect12 =>
    match e.kind with
    | .elect _ _ ld => some (some (.inl ⟨if laneOf L g = ld then .init320 else .fence0⟩))
    | _ => none
  | .init320 => some (some (.inl ⟨.fence0⟩))
  | .fence0 => some (some (.inl ⟨if warpOf L g = 0 then .elect 0 else .shfl3⟩))
  | .elect k =>
    match e.kind with
    | .elect _ _ ld =>
      some (some (.inl ⟨if laneOf L g = ld then .init (groupStart k) else afterGroup k⟩))
    | _ => none
  | .init j => some (some (.inl ⟨initNext j⟩))
  | .shfl3 =>
    match e.kind with
    | .shfl _ _ _ _ (.bits wd v) _ =>
      some (if wd = 32 ∧ v = BitVec.ofNat 64 (rankOf L g) then
        some (.inl ⟨if warpOf L g = 0 then .elect 2 else .fence1⟩) else none)
    | .shfl .. => some none
    | _ => none
  | .fence1 => some (some (.inl ⟨.clArrive⟩))
  | .clArrive => some (some (.inl ⟨.clWait⟩))
  | .clWait => some (some (.inr (RoleKind.ofWarp (warpOf L g))))

end Prologue

/-- The register holding the item count (`param_13`) a role loads before its `setmaxnreg`. -/
@[expose] def RoleKind.totReg : RoleKind → Option Nat
  | .loader => some 3903 | .mma => some 3904 | .store => some 3905
  | .softmax => some 3906 | .corr => some 3907 | .idle => none

/-- A thread at the entry of role `k`, as the prologue's dispatch leaves it: at the role's
`setmaxnreg`, with the prologue's hand-off registers (`Prologue.Base`, for the thread's warp
and cluster rank) and the item count the dispatch loaded. -/
structure Entry (L : Launch) (g : Nat) (k : RoleKind) (t : TState) : Prop where
  pc : t.pc = k.entry
  sub : t.sub = 0
  acc : t.acc = []
  fault : t.fault = none
  base : Prologue.Base L g (warpOf L g) (rankOf L g) t
  tot : ∀ r, k.totReg = some r → t.regs r = some (b32 (totOf L))

end
end PTX.Kernels.FlashAttn4Fwd.Proof

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Work
open PTX PTX.Proof PTX.V5.Core

noncomputable section

/-- `seqlen_k` (`%r330`). -/
abbrev sk (L : Launch) : Nat := skOf L
/-- The query-block divisor `nb`, its multiplier and shifts (`%r331`, `%r332`, `%rs2`, `%rs3`). -/
abbrev nb (L : Launch) : Nat := divWord L "11" 0
abbrev nbMul (L : Launch) : Nat := divWord L "11" 1
abbrev nbS1 (L : Launch) : Nat := divShift L "11" 0
abbrev nbS2 (L : Launch) : Nat := divShift L "11" 1
/-- The head divisor `H`, its multiplier and shifts (`%r333`, `%r334`, `%rs4`, `%rs5`). -/
abbrev heads (L : Launch) : Nat := divWord L "12" 0
abbrev hMul (L : Launch) : Nat := divWord L "12" 1
abbrev hS1 (L : Launch) : Nat := divShift L "12" 0
abbrev hS2 (L : Launch) : Nat := divShift L "12" 1

/-- The thread's parity in its CTA pair (`%ctaid.x & 1`) and its cluster. -/
abbrev rank (L : Launch) (g : Nat) : Nat := ctaOf L g % 2
abbrev cid (L : Launch) (g : Nat) : Nat := clusterOf L g

/-- The number of clusters (`%nclusterid.x`). -/
@[expose] def G (L : Launch) : Nat := L.grid / L.clusterSize.val

/-- Item `i` of the thread's cluster. -/
@[expose] def work (L : Launch) (g i : Nat) : Nat := cid L g + i * G L

/-- The number of items of the thread's cluster. -/
@[expose] def T (L : Launch) (g : Nat) : Nat := StaticSchedule.count (G L) (totOf L) (cid L g)

/-- The KV tiles of an item, `ceil(sk / 128)`. -/
@[expose] def n (L : Launch) : Nat := (sk L + 127) / 128

/-! ## The code's integer operations

The value tables state the registers the schedule computes as these terms: each mirrors the
evaluator's rule for one 32-bit instruction on the registers' stored bits (`rd` is the read of
a register: its low 32 bits), so a segment's computed value and the table's agree by
unfolding. What the terms mean under `Pre` is proved separately (below). -/

/-- The 32-bit read of a register's stored bits. -/
abbrev rd (x : BitVec 64) : BitVec 64 := truncBits 32 x
/-- `add.s32`, `sub.s32`, `mul.lo.s32`. -/
@[expose] def addW (a b : BitVec 64) : BitVec 64 := truncBits 32 (rd a + rd b)
@[expose] def subW (a b : BitVec 64) : BitVec 64 := truncBits 32 (rd a - rd b)
@[expose] def mulLoW (a b : BitVec 64) : BitVec 64 := truncBits 32 (rd a * rd b)
/-- `2 ^ 32` as an `Int` with the core's power instance, the one the evaluator's terms carry
(Mathlib's `Monoid` power is a different, only propositionally equal, term). -/
abbrev pow32 : Int :=
  @HPow.hPow Int Nat Int (@instHPow Int Nat (@instPowNat Int Int.instNatPow)) 2 32
/-- `mul.hi.u32`. -/
@[expose] def mulHiW (a b : BitVec 64) : BitVec 64 :=
  truncBits 32 (BitVec.ofInt 64 ((if false = true then toSigned 32 (rd a) * toSigned 32 (rd b)
    else ((rd a).toNat : Int) * ((rd b).toNat : Int)) / pow32))
/-- `shr.u32` by a register. -/
@[expose]
def shrW (a s : BitVec 64) : BitVec 64 := if (rd s).toNat ≥ 32 then 0 else rd a >>> (rd s).toNat
/-- `shl.b32`, `or.b32`, `xor.b32`. An immediate operand `v` is passed as `BitVec.ofInt 64 v`,
whose read is the evaluator's read of the literal. -/
@[expose] def shlW (a s : BitVec 64) : BitVec 64 :=
  if (rd s).toNat ≥ 32 then 0 else truncBits 32 (rd a <<< (rd s).toNat)
@[expose] def orW (a b : BitVec 64) : BitVec 64 := rd a ||| rd b
@[expose] def xorW (a b : BitVec 64) : BitVec 64 := rd a ^^^ rd b
/-- `mov.b32` of a literal. -/
@[expose] def immW (v : Int) : BitVec 64 := rd (BitVec.ofInt 64 v)
/-- `cvt.u32.u16` of a 16-bit register. -/
@[expose] def cvtW (a : BitVec 64) : BitVec 64 := truncBits 32 (truncBits 16 a)

/-- The code's `FastDivmod` quotient of the word `x` (multiplier word `m`, shift registers
`s1`, `s2`), with the `mul.hi` operands in the order `x, m`. -/
@[expose] def quotW (x m s1 s2 : BitVec 64) : BitVec 64 :=
  shrW (addW (shrW (subW x (mulHiW x m)) s1) (mulHiW x m)) s2

/-- The remainder `x - q * d` of the code (`mul.lo.s32`, `sub.s32`). -/
@[expose] def remW (x q d : BitVec 64) : BitVec 64 := subW x (mulLoW q d)

/-- The stored bits of the parameter registers. -/
@[expose] def nbS1W (L : Launch) : BitVec 64 := cvtW (BitVec.ofNat 64 (nbS1 L))
@[expose] def nbS2W (L : Launch) : BitVec 64 := cvtW (BitVec.ofNat 64 (nbS2 L))
@[expose] def hS1W (L : Launch) : BitVec 64 := cvtW (BitVec.ofNat 64 (hS1 L))
@[expose] def hS2W (L : Launch) : BitVec 64 := cvtW (BitVec.ofNat 64 (hS2 L))
/-- `%nclusterid.x` as `mov.u32` stores it. -/
@[expose] def GW (L : Launch) : BitVec 64 := truncBits 32 (BitVec.ofNat 64 (G L))

/-- The item index register at item `i`: the cluster index, then `add.s32` of `G` per item. -/
@[expose] def workW (L : Launch) (g : Nat) : Nat → BitVec 64
  | 0 => BitVec.ofNat 64 (cid L g)
  | i + 1 => addW (workW L g i) (GW L)

/-- The quotient by `nb` of the item register, and the item's coordinates as the code
computes them. -/
@[expose] def qbW (L : Launch) (g i : Nat) : BitVec 64 :=
  quotW (workW L g i) (BitVec.ofNat 64 (nbMul L)) (nbS1W L) (nbS2W L)
@[expose] def batchW (L : Launch) (g i : Nat) : BitVec 64 :=
  quotW (qbW L g i) (BitVec.ofNat 64 (hMul L)) (hS1W L) (hS2W L)
@[expose] def headW (L : Launch) (g i : Nat) : BitVec 64 :=
  remW (qbW L g i) (batchW L g i) (BitVec.ofNat 64 (heads L))
@[expose] def mblkW (L : Launch) (g i : Nat) : BitVec 64 :=
  remW (workW L g i) (qbW L g i) (BitVec.ofNat 64 (nb L))

/-- The stage parity register at item `i`: `0`, then `xor.b32 1` per item. -/
@[expose] def phaseW : Nat → BitVec 64
  | 0 => immW 0
  | i + 1 => xorW (phaseW i) (BitVec.ofInt 64 1)

/-- The item count register (as the prologue's table states it). -/
@[expose] def totW (L : Launch) : BitVec 64 := BitVec.ofNat 64 (totOf L)

/-- Unfold the code's operations (and the given definitions) to the evaluator's terms, keeping
the launch constants (`nbS1W`, `GW`, …) folded: they stand in the conditions of the shifts,
where `dsimp` does not rewrite. The two sides of a table equation then agree syntactically,
and `w_rfl` closes it; an equation of a constant's first computation unfolds the constant. -/
syntax "unfold_w" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| unfold_w $[[$extra,*]]?) => do
    let extra := (extra.map (·.getElems)).getD #[]
    `(tactic| dsimp only [quotW, remW, addW, subW, mulLoW, mulHiW, shrW, orW, shlW, xorW,
      immW, qbW, batchW, headW, mblkW, workW, phaseW, totW, b32, DType.width, DType.kind?,
      $extra,*])

syntax "w_rfl" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| w_rfl $[[$extra,*]]?) => do
    let extra := (extra.map (·.getElems)).getD #[]
    `(tactic| first
      | with_reducible rfl
      | (unfold_w [$extra,*] <;> with_reducible rfl)
      | (dsimp only [GW, G, sregValue, totW, nbS1W, nbS2W, hS1W, hS2W, cvtW, b32, DType.width] <;>
          with_reducible rfl))

/-- `w_rfl`, then the unfolded equation by `rfl` at the default transparency. The reducible check
does not identify the evaluator's instances in the shifts with the table's. It is a separate
tactic because on a goal that needs arithmetic the default check recurses until the depth
limit. -/
syntax "w_rfl_deep" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| w_rfl_deep $[[$extra,*]]?) => do
    let extra := (extra.map (·.getElems)).getD #[]
    `(tactic| first
      | w_rfl [$extra,*]
      | (unfold_w [$extra,*] <;> rfl))

theorem mulHiW_comm (a b : BitVec 64) : mulHiW a b = mulHiW b a := by
  unfold mulHiW
  simp only [Bool.false_eq_true, ↓reduceIte, mul_comm]

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Work
