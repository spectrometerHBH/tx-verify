-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Assumptions
public import Kernels.TmlFa4Fwd.Proof.Contracts
public import Kernels.TmlFa4Fwd.Proof.Lib.Arith32
public import Lemmas.V5.Core.Values
public import Lemmas.V5.Machine

public section

/-! # Pure-PCC v5.3 startup site machine (`Ref/Startup.lean`)

Every thread runs the same code from pc 0 through the ABI prefix (pcs 0..24), three full-warp
shuffles (`sh 0..2`), warp 0's 16 elections and 34 mbarrier initializations (`elect 0..15`,
`init 0..33`), the initialization fence (`fence`), CTA barrier 0 (`bar`), and the role dispatch
(`enter r`). Uses `PTX.V5.SiteMachine .deferred` with semantic register anchors extracted from
`Decoded.kernel` (zero `Ref.Live`, zero `factsFrom`, zero raw numeric register tuples, zero
`Lemmas.Flow` imports). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Startup
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.Arith32

noncomputable section

/-! ### Semantic register anchors extracted from `Decoded.kernel` -/

/-- First destination register of the instruction at `pc`. -/
@[expose] def dstRegAt (pc : Nat) : Nat :=
  match Decoded.kernel.code[pc]? with
  | some ins =>
    match ins.op with
    | .move m => match m.dsts with | some r :: _ => r | _ => 0
    | .int i => match i.dsts with | some r :: _ => r | _ => 0
    | .warp w => match w.dsts with | some r :: _ => r | _ => 0
    | .mem m => match m.dsts with | some r :: _ => r | _ => 0
    | _ => 0
  | none => 0

/-- Second destination register of a move/mem/warp instruction at `pc`. -/
@[expose] def dst1RegAt (pc : Nat) : Nat :=
  match Decoded.kernel.code[pc]? with
  | some ins =>
    match ins.op with
    | .mem m => (m.dsts[1]?).join.getD 0
    | .warp w => (w.dsts[1]?).join.getD 0
    | _ => 0
  | none => 0

/-- First source register of a warp instruction at `pc`. -/
@[expose] def warpSrc0At (pc : Nat) : Nat :=
  match Decoded.kernel.code[pc]? with
  | some ins =>
    match ins.op with
    | .warp w => match w.srcs with | .reg r :: _ => r | _ => 0
    | _ => 0
  | none => 0

/-- Address base register of an `mbarrier.init` instruction at `pc`. -/
@[expose] def mbarInitAddrAt (pc : Nat) : Nat :=
  match Decoded.kernel.code[pc]? with
  | some ins => match ins.op with | .mbarInit r _ _ => r | _ => 0
  | none => 0

/-- Arrival-count register of an `mbarrier.init` instruction at `pc`. -/
@[expose] def mbarInitCntAt (pc : Nat) : Nat :=
  match Decoded.kernel.code[pc]? with
  | some ins => match ins.op with | .mbarInit _ _ (.reg r) => r | _ => 0
  | none => 0

/-! ### Site PCs -/

/-- The first instruction of each role. -/
@[expose] def Entry.pc : Entry → Nat
  | .loader => 179 | .mma => 1907 | .epilogue => 2769 | .softmax => 3102
  | .correction => 7746 | .none => 9205

/-- The 16 elections of warp 0. -/
@[expose] def electPc (j : Fin 16) : Nat :=
  match j.val with
  | 0 => 46 | 1 => 56 | 2 => 62 | 3 => 73 | 4 => 80 | 5 => 90 | 6 => 96 | 7 => 105
  | 8 => 111 | 9 => 119 | 10 => 125 | 11 => 135 | 12 => 141 | 13 => 151 | 14 => 157 | 15 => 166
  | _ => 0

/-- The 34 mbarrier initializations of warp 0. -/
@[expose] def initPc (n : Fin 34) : Nat :=
  match n.val with
  | 0 => 50 | 1 => 51 | 2 => 60 | 3 => 61 | 4 => 66 | 5 => 67 | 6 => 68 | 7 => 77
  | 8 => 78 | 9 => 79 | 10 => 84 | 11 => 85 | 12 => 94 | 13 => 95 | 14 => 100 | 15 => 101
  | 16 => 109 | 17 => 110 | 18 => 115 | 19 => 116 | 20 => 123 | 21 => 124 | 22 => 129 | 23 => 130
  | 24 => 139 | 25 => 140 | 26 => 145 | 27 => 146 | 28 => 155 | 29 => 156 | 30 => 161 | 31 => 162
  | 32 => 170 | 33 => 171
  | _ => 0

@[expose] def Site.pc : Site → Nat
  | .sh j => match j.val with | 0 => 25 | 1 => 34 | _ => 35
  | .elect j => electPc j
  | .init n => initPc n
  | .fence => 172
  | .bar => 173
  | .enter r => r.pc

/-! ### Abstract state & transitions -/

/-- A state: the site and the three words the shuffles returned. -/
structure D where
  site : Site
  x1 : BitVec 64 := 0
  x2 : BitVec 64 := 0
  x3 : BitVec 64 := 0

/-- Follow a 32-bit word. -/
@[expose] def word32 (v : Value) (f : BitVec 64 → D) : Option (Option D) :=
  match v with
  | .bits 32 x => some (some (f x))
  | _ => some none

@[expose] def afterSite (j : Fin 16) : Site :=
  match j.val with
  | 0 => .elect 1 | 1 => .elect 2 | 2 => .elect 3 | 3 => .elect 4 | 4 => .elect 5
  | 5 => .elect 6 | 6 => .elect 7 | 7 => .elect 8 | 8 => .elect 9 | 9 => .elect 10
  | 10 => .elect 11 | 11 => .elect 12 | 12 => .elect 13 | 13 => .elect 14 | 14 => .elect 15
  | _ => .fence

@[expose] def nonzeroSite (j : Fin 16) : Site :=
  match j.val with
  | 0 => .fence | 1 => .elect 2 | 2 => .fence | 3 => .elect 4 | 4 => .fence
  | 5 => .elect 6 | 6 => .fence | 7 => .elect 8 | 8 => .fence | 9 => .elect 10
  | 10 => .fence | 11 => .elect 12 | 12 => .fence | 13 => .elect 14
  | _ => .fence

@[expose] def afterBlock (d : D) (j : Fin 16) : D :=
  if scmpi .ne .b d.x3 0 then { d with site := nonzeroSite j } else { d with site := afterSite j }

@[expose] def firstInit (j : Fin 16) : Site :=
  match j.val with
  | 0 => .init 0 | 1 => .init 2 | 2 => .init 4 | 3 => .init 7 | 4 => .init 10
  | 5 => .init 12 | 6 => .init 14 | 7 => .init 16 | 8 => .init 18 | 9 => .init 20
  | 10 => .init 22 | 11 => .init 24 | 12 => .init 26 | 13 => .init 28 | 14 => .init 30
  | _ => .init 32

@[expose] def initSucc (n : Fin 34) : Site :=
  match n.val with
  | 0 => .init 1 | 1 => .elect 0 | 2 => .init 3 | 3 => .elect 1 | 4 => .init 5
  | 5 => .init 6 | 6 => .elect 2 | 7 => .init 8 | 8 => .init 9 | 9 => .elect 3
  | 10 => .init 11 | 11 => .elect 4 | 12 => .init 13 | 13 => .elect 5 | 14 => .init 15
  | 15 => .elect 6 | 16 => .init 17 | 17 => .elect 7 | 18 => .init 19 | 19 => .elect 8
  | 20 => .init 21 | 21 => .elect 9 | 22 => .init 23 | 23 => .elect 10 | 24 => .init 25
  | 25 => .elect 11 | 26 => .init 27 | 27 => .elect 12 | 28 => .init 29 | 29 => .elect 13
  | 30 => .init 31 | 31 => .elect 14 | 32 => .init 33 | _ => .elect 15

@[expose] def enterOf (d : D) : D :=
  if scmpi .ne .b (andi d.x3 (-2)) 14 then
    if scmpi .eq .b d.x3 13 then { d with site := .enter .epilogue }
    else if scmpi .ne .b d.x3 12 then
      if scmpi .gt .s d.x3 7 then
        if scmpi .ne .b (andi d.x3 (-4)) 8 then { d with site := .enter .none }
        else { d with site := .enter .correction }
      else { d with site := .enter .softmax }
    else { d with site := .enter .mma }
  else { d with site := .enter .loader }

@[expose] def succ (L : Launch) (g : Nat) (d : D) (e : Event) : Option (Option D) :=
  match d.site with
  | .sh j =>
    match e.kind with
    | .shfl _ _ _ _ v _ => word32 v fun x =>
      match j with
      | 0 => { d with site := .sh 1, x1 := x }
      | 1 => { d with site := .sh 2, x2 := x }
      | 2 => if scmpi .ne .b x 0 then { d with site := .fence, x3 := x }
        else { d with site := .elect 0, x3 := x }
    | _ => none
  | .elect j =>
    match e.kind with
    | .elect _ _ ld =>
      some (some (if laneOf L g = ld then { d with site := firstInit j }
        else afterBlock d j))
    | _ => none
  | .init n =>
    match initSucc n with
    | .elect j => some (some (afterBlock d j))
    | s => some (some { d with site := s })
  | .fence => some (some { d with site := .bar })
  | .bar => some (some (enterOf d))
  | .enter _ => none

/-! ### Value abbreviations -/

abbrev w32 (x : BitVec 64) : Value := .bits 32 x
abbrev sreg (n : Nat) : BitVec 64 := truncBits 32 (BitVec.ofNat 64 n)

abbrev warpW (L : Launch) (g : Nat) : BitVec 64 :=
  shru (mad32 (mad32 (sreg (L.ntid.get .y)) (sreg ((L.tidOf g).get .z)) (sreg ((L.tidOf g).get .y)))
    (sreg (L.ntid.get .x)) (sreg ((L.tidOf g).get .x))) 5

abbrev ctaX (L : Launch) (g : Nat) : Nat := (L.ctaidOf (g / L.block)).get .x

/-! ### Semantic register predicates (`AtD`) -/

/-- The 26 ABI registers loaded by pcs 0..24, preserved throughout startup and handed to roles. -/
@[expose] def AbiRegs (p : Params) (L : Launch) (t : TState) : Prop :=
  t.regs (dstRegAt 0) = some (b64 L.localBase) ∧
  t.regs (dstRegAt 1) = some (b64 p.kLayout.pageStride) ∧
  t.regs (dstRegAt 2) = some (b64 p.kLayout.headStride) ∧
  t.regs (dstRegAt 3) = some (b64 p.kLayout.rowStride) ∧
  t.regs (dstRegAt 4) = some (b32 16) ∧
  t.regs (dst1RegAt 4) = some (b32 p.kvHeads) ∧
  t.regs (dstRegAt 5) = some (b64 p.kLayout.base) ∧
  t.regs (dstRegAt 6) = some (b64 p.vLayout.pageStride) ∧
  t.regs (dstRegAt 7) = some (b64 p.vLayout.headStride) ∧
  t.regs (dstRegAt 8) = some (b64 p.vLayout.rowStride) ∧
  t.regs (dstRegAt 9) = some (b64 p.vLayout.base) ∧
  t.regs (dstRegAt 10) = some (b64 p.lseStride) ∧
  t.regs (dstRegAt 11) = some (b64 p.lseBase) ∧
  t.regs (dstRegAt 12) = some (b64 p.cuQBase) ∧
  t.regs (dstRegAt 13) = some (b64 p.usedKBase) ∧
  t.regs (dstRegAt 14) = some (b64 p.pageTableStride) ∧
  t.regs (dstRegAt 15) = some (b64 p.pageTableBase) ∧
  t.regs (dstRegAt 16) = some (.ptr 64 false (.param (param 9)) 0) ∧
  t.regs (dstRegAt 17) = some (.ptr 64 false (.param (param 10)) 0) ∧
  t.regs (dstRegAt 18) = some (.ptr 64 false (.param (param 11)) 0) ∧
  t.regs (dstRegAt 19) = some (b64 p.cuQBase) ∧
  t.regs (dstRegAt 20) = some (b64 (L.localBase + 0)) ∧
  t.regs (dstRegAt 21) = some (b64 (L.localBase + 32)) ∧
  t.regs (dstRegAt 22) = some (b64 (L.localBase + 64)) ∧
  t.regs (dstRegAt 23) = some (b64 (L.localBase + 96)) ∧
  t.regs (dstRegAt 24) = some (b32 L.sharedBase)

/-- Shared-memory offset registers computed along all paths before `fence`. -/
@[expose] def SharedOffs (x1 : BitVec 64) (t : TState) : Prop :=
  t.regs (dstRegAt 52) = some (w32 (addi x1 32)) ∧
  t.regs (dstRegAt 54) = some (w32 (addi x1 16)) ∧
  t.regs (dstRegAt 69) = some (w32 (addi x1 80)) ∧
  t.regs (dstRegAt 71) = some (w32 (addi x1 56)) ∧
  t.regs (dstRegAt 86) = some (w32 (addi x1 112)) ∧
  t.regs (dstRegAt 88) = some (w32 (addi x1 96)) ∧
  t.regs (dstRegAt 102) = some (w32 (addi x1 144)) ∧
  t.regs (dstRegAt 131) = some (w32 (addi x1 208)) ∧
  t.regs (dstRegAt 133) = some (w32 (addi x1 192)) ∧
  t.regs (dstRegAt 147) = some (w32 (addi x1 320)) ∧
  t.regs (dstRegAt 149) = some (w32 (addi x1 224)) ∧
  t.regs (dstRegAt 164) = some (w32 (addi x1 336))

/-- The arrival count loaded before mbarrier init `n`. -/
@[expose] def initCount (n : Fin 34) : Int :=
  match n.val with
  | 0 | 1 | 2 | 3 | 7 | 8 | 9 | 10 | 11 | 16 | 17 | 18 | 19 | 30 | 31 => 1
  | 4 | 5 | 6 => 64
  | 12 | 13 => 256
  | 14 | 15 | 32 | 33 => 4
  | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 => 128
  | 28 | 29 => 32
  | _ => 1

/-- The offset added to `x1` for the base address register of mbarrier init `n`
(`none` when base is `x1`). -/
@[expose] def initBaseOff (n : Fin 34) : Option Int :=
  match n.val with
  | 2 => some 16 | 4 => some 32 | 7 => some 56 | 10 => some 80
  | 12 => some 96 | 14 => some 112 | 18 => some 144 | 24 => some 192
  | 26 => some 208 | 28 => some 224 | 30 => some 320 | 32 => some 336
  | _ => none

/-- Registers live at each startup site (semantic anchors only, zero raw register tuples). -/
@[expose] def SiteRegs (p : Params) (L : Launch) (g : Nat) (d : D) (t : TState) : Prop :=
  match d.site with
  | .sh 0 => True
  | .sh 1 =>
    t.regs (dstRegAt 25) = some (w32 d.x1) ∧
    t.regs (dstRegAt 26) = some (w32 (sreg ((L.tidOf g).get .x))) ∧
    t.regs (dstRegAt 33) = some (w32 (warpW L g))
  | .sh 2 =>
    t.regs (dstRegAt 25) = some (w32 d.x1) ∧
    t.regs (dstRegAt 26) = some (w32 (sreg ((L.tidOf g).get .x))) ∧
    t.regs (dstRegAt 34) = some (w32 d.x2)
  | .elect j =>
    t.regs (dstRegAt 25) = some (w32 d.x1) ∧
    t.regs (dstRegAt 26) = some (w32 (sreg ((L.tidOf g).get .x))) ∧
    t.regs (dstRegAt 35) = some (w32 d.x3) ∧
    (j.val ≥ 1 → t.regs (dstRegAt 52) = some (w32 (addi d.x1 32)) ∧
                 t.regs (dstRegAt 54) = some (w32 (addi d.x1 16))) ∧
    (j.val ≥ 3 → t.regs (dstRegAt 69) = some (w32 (addi d.x1 80)) ∧
                 t.regs (dstRegAt 71) = some (w32 (addi d.x1 56))) ∧
    (j.val ≥ 5 → t.regs (dstRegAt 86) = some (w32 (addi d.x1 112)) ∧
                 t.regs (dstRegAt 88) = some (w32 (addi d.x1 96))) ∧
    (j.val ≥ 7 → t.regs (dstRegAt 102) = some (w32 (addi d.x1 144))) ∧
    (j.val ≥ 11 → t.regs (dstRegAt 131) = some (w32 (addi d.x1 208)) ∧
                  t.regs (dstRegAt 133) = some (w32 (addi d.x1 192))) ∧
    (j.val ≥ 13 → t.regs (dstRegAt 147) = some (w32 (addi d.x1 320)) ∧
                  t.regs (dstRegAt 149) = some (w32 (addi d.x1 224))) ∧
    (j.val ≥ 15 → t.regs (dstRegAt 164) = some (w32 (addi d.x1 336)))
  | .init n =>
    t.regs (dstRegAt 25) = some (w32 d.x1) ∧
    t.regs (dstRegAt 26) = some (w32 (sreg ((L.tidOf g).get .x))) ∧
    t.regs (dstRegAt 35) = some (w32 d.x3) ∧
    t.regs (mbarInitCntAt (initPc n)) = some (w32 (i32 (initCount n))) ∧
    (match initBaseOff n with
     | none => True
     | some off => t.regs (mbarInitAddrAt (initPc n)) = some (w32 (addi d.x1 off))) ∧
    (n.val ≥ 2 → t.regs (dstRegAt 52) = some (w32 (addi d.x1 32)) ∧
                 t.regs (dstRegAt 54) = some (w32 (addi d.x1 16))) ∧
    (n.val ≥ 7 → t.regs (dstRegAt 69) = some (w32 (addi d.x1 80)) ∧
                 t.regs (dstRegAt 71) = some (w32 (addi d.x1 56))) ∧
    (n.val ≥ 12 → t.regs (dstRegAt 86) = some (w32 (addi d.x1 112)) ∧
                  t.regs (dstRegAt 88) = some (w32 (addi d.x1 96))) ∧
    (n.val ≥ 16 → t.regs (dstRegAt 102) = some (w32 (addi d.x1 144))) ∧
    (n.val ≥ 24 → t.regs (dstRegAt 131) = some (w32 (addi d.x1 208)) ∧
                  t.regs (dstRegAt 133) = some (w32 (addi d.x1 192))) ∧
    (n.val ≥ 28 → t.regs (dstRegAt 147) = some (w32 (addi d.x1 320)) ∧
                  t.regs (dstRegAt 149) = some (w32 (addi d.x1 224))) ∧
    (n.val ≥ 32 → t.regs (dstRegAt 164) = some (w32 (addi d.x1 336)))
  | .fence | .bar =>
    t.regs (dstRegAt 25) = some (w32 d.x1) ∧
    t.regs (dstRegAt 26) = some (w32 (sreg ((L.tidOf g).get .x))) ∧
    t.regs (dstRegAt 35) = some (w32 d.x3) ∧
    SharedOffs d.x1 t
  | .enter r =>
    t.regs (dstRegAt 25) = some (w32 d.x1) ∧
    t.regs (dstRegAt 26) = some (w32 (sreg ((L.tidOf g).get .x))) ∧
    t.regs (dstRegAt 35) = some (w32 d.x3) ∧
    t.regs (dstRegAt 174) = some (w32 (sreg (ctaX L g))) ∧
    SharedOffs d.x1 t ∧
    match r with
    | .loader => t.regs (dstRegAt 178) = some (w32 (sreg p.batch))
    | .mma =>
      t.regs (dstRegAt 1901) = some (w32 (addi d.x1 68608)) ∧
      t.regs (dstRegAt 1906) = some (w32 (sreg p.batch))
    | .epilogue =>
      t.regs (dstRegAt 1901) = some (w32 (addi d.x1 68608)) ∧
      t.regs (dstRegAt 2768) = some (w32 (sreg p.batch))
    | .softmax =>
      t.regs (dstRegAt 1901) = some (w32 (addi d.x1 68608)) ∧
      t.regs (dstRegAt 3101) = some (w32 (sreg p.batch))
    | .correction =>
      t.regs (dstRegAt 1901) = some (w32 (addi d.x1 68608)) ∧
      t.regs (dstRegAt 7745) = some (w32 (sreg p.batch))
    | .none =>
      t.regs (dstRegAt 1901) = some (w32 (addi d.x1 68608))

/-- Concrete state predicate of the startup site machine. -/
@[expose] def AtD (p : Params) (L : Launch) (g : Nat) (d : D) (t : TState) : Prop :=
  t.pc = d.site.pc ∧ t.fault = none ∧ t.sub = 0 ∧ t.acc = [] ∧
  AbiRegs p L t ∧ SiteRegs p L g d t

/-- The startup as a Pure-PCC v5.3 `SiteMachine .deferred`. -/
@[expose, reducible]
def code (p : Params) (L : Launch) (g : Nat) : SiteMachine .deferred kernel Assumptions.all L g
    where
  D := D
  init := ⟨.sh 0, 0, 0, 0⟩
  pc := (·.site.pc)
  AtD := AtD p L g
  atD_pc h := h.1
  atD_fault h := h.2.1
  guardOk _ g := g = none
  guardOk_sound _ h := by subst h; rfl
  inv _ := True
  next := succ L g

/-- The event-shape table of the startup. -/
@[expose] def Ev (L : Launch) (g : Nat) (d : D) (e : Event) : Prop :=
  match d.site with
  | .sh 0 => ∃ r ok, e.kind = .shfl .idx (b32 L.sharedBase) 0 31 r ok
  | .sh 1 => ∃ r ok, e.kind = .shfl .idx (w32 (warpW L g)) 0 31 r ok
  | .sh 2 => ∃ r ok, e.kind = .shfl .idx (w32 d.x2) 0 31 r ok
  | .fence => e.kind = .fenceMbarInit
  | .bar => e.kind = .bar 0 none .sync
  | .elect _ =>
    (∃ inst ld, e.pc = d.site.pc ∧ e.kind = .elect (2 ^ 32 - 1) inst ld) ∨
      ∃ f, e.kind = .ub f
  | .init _ => (∃ l c, e.kind = .mbInit l c) ∨ ∃ f, e.kind = .ub f
  | .enter _ => True

/-- The warp index as the code computes it is the thread's warp in its CTA (`g % block / 32`). -/
theorem warpW_eq {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) :
    warpW L g = BitVec.ofNat 64 (g % L.block / 32) := by
  obtain ⟨hn, -⟩ := hp.cluster.2.2
  unfold warpW
  rw [Launch.oneDim_tidOf hp.cluster.2.2, hn]
  have hb := hp.block
  have ht : g % L.block < 512 := hb ▸ Nat.mod_lt g (by rw [hb]; decide)
  simp only [sreg, Dim3.get, mad32, shru, r32, i32, hb]
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_mul,
    BitVec.toNat_ofInt]
  norm_num
  omega

end
end PTX.Kernels.TmlFa4Fwd.Proof.Startup
