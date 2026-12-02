-- SPDX-License-Identifier: Apache-2.0
module

import Kernels.FlashKdaFwd.Proof.Ref.TensorParamNames
public import Kernels.FlashKdaFwd.Proof.Ref.Startup_Inv
public import Kernels.FlashKdaFwd.Proof.Ref.TensorLoad
import Kernels.FlashKdaFwd.Proof.Ref.ParamBridge
import Kernels.FlashKdaFwd.Proof.Ref.InstructionLookup
import Kernels.FlashKdaFwd.Proof.Cert.Shard0
import Kernels.FlashKdaFwd.Proof.Cert.Shard1
import Kernels.FlashKdaFwd.Proof.Cert.Shard2
import Kernels.FlashKdaFwd.Proof.Cert.Shard3
import Kernels.FlashKdaFwd.Proof.Cert.Shard4
import Kernels.FlashKdaFwd.Proof.Cert.Shard5
import Kernels.FlashKdaFwd.Proof.Cert.Shard6
import Kernels.FlashKdaFwd.Proof.Cert.Shard7
import Lemmas.V5.Core.Values
public import Lemmas.V5.Progress.Warp
public import Kernels.FlashKdaFwd.Proof.Ref.StartupTransitions
public import Kernels.FlashKdaFwd.Proof.Ref.Thread_Never
import Kernels.FlashKdaFwd.Proof.Ref.Kinds_Fires
import Lemmas.V5.Core.Exec
public import Kernels.FlashKdaFwd.Proof.Protocol.UnionClass
public import Kernels.FlashKdaFwd.Proof.Contracts
public import Kernels.FlashKdaFwd.Proof.Protocol.Layout
public import Lemmas.V5.Domain.Trace

open PTX.Kernels.FlashKdaFwd.Protocol (MbarOf AccessOf AsyncOf)
open PTX.V5 (okPoll arrivesOn arrivals okPoll_wait arrivesOn_arrive)
open PTX.V5.Core (exists_nth eq_of_count_eq b32 readBits_b32 mbarLoc_b32 mbarClusterLoc_b32)

/-! # Startup event shapes and execution facts -/

section

public section

/-! # The events of the startup phase, in closed form

`Ev P L g pos e` says which event a thread fires at a position of the startup phase: its kind
and its object, address, size and count as closed forms of the launch and the thread index. No
alternative of `Ev` is an undefined-behaviour event. `ev_at` proves it for every position but
the 21 loads of the offsets array (`Pos.soft`; their address is placed by the scan's invariant,
so `Trace.lean: ev_load` proves them and `ev_full` is the statement for all positions), from the
reference invariant at the position (`RefAt`), the concrete state (`Code.AtD`: the registers
hold the values of the file) and the firing fact of the site's instruction.

How each class is obtained (one library inversion lemma per class of instruction, with the
operand registers read from the state's facts by `reg_w` and rewritten with the invariant's
closed forms):

| position | instruction | lemma | what the invariant gives |
|---|---|---|---|
| `elect j` | `elect.sync` | `electTmpl` with a full member mask | the mask register holds `-1` |
| `shfl j` | `shfl.sync.idx` | `ev_shfl` | the operand register holds the warp index |
| `init j` | `mbarrier.init` | `ev_init` | address `S + off`, count |
| `fence j` | `fence.mbarrier_init` | unfolding the template | nothing |
| `bar j` | `bar.sync 0` | `Fires` | nothing |
| `load j` | `ld.global.b64` | (`Trace.lean`: `offsets_rd`) | the pointer and its range |
| `arrive` | `mbarrier.arrive.expect_tx` | `arriveEvent` | address, byte count 65536 |
| `copy j` | `cp.async.bulk.tensor` | `Ref/TensorLoad.lean: tensorLoad_event` | all operands |
| `wait` | `mbarrier.try_wait.parity` | `waitEvent` | address, parity 0 |

The 16 tensor loads of the initial state: the tensor map is register `%rd45` (2291), whose
static kind is the generic address of parameter object 8 (`RegKind.gparamPtr 8`; `Ref.reg_g`
reads it, and `Ref/TensorParamNames.lean: paramName_8` says that this object is the specification's
`param "8"`); the coordinate and destination registers are in the invariant (`AtPos` at `copy j`:
`8 j`, `0`, `H * seq + head`, `shared_mem + 32768 + 4096 j`). The event is exactly the issue of
`stateSpec P L g j`: a load through the map of the initial state (`Pre.map8`) of 8 columns of
the 128 rows of plane `H * seq + head`, 4096 bytes, to the `j`-th 4096-byte block of the state
buffer, completing on the state barrier. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Startup
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence

noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- The offset in the block's shared memory of the mbarrier initialized at `init j`: the load
pipeline's full and empty barriers of the stages 0, 1, 2 (`98304 + 8 s`, `98328 + 8 s`), the
store pipeline's full barriers (`98352`, `98360`) and empty barriers (`98368`, `98376`), the
state barrier (`98384`). -/
@[expose]
def initOff (j : Nat) : Nat :=
  [98304, 98328, 98312, 98336, 98320, 98344, 98352, 98368, 98360, 98376, 98384].getD j 0

/-- The arrival count of the mbarrier initialized at `init j`. -/
@[expose]
def initCnt (j : Nat) : Nat := [1, 128, 1, 128, 1, 128, 128, 1, 128, 1, 1].getD j 0

/-- **The copy of the `j`-th load of the initial state** by a thread `g`: through the map of
parameter object 8 at the coordinates `(8 j, 0, H * seq + head)` (column, row, plane), to byte
`32768 + 4096 j` of the shared window of the thread's block, completing on the state barrier
(byte 98384 of the window). -/
@[expose]
def stateSpec (P : Params) (L : Launch) (g j : Nat) : TensorCopy.Spec :=
  loadSpec P (g / L.block) 8 [8 * j, 0, P.heads * seqOf P g + headOf P g]
    (P.sharedBase + (32768 + 4096 * j)) (P.sharedBase + 98384)

/-- **The event of a position**, in closed form. -/
@[expose]
def Ev (P : Params) (L : Launch) (g : Nat) : Pos → Event → Prop
  | .elect j, e => ∃ inst ld, e = ⟨(Site.elect j).pc, .elect 4294967295 inst ld⟩
  | .shfl j, e => ∃ v ok, e = ⟨(Site.shfl j).pc, .shfl .idx (.bits 32 (W (warp g))) 0 31 v ok⟩
  | .init j, e => e = ⟨(Site.mbarInit j).pc,
      .mbInit ⟨.shared, g / L.block, P.sharedBase + initOff j.val⟩ (initCnt j.val)⟩
  | .fence j, e => e = ⟨(Site.fenceMbarInit j).pc, .fenceMbarInit⟩
  | .bar j, e => e = ⟨(Pos.bar j).site.pc, .bar 0 none .sync⟩
  | .load j, e => ∃ i ≤ P.sequences, ∃ bs, bs.length = 8 ∧
      e = ⟨(Pos.load j).site.pc, .rd { loc := P.offsetLoc i, size := 8 } bs⟩
  | .arrive, e =>
    e = ⟨327, .arrive ⟨.shared, g / L.block, P.sharedBase + 98384⟩ 65536 1 true .cta⟩
  | .copy j, e =>
    e = ⟨(Pos.copy j).site.pc, .tensorIssue (P.objectBase 8) (stateSpec P L g j.val)⟩
  | .wait, e =>
    ∃ ok, e = ⟨384, .wait ⟨.shared, g / L.block, P.sharedBase + 98384⟩ 0 ok true .cta⟩

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {site : Site}
  {w : Nat → BitVec 64} {p : Nat → Bool} {x : Nat → Value}
  {t : TState} {ins : Instr} {e : Event} {o : Option TState}

/-- No assumption of the kernel widens the scope of an mbarrier instruction. -/
theorem noWiden (pc : Nat) : Assumptions.all.any (·.clusterScopeMbar pc) = false := rfl

theorem full_mask : i32 (-1) = W 4294967295 := by decide

/-- **Positions whose event `ev_at` does not derive**: the loads of the offsets array (their
address is placed by the invariant of the scan; `Trace.lean: ev_load`). -/
@[expose]
def Pos.soft : Pos → Prop
  | .load _ => True
  | _ => False

/-- An election whose mask register holds `-1`: the full mask has every lane as a member, so
the election is not undefined behaviour. -/
theorem ev_elect {pc r : Nat} {dst : Option Nat} {pr : Nat} {ty : Option DType}
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.warp ⟨.elect, ty, [dst, some pr], [], some (.reg r)⟩)) e o)
    (hr : t.regs r = some (.bits 32 (i32 (-1)))) :
    ∃ inst ld, e = ⟨pc, .elect 4294967295 inst ld⟩ := by
  rw [full_mask] at hr
  have hm := V5.Core.readBits_b32 (L := L) (g := g) hr (by decide)
  have hmem : electMember (BitVec.ofNat 64 4294967295).toNat (laneOf L g) :=
    V5.Progress.full_member (Nat.mod_lt _ (by decide))
  simp only [eventTmpl, warpTmpl_elect, electTmpl, hm, hmem, ↓reduceIte, Fires] at hf
  obtain ⟨inst, ld, rfl, -⟩ := hf
  exact ⟨inst, ld, rfl⟩

/-- A full-mask shuffle, from lane 0, of a 32-bit word register: never undefined behaviour in
a block of whole warps. -/
theorem ev_shfl {pc d pr ar : Nat} {y : BitVec 64} (hblk : L.block % 32 = 0)
    (hr : t.regs ar = some (.bits 32 y))
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.warp ⟨.shfl .idx, some (.int .b 32), [some d, some pr], [.reg ar, .imm 0, .imm 31],
        some (.imm (-1))⟩)) e o) :
    ∃ v ok, e = ⟨pc, .shfl .idx (.bits 32 y) 0 31 v ok⟩ := by
  change Fires _ (shflTmpl L g t .idx d (some pr) (.reg ar) (.imm 0) (.imm 31) (.imm (-1))) e o
    at hf
  have ha : readValue L g t 32 (.reg ar) = .ok (.bits 32 y) := by
    simp [readValue, readReg, hr, pure, Except.pure]
  have hm : readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 4294967295) := rfl
  have hb : readBits L g t 32 (.imm 0) = .ok (BitVec.ofNat 64 0) := rfl
  have hc : readBits L g t 32 (.imm 31) = .ok (BitVec.ofNat 64 31) := rfl
  have ht : shflTmpl L g t .idx d (some pr) (.reg ar) (.imm 0) (.imm 31) (.imm (-1)) =
      .shfl .idx (.bits 32 y) 0 31
        (fun recv ok => next (setReg (setReg t d recv) pr (.pred ok))) := by
    rw [shflTmpl, hm, ha, hb, hc]
    simp [hblk, Value.bytes]
  rw [ht] at hf
  obtain ⟨recv, ok, he, -⟩ := hf
  exact ⟨recv, ok, he⟩

/-- An `mbarrier.init` whose address register holds `S + off` and whose count register holds
`n`. -/
theorem ev_init (hpre : Pre P L mem0) {pc r c off n : Nat}
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mbarInit r 0 (.reg c))) e o)
    (hr : t.regs r = some (.bits 32 (W (P.sharedBase + off))))
    (hc : t.regs c = some (.bits 32 (W n))) (ho : off ≤ 98384) (h8 : off % 8 = 0)
    (hn : 0 < n) (hn' : n < 2 ^ 20) :
    e = ⟨pc, .mbInit ⟨.shared, g / L.block, P.sharedBase + off⟩ n⟩ := by
  have hs := shared_lt hpre
  have ha := hpre.sharedAlignment
  have hm := V5.Core.mbarLoc_b32 (L := L) (g := g) hr (by omega) (by omega)
  have hcount := V5.Core.readBits_b32 (L := L) (g := g) hc (by omega)
  have ht : eventTmpl Assumptions.all L g t (.mbarInit r 0 (.reg c)) =
      .mbInit ⟨.shared, g / L.block, P.sharedBase + off⟩ n (next t) := by
    have hn64 : n < 2 ^ 64 := by omega
    simp only [eventTmpl, tmaTmpl, V5.Core.widenMbarScope_eq_self (noWiden _), hm, hcount,
      bind, Except.bind, V5.Core.toNat_ofNat_lt hn64]
    simp [ofExec, hn, show n < 1048576 from hn', pure, Except.pure]
  rw [ht] at hf
  exact hf.1

/-- The address register of the state barrier names the barrier. -/
theorem stateLoc (hpre : Pre P L mem0) {r : Nat}
    (hr : t.regs r = some (.bits 32 (W (P.sharedBase + 98384)))) :
    mbarLoc L g t r 0 = .ok ⟨.shared, g / L.block, P.sharedBase + 98384⟩ := by
  have hs := shared_lt hpre
  have ha := hpre.sharedAlignment
  exact mbarLoc_b32 hr (by omega) (by omega)

/-- **A load of the initial state**: with the operand registers of the invariant, the event
is the issue of `stateSpec`. It is not undefined behaviour: the map is the launch's map of the
initial state, the destination is a multiple of 128, the first coordinate a multiple of 4
elements, and the copy and its mbarrier are in the issuer's own block. -/
theorem ev_copy (hpre : Pre P L mem0) (hg : g < L.threads) {pc dst rc j : Nat} (hj : j < 16)
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.cpTensor true false dst 0 (.reg 2291) [.reg rc, .reg 499, .reg 500] 496 0 none .tile
        (some (.reg 2290)))) e o)
    (hat : (code L g).AtD ⟨site, w, p, x⟩ t) (h2291 : 2291 ∈ Ref.live site.pc)
    (h2290 : 2290 ∈ Ref.live site.pc)
    (hdst : t.regs dst = some (.bits 32 (W (P.sharedBase + (32768 + 4096 * j)))))
    (hmb : t.regs 496 = some (.bits 32 (W (P.sharedBase + 98384))))
    (hc0 : t.regs rc = some (.bits 32 (W (8 * j))))
    (hc1 : t.regs 499 = some (.bits 32 (W 0)))
    (hc2 : t.regs 500 = some (.bits 32 (W (P.heads * seqOf P g + headOf P g)))) :
    e = ⟨pc, .tensorIssue (P.objectBase 8) (stateSpec P L g j)⟩ := by
  have hs := shared_lt hpre
  have ha := hpre.sharedAlignment
  have hp := plane_lt hpre hg
  have hr := hpre.planesRange
  have hrm := reg_g hat (r := 2291) h2291 (i := 8) rfl
  have hpol := reg_w hat (r := 2290) h2290 (n := 64) rfl
  exact (tensorLoad_event hpre hg (i := 8) paramName_8 (rs := [rc, 499, 500])
    (vs := [8 * j, 0, P.heads * seqOf P g + headOf P g]) hf hrm hdst (by omega) (by omega)
    hmb (by omega) (by omega) hpol
    (.cons ⟨hc0, by omega⟩ (.cons ⟨hc1, by omega⟩ (.cons ⟨hc2, by omega⟩ .nil))) rfl
    (show 8 * j * 4 % 16 = 0 by omega)).1

/-- `copy_ev dst rc`: the event of the tensor load of the current case, whose destination
register is `dst` and whose first coordinate register is `rc`. -/
syntax "copy_ev " num num : tactic
set_option hygiene false in
macro_rules
  | `(tactic| copy_ev $dst $rc) => `(tactic| (
      have r1 := reg_w hat (r := $dst) (by lit_mem) (n := 32) rfl
      have r2 := reg_w hat (r := 496) (by lit_mem) (n := 32) rfl
      have r3 := reg_w hat (r := $rc) (by lit_mem) (n := 32) rfl
      have r4 := reg_w hat (r := 499) (by lit_mem) (n := 32) rfl
      have r5 := reg_w hat (r := 500) (by lit_mem) (n := 32) rfl
      dsimp only at r1 r2 r3 r4 r5 hdst hco h496 h499 h500
      rw [hdst] at r1
      rw [h496] at r2
      rw [hco] at r3
      rw [h499] at r4
      rw [h500] at r5
      exact ev_copy hpre hg (by decide) hf hat (by lit_mem) (by lit_mem) r1 r2 r3 r4 r5))

/-- **The event at a position** other than a load of the offsets array. -/
theorem ev_at (hpre : Pre P L mem0) (hg : g < L.threads) (pos : Pos)
    (h : RefAt P g pos ⟨pos.site, w, p, x⟩)
    (hat : (code L g).AtD ⟨pos.site, w, p, x⟩ t) (hc : kernel.code[pos.site.pc]? = some ins)
    (hf : Fires pos.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hns : ¬ pos.soft) : Ev P L g pos e := by
  have hs := shared_lt hpre
  have ha := hpre.sharedAlignment
  obtain ⟨-, hbase, h⟩ := h
  cases pos with
  | elect j =>
    fin_cases j <;> simp only [AtPos, Fin.isValue] at h <;>
      obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
    · have r1 := reg_w hat (r := 331) (by lit_mem) (n := 32) rfl
      simp only [h] at r1
      exact ev_elect hf r1
    · have r1 := reg_w hat (r := 334) (by lit_mem) (n := 32) rfl
      simp only [h] at r1
      exact ev_elect hf r1
    · have r1 := reg_w hat (r := 339) (by lit_mem) (n := 32) rfl
      simp only [h] at r1
      exact ev_elect hf r1
    · have r1 := reg_w hat (r := 356) (by lit_mem) (n := 32) rfl
      simp only [h] at r1
      exact ev_elect hf r1
    · have r1 := reg_w hat (r := 487) (by lit_mem) (n := 32) rfl
      simp only [h] at r1
      exact ev_elect hf r1
  | shfl j =>
    have hw := hbase.warp
    dsimp only at hw
    have hblk : L.block % 32 = 0 := by rw [hpre.block]
    fin_cases j <;> obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup)) <;>
      (have r1 := reg_w hat (r := 308) (by lit_mem) (n := 32) rfl
       dsimp only at r1
       rw [hw] at r1
       exact ev_shfl hblk r1 hf)
  | init j =>
    fin_cases j <;> simp only [AtPos, Fin.isValue] at h <;>
      obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
    · have r1 := reg_w hat (r := 341) (by lit_mem) (n := 32) rfl
      have r2 := reg_w hat (r := 340) (by lit_mem) (n := 32) rfl
      simp only [h] at r1 r2
      exact ev_init hpre hf r1 r2 (by decide) (by decide) (by decide) (by decide)
    · have r1 := reg_w hat (r := 343) (by lit_mem) (n := 32) rfl
      have r2 := reg_w hat (r := 342) (by lit_mem) (n := 32) rfl
      simp only [h] at r1 r2
      exact ev_init hpre hf r1 r2 (by decide) (by decide) (by decide) (by decide)
    · have r1 := reg_w hat (r := 344) (by lit_mem) (n := 32) rfl
      have r2 := reg_w hat (r := 340) (by lit_mem) (n := 32) rfl
      simp only [h] at r1 r2
      exact ev_init hpre hf r1 r2 (by decide) (by decide) (by decide) (by decide)
    · have r1 := reg_w hat (r := 345) (by lit_mem) (n := 32) rfl
      have r2 := reg_w hat (r := 342) (by lit_mem) (n := 32) rfl
      simp only [h] at r1 r2
      exact ev_init hpre hf r1 r2 (by decide) (by decide) (by decide) (by decide)
    · have r1 := reg_w hat (r := 346) (by lit_mem) (n := 32) rfl
      have r2 := reg_w hat (r := 340) (by lit_mem) (n := 32) rfl
      simp only [h] at r1 r2
      exact ev_init hpre hf r1 r2 (by decide) (by decide) (by decide) (by decide)
    · have r1 := reg_w hat (r := 347) (by lit_mem) (n := 32) rfl
      have r2 := reg_w hat (r := 342) (by lit_mem) (n := 32) rfl
      simp only [h] at r1 r2
      exact ev_init hpre hf r1 r2 (by decide) (by decide) (by decide) (by decide)
    · have r1 := reg_w hat (r := 358) (by lit_mem) (n := 32) rfl
      have r2 := reg_w hat (r := 357) (by lit_mem) (n := 32) rfl
      simp only [h] at r1 r2
      exact ev_init hpre hf r1 r2 (by decide) (by decide) (by decide) (by decide)
    · have r1 := reg_w hat (r := 360) (by lit_mem) (n := 32) rfl
      have r2 := reg_w hat (r := 359) (by lit_mem) (n := 32) rfl
      simp only [h] at r1 r2
      exact ev_init hpre hf r1 r2 (by decide) (by decide) (by decide) (by decide)
    · have r1 := reg_w hat (r := 361) (by lit_mem) (n := 32) rfl
      have r2 := reg_w hat (r := 357) (by lit_mem) (n := 32) rfl
      simp only [h] at r1 r2
      exact ev_init hpre hf r1 r2 (by decide) (by decide) (by decide) (by decide)
    · have r1 := reg_w hat (r := 362) (by lit_mem) (n := 32) rfl
      have r2 := reg_w hat (r := 359) (by lit_mem) (n := 32) rfl
      simp only [h] at r1 r2
      exact ev_init hpre hf r1 r2 (by decide) (by decide) (by decide) (by decide)
    · have r1 := reg_w hat (r := 496) (by lit_mem) (n := 32) rfl
      have r2 := reg_w hat (r := 495) (by lit_mem) (n := 32) rfl
      simp only [h] at r1 r2
      exact ev_init hpre hf r1 r2 (by decide) (by decide) (by decide) (by decide)
  | fence j =>
    fin_cases j <;> obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup)) <;>
      (simp only [eventTmpl, tmaTmpl, widenMbarScope, noWiden, Bool.false_eq_true, ↓reduceIte,
         Fires] at hf
       exact hf.1)
  | bar j =>
    fin_cases j <;> obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup)) <;>
      exact hf.1
  | load j => exact (hns trivial).elim
  | arrive =>
    simp only [AtPos] at h
    obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
    have r1 := reg_w hat (r := 496) (by lit_mem) (n := 32) rfl
    have r2 := reg_w hat (r := 497) (by lit_mem) (n := 32) rfl
    simp only [h] at r1 r2
    exact arriveEvent (P := fun e => e = _) hf
      (V5.Core.readBits_b32 r2 (by decide)) rfl (stateLoc hpre r1) rfl
  | copy j =>
    simp only [AtPos] at h
    obtain ⟨-, -, -, -, -, -, h496, h499, h500, hdst, hco⟩ := h
    fin_cases j <;> obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup)) <;>
      simp only [finVal, copyDst, copyCoord, getLit] at hdst hco
    · copy_ev 498 499
    · copy_ev 501 502
    · copy_ev 503 504
    · copy_ev 505 506
    · copy_ev 507 508
    · copy_ev 509 510
    · copy_ev 511 512
    · copy_ev 513 514
    · copy_ev 515 516
    · copy_ev 517 518
    · copy_ev 519 520
    · copy_ev 521 522
    · copy_ev 523 524
    · copy_ev 525 526
    · copy_ev 527 528
    · copy_ev 529 530
  | wait =>
    simp only [AtPos] at h
    obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
    have r1 := reg_w hat (r := 532) (by lit_mem) (n := 32) rfl
    have r2 := reg_w hat (r := 533) (by lit_mem) (n := 32) rfl
    simp only [h] at r1 r2
    exact waitEvent (P := fun e' => ∃ ok, e' =
        ⟨384, .wait ⟨.shared, g / L.block, P.sharedBase + 98384⟩ 0 ok true .cta⟩) hf
      (V5.Core.readBits_b32 r2 (by decide)) (stateLoc hpre r1) (fun ok => ⟨ok, rfl⟩)

/-- **No closed-form event of the phase is undefined behaviour.** -/
theorem Ev.noUb {pos : Pos} (h : Ev P L g pos e) : ∀ pc f, e ≠ ⟨pc, .ub f⟩ := by
  rintro pc f rfl
  cases pos <;>
    simp only [Ev, Event.mk.injEq, reduceCtorEq, and_false, exists_false, exists_const,
      false_and] at h

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Startup

end
end

section

public section

/-! # The reference invariant of the startup phase is kept: the scan of the offsets array

The 21 loads of `cu_seqlens` (instructions 115 to 291) and the code between them: the two
entries of the thread's own sequence, then the tile counts of the sequences before it, added
up by a loop unrolled eight times (`load_3` to `load_10`, loop head at instruction 129 with the
carried registers `%r1791`, `%r1792`, `%r1793`, `%rd1166`), a block of four (`load_11` to
`load_15`), a block of two (`load_17` to `load_19`) and a last single sequence (`load_16`,
`load_20`).

One lemma per load, in the form `LoadOK`: the load reads entry `b + k` of the array through a
pointer register that holds `cu_seqlens + 8 b` (this is what places the read in the array: it
is the input of the tracking theorem and of the assumption `inputReadOnly`), and when the
loaded word is that entry the state the transition gives is at a position of the phase with
its invariant. The closed form at the loop head (`AtPos` at `load 3`): with `i` the sequence
index the loop has reached (`i % 8 = 0`, `i + 8 ≤ seq`),

    %r1791 = %r1792 = i,   %r1793 = ft i,   %rd1166 = cu i,   %rd20 = cu_seqlens + 8 i

where `cu i` is entry `i` and `ft i` the number of tiles of the sequences before `i`.

Each proof decides the branch conditions of the transition in closed form first (they compare
the sequence index, its remainders modulo 8, 4 and 2 and the loop counter), then closes the
four parts of the successor's invariant with the facts of the position, the equations of
`Arith` instantiated at the entries involved (`cu_r32`, `step_word`, `ptr_word`, `len_word`,
`tiles_word`) and `omega` for the index arithmetic. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Startup
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence

noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
  {w : Nat → BitVec 64} {p : Nat → Bool} {x : Nat → Value}

/-- `scan_pre`: the facts of a load position, with `s` for the sequence index. -/
syntax "scan_pre" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| scan_pre) => `(tactic| (
      have e0 := h.base.offs
      dsimp only at e0
      obtain ⟨-, hb, h⟩ := h
      have hsq := seq_lt hpre g
      have hN := hpre.sequencesLt
      obtain ⟨s, hs⟩ : ∃ s, seqOf P g = s := ⟨_, rfl⟩
      simp only [AtPos, finVal, Flags, flagsOf, Cta, Own, Loop8, Mid, hs] at h hsq))

/-- `scan_pos [lemmas]`: register facts of the successor, with the index arithmetic by
`omega`. -/
syntax "scan_pos" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| scan_pos [$ls,*]) => `(tactic| (
      (try file_simp [AtPos, finVal, Flags, flagsOf, Scan, Cta, Own, Loop8, Mid,
        Bool.false_eq_true, ↓reduceIte, and_self, and_true, true_and, hs, e0, i32_zero,
        Nat.add_zero, Nat.mul_zero, Bool.not_true, Bool.not_false, $ls,*]) <;>
      (try word_norm) <;> (try simp only [and_self, and_true, true_and]) <;>
      (try ((repeat' apply And.intro) <;> first | omega | rfl | (congr 1; omega)))))

/-- `scan_at pos [lemmas]`: the successor is at `pos`. -/
syntax "scan_at " term:max " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| scan_at $pos [$ls,*]) => `(tactic| (
      refine ⟨$pos, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
      · ref_site [hs, e0, i32_zero, Bool.not_true, Bool.not_false, $ls,*]
      · ref_base [hs, e0, i32_zero, Bool.not_true, Bool.not_false, $ls,*]
      · scan_pos [$ls,*]
      · ref_led
      · ref_el
      · ref_left))

/-! ### The two entries of the thread's sequence -/

theorem st_load_0 (hpre : Pre P L mem0) (h : RefAt P g (.load 0) ⟨.load 0, w, p, x⟩) :
    LoadOK P g 0 2264 0 w (after_load_0 L g ⟨.load 0, w, p, x⟩) := by
  scan_pre
  refine ⟨s, h.2.2.2, by omega, ?_⟩
  scan_at (.load 1) [after_load_0, h]

theorem st_load_1 (hpre : Pre P L mem0) (h : RefAt P g (.load 1) ⟨.load 1, w, p, x⟩) :
    LoadOK P g 1 2264 1 w (after_load_1 L g ⟨.load 1, w, p, x⟩) := by
  scan_pre
  refine ⟨s, h.2.2.2.1, by omega, ?_⟩
  have hs32 : s < 2 ^ 32 := by omega
  have r1 := cu_r32 hpre (i := s + 1) (by omega)
  have r0 := cu_r32 hpre (i := s) (by omega)
  have l0 := len_word hpre (i := s) hsq
  have t0 := tiles_word hpre (i := s) hsq
  have p0 := ptr_word hpre (j := 0) (by omega)
  have a7 := and7 hs32
  have a3 := and3 hs32
  have a8 := and8 (s := s) (by omega)
  have m8 : s % 8 < 2 ^ 32 := by omega
  have m4 : s % 4 < 2 ^ 32 := by omega
  by_cases h0 : s = 0
  · have c15 := (cmp_eq0 hs32).trans (decide_eq_true h0)
    have ef : ft P s = 0 := by rw [h0]; exact ft_zero P
    scan_at (.elect 4) [after_load_1, h, c15, r1, r0, l0, t0, ef]
  · have c15 := (cmp_eq0 hs32).trans (decide_eq_false h0)
    by_cases h8 : s < 8
    · have c16 := (cmp_lt8 hs32).trans (decide_eq_true h8)
      by_cases h4 : s % 8 < 4
      · have c19 := (cmp_lt4 m8).trans (decide_eq_true h4)
        by_cases h1 : s % 4 ≠ 1
        · have c21 := (cmp_ne1 m4).trans (decide_eq_true h1)
          have e4 : s - s % 4 = 0 := by omega
          scan_at (.load 17) [after_load_1, h, c15, c16, c19, c21, a7, a3, p0, e4,
            ft_zero]
        · have c21 := (cmp_ne1 m4).trans (decide_eq_false h1)
          have e4 : s - 1 = 0 := by omega
          scan_at (.load 16) [after_load_1, h, c15, c16, c19, c21, a7, a3, p0, e4,
            ft_zero]
      · have c19 := (cmp_lt4 m8).trans (decide_eq_false h4)
        have e8 : s - s % 8 = 0 := by omega
        scan_at (.load 11) [after_load_1, h, c15, c16, c19, a7, a3, p0, e8, ft_zero]
    · have c16 := (cmp_lt8 hs32).trans (decide_eq_false h8)
      scan_at (.load 2) [after_load_1, h, c15, c16, a7, a8]

/-! ### The loop of eight -/

theorem st_load_2 (hpre : Pre P L mem0) (h : RefAt P g (.load 2) ⟨.load 2, w, p, x⟩) :
    LoadOK P g 2 2247 0 w (after_load_2 L g ⟨.load 2, w, p, x⟩) := by
  scan_pre
  refine ⟨0, by simpa using e0, by omega, ?_⟩
  have p0 := ptr_word hpre (j := 0) (by omega)
  refine ⟨.load 3, ⟨rfl, ?_, ?_⟩, by ref_led, by ref_el, by ref_left⟩
  · ref_base [after_load_2]
  · simp only [AtPos, finVal]
    refine ⟨?_, ?_, ?_, ?_, 0, ?_, ?_, ?_, ?_⟩ <;>
      scan_pos [after_load_2, h, p0, ft_zero]

/-- `loop_step j k prev acc after`: the load `j` inside the loop of eight reads entry
`i + k + 1`; its predecessor entry `i + k` is in the register the position names. -/
syntax "loop_step " term:max num " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| loop_step $pos $k [$ls,*]) => `(tactic| (
      scan_pre
      obtain ⟨hf, hr, hc, ho, i, hl, h98, hm⟩ := h
      refine ⟨i, hl.2.2.2.2.2, by omega, ?_⟩
      have r1 := cu_r32 hpre (i := i + ($k + 1)) (by omega)
      have r0 := cu_r32 hpre (i := i + $k) (by omega)
      have sw := step_word hpre (i := i + $k) (j := i + ($k + 1)) (by omega) (by omega)
      simp only [Nat.add_zero, Nat.reduceAdd] at r1 r0 sw
      refine ⟨$pos, ⟨rfl, ?_, ?_⟩, by ref_led, by ref_el, (by
        simp only [leftP, loopOf, pcOf, finVal, getLit]
        (try file_simp [$ls,*])
        omega)⟩
      · ref_base [$ls,*]
      · simp only [AtPos, finVal]
        refine ⟨?_, ?_, ?_, ?_, i, ?_, ?_, ?_⟩ <;>
          scan_pos [$ls,*, hf, hr, hc, ho, hl, h98, hm, r1, r0, sw]))

theorem st_load_3 (hpre : Pre P L mem0) (h : RefAt P g (.load 3) ⟨.load 3, w, p, x⟩) :
    LoadOK P g 3 2266 1 w (after_load_3 L g ⟨.load 3, w, p, x⟩) := by
  loop_step (.load 4) 0 [after_load_3]

theorem st_load_4 (hpre : Pre P L mem0) (h : RefAt P g (.load 4) ⟨.load 4, w, p, x⟩) :
    LoadOK P g 4 2266 2 w (after_load_4 L g ⟨.load 4, w, p, x⟩) := by
  loop_step (.load 5) 1 [after_load_4]

theorem st_load_5 (hpre : Pre P L mem0) (h : RefAt P g (.load 5) ⟨.load 5, w, p, x⟩) :
    LoadOK P g 5 2266 3 w (after_load_5 L g ⟨.load 5, w, p, x⟩) := by
  loop_step (.load 6) 2 [after_load_5]

theorem st_load_6 (hpre : Pre P L mem0) (h : RefAt P g (.load 6) ⟨.load 6, w, p, x⟩) :
    LoadOK P g 6 2266 4 w (after_load_6 L g ⟨.load 6, w, p, x⟩) := by
  loop_step (.load 7) 3 [after_load_6]

theorem st_load_7 (hpre : Pre P L mem0) (h : RefAt P g (.load 7) ⟨.load 7, w, p, x⟩) :
    LoadOK P g 7 2266 5 w (after_load_7 L g ⟨.load 7, w, p, x⟩) := by
  loop_step (.load 8) 4 [after_load_7]

theorem st_load_8 (hpre : Pre P L mem0) (h : RefAt P g (.load 8) ⟨.load 8, w, p, x⟩) :
    LoadOK P g 8 2266 6 w (after_load_8 L g ⟨.load 8, w, p, x⟩) := by
  loop_step (.load 9) 5 [after_load_8]

theorem st_load_9 (hpre : Pre P L mem0) (h : RefAt P g (.load 9) ⟨.load 9, w, p, x⟩) :
    LoadOK P g 9 2266 7 w (after_load_9 L g ⟨.load 9, w, p, x⟩) := by
  loop_step (.load 10) 6 [after_load_9]

/-- The back edge of the loop of eight, and its exits to the remainder blocks. -/
theorem st_load_10 (hpre : Pre P L mem0) (h : RefAt P g (.load 10) ⟨.load 10, w, p, x⟩) :
    LoadOK P g 10 2266 8 w (after_load_10 L g ⟨.load 10, w, p, x⟩) := by
  scan_pre
  obtain ⟨hf, hr, hc, ho, i, hl, h98, hm⟩ := h
  refine ⟨i, hl.2.2.2.2.2, by omega, ?_⟩
  have hs32 : s < 2 ^ 32 := by omega
  have m8 : s % 8 < 2 ^ 32 := by omega
  have m4 : s % 4 < 2 ^ 32 := by omega
  have r1 := cu_r32 hpre (i := i + 8) (by omega)
  have r0 := cu_r32 hpre (i := i + 7) (by omega)
  have sw := step_word hpre (i := i + 7) (j := i + 8) (by omega) (by omega)
  have e97 := addi8 (a := i) (by omega)
  have c17 := cmp_ne (a := i + 8) (b := s - s % 8) (by omega) (by omega)
  have pw := ptr_word hpre (j := i + 8) (by omega)
  have r1s := cu_r32 hpre (i := s + 1) (by omega)
  have r0s := cu_r32 hpre (i := s) (by omega)
  have l0 := len_word hpre (i := s) hsq
  have t0 := tiles_word hpre (i := s) hsq
  have a3 := and3 hs32
  by_cases hne : i + 8 ≠ s - s % 8
  · have c17t := c17.trans (decide_eq_true hne)
    have h97 : (after_load_10 L g ⟨.load 10, w, p, x⟩ (W (cu P (i + 8)))).w 2097 = W (i + 8) := by
      scan_pos [after_load_10, hf, hr, hc, ho, hl, h98, hm, e97, c17t, r1, r0, sw, pw]
    have h97' : w 2097 = W i := hl.2.2.2.2.1
    refine ⟨.load 3, ⟨?_, ?_, ?_⟩, by ref_led, by ref_el, (by
      simp only [leftP, loopOf, pcOf, finVal, getLit, h97, h97', W, BitVec.toNat_ofNat]
      omega)⟩
    · ref_site [after_load_10, hl, h98, hm, e97, c17t]
    · ref_base [after_load_10, hl, h98, hm, e97, c17t]
    · simp only [AtPos, finVal]
      refine ⟨?_, ?_, ?_, ?_, i + 8, ?_, ?_, ?_, ?_⟩ <;>
        scan_pos [after_load_10, hf, hr, hc, ho, hl, h98, hm, e97, c17t, r1, r0, sw, pw]
  · have c17f := c17.trans (decide_eq_false hne)
    have he : i + 8 = s - s % 8 := by omega
    by_cases h80 : s % 8 = 0
    · have c18 := (cmp_eq0 m8).trans (decide_eq_true h80)
      have es : ft P (i + 8) = ft P s := by rw [show i + 8 = s by omega]
      scan_at (.elect 4) [after_load_10, hf, hr, hc, ho, hl, h98, hm, e97, c17f, c18, r1,
        r0, sw, r1s, r0s, l0, t0, es]
    · have c18 := (cmp_eq0 m8).trans (decide_eq_false h80)
      by_cases h84 : s % 8 < 4
      · have c19 := (cmp_lt4 m8).trans (decide_eq_true h84)
        by_cases h41 : s % 4 ≠ 1
        · have c21 := (cmp_ne1 m4).trans (decide_eq_true h41)
          have e4 : s - s % 4 = i + 8 := by omega
          scan_at (.load 17) [after_load_10, hf, hr, hc, ho, hl, h98, hm, e97, c17f, c18,
            c19, c21, a3, r1, r0, sw, pw, e4]
        · have c21 := (cmp_ne1 m4).trans (decide_eq_false h41)
          have e4 : s - 1 = i + 8 := by omega
          scan_at (.load 16) [after_load_10, hf, hr, hc, ho, hl, h98, hm, e97, c17f, c18,
            c19, c21, a3, r1, r0, sw, pw, e4]
      · have c19 := (cmp_lt4 m8).trans (decide_eq_false h84)
        have e8 : s - s % 8 = i + 8 := by omega
        have c17g := c17f
        rw [e8] at c17g
        scan_at (.load 11) [after_load_10, hf, hr, hc, ho, hl, h98, hm, e97, c17f, c17g,
          c18, c19, a3, r1, r0, sw, pw, e8]

/-! ### The block of four -/

theorem st_load_11 (hpre : Pre P L mem0) (h : RefAt P g (.load 11) ⟨.load 11, w, p, x⟩) :
    LoadOK P g 11 2275 1 w (after_load_11 L g ⟨.load 11, w, p, x⟩) := by
  scan_pre
  refine ⟨s - s % 8, h.2.2.2.2.2.2.1, by omega, ?_⟩
  scan_at (.load 12) [after_load_11, h]

/-- `block_step pos b k`: a load inside a remainder block whose base index is `b`: it reads
entry `b + k`, and the sum advances from entry `b + m` to `b + m + 1`. -/
syntax "block_step " term:max term:max num " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| block_step $pos $b $m [$ls,*]) => `(tactic| (
      have hs32 : s < 2 ^ 32 := by omega
      have r1 := cu_r32 hpre (i := $b + ($m + 1)) (by omega)
      have r0 := cu_r32 hpre (i := $b + $m) (by omega)
      have sw := step_word hpre (i := $b + $m) (j := $b + ($m + 1)) (by omega) (by omega)
      have e94 := addi4 (a := $b) (by omega)
      have e92 := addi2 (a := $b) (by omega)
      simp only [Nat.add_zero, Nat.reduceAdd] at r1 r0 sw
      scan_at $pos [$ls,*, h, r1, r0, sw, e94, e92]))

theorem st_load_12 (hpre : Pre P L mem0) (h : RefAt P g (.load 12) ⟨.load 12, w, p, x⟩) :
    LoadOK P g 12 2275 0 w (after_load_12 L g ⟨.load 12, w, p, x⟩) := by
  scan_pre
  refine ⟨s - s % 8, h.2.2.2.2.2.2.1, by omega, ?_⟩
  block_step (.load 13) (s - s % 8) 0 [after_load_12]

theorem st_load_13 (hpre : Pre P L mem0) (h : RefAt P g (.load 13) ⟨.load 13, w, p, x⟩) :
    LoadOK P g 13 2275 2 w (after_load_13 L g ⟨.load 13, w, p, x⟩) := by
  scan_pre
  refine ⟨s - s % 8, h.2.2.2.2.2.2.1, by omega, ?_⟩
  block_step (.load 14) (s - s % 8) 1 [after_load_13]

theorem st_load_14 (hpre : Pre P L mem0) (h : RefAt P g (.load 14) ⟨.load 14, w, p, x⟩) :
    LoadOK P g 14 2275 3 w (after_load_14 L g ⟨.load 14, w, p, x⟩) := by
  scan_pre
  refine ⟨s - s % 8, h.2.2.2.2.2.2.1, by omega, ?_⟩
  block_step (.load 15) (s - s % 8) 2 [after_load_14]

theorem st_load_15 (hpre : Pre P L mem0) (h : RefAt P g (.load 15) ⟨.load 15, w, p, x⟩) :
    LoadOK P g 15 2275 4 w (after_load_15 L g ⟨.load 15, w, p, x⟩) := by
  scan_pre
  refine ⟨s - s % 8, h.2.2.2.2.2.2.1, by omega, ?_⟩
  have hs32 : s < 2 ^ 32 := by omega
  have m4 : s % 4 < 2 ^ 32 := by omega
  have r1 := cu_r32 hpre (i := s - s % 8 + 4) (by omega)
  have r0 := cu_r32 hpre (i := s - s % 8 + 3) (by omega)
  have sw := step_word hpre (i := s - s % 8 + 3) (j := s - s % 8 + 4) (by omega) (by omega)
  have pw := ptr_word hpre (j := s - s % 8 + 4) (by omega)
  have r1s := cu_r32 hpre (i := s + 1) (by omega)
  have r0s := cu_r32 hpre (i := s) (by omega)
  have l0 := len_word hpre (i := s) hsq
  have t0 := tiles_word hpre (i := s) hsq
  by_cases h40 : s % 4 = 0
  · have c20 := (cmp_eq0 m4).trans (decide_eq_true h40)
    have es : ft P (s - s % 8 + 4) = ft P s := by rw [show s - s % 8 + 4 = s by omega]
    scan_at (.elect 4) [after_load_15, h, c20, r1, r0, sw, r1s, r0s, l0, t0, es]
  · have c20 := (cmp_eq0 m4).trans (decide_eq_false h40)
    by_cases h41 : s % 4 ≠ 1
    · have c21 := (cmp_ne1 m4).trans (decide_eq_true h41)
      have e4 : s - s % 4 = s - s % 8 + 4 := by omega
      scan_at (.load 17) [after_load_15, h, c20, c21, r1, r0, sw, pw, e4]
    · have c21 := (cmp_ne1 m4).trans (decide_eq_false h41)
      have e4 : s - 1 = s - s % 8 + 4 := by omega
      scan_at (.load 16) [after_load_15, h, c20, c21, r1, r0, sw, pw, e4]

/-! ### The block of two and the last sequence -/

theorem st_load_16 (hpre : Pre P L mem0) (h : RefAt P g (.load 16) ⟨.load 16, w, p, x⟩) :
    LoadOK P g 16 2286 0 w (after_load_16 L g ⟨.load 16, w, p, x⟩) := by
  scan_pre
  refine ⟨s - 1, h.2.2.2.2.2.1, by omega, ?_⟩
  have pw := ptr_word hpre (j := s - 1) (by omega)
  scan_at (.load 20) [after_load_16, h, pw]

theorem st_load_17 (hpre : Pre P L mem0) (h : RefAt P g (.load 17) ⟨.load 17, w, p, x⟩) :
    LoadOK P g 17 2282 1 w (after_load_17 L g ⟨.load 17, w, p, x⟩) := by
  scan_pre
  refine ⟨s - s % 4, h.2.2.2.2.2.1, by omega, ?_⟩
  scan_at (.load 18) [after_load_17, h]

theorem st_load_18 (hpre : Pre P L mem0) (h : RefAt P g (.load 18) ⟨.load 18, w, p, x⟩) :
    LoadOK P g 18 2282 0 w (after_load_18 L g ⟨.load 18, w, p, x⟩) := by
  scan_pre
  refine ⟨s - s % 4, h.2.2.2.2.2.1, by omega, ?_⟩
  block_step (.load 19) (s - s % 4) 0 [after_load_18]

theorem st_load_19 (hpre : Pre P L mem0) (h : RefAt P g (.load 19) ⟨.load 19, w, p, x⟩) :
    LoadOK P g 19 2282 2 w (after_load_19 L g ⟨.load 19, w, p, x⟩) := by
  scan_pre
  refine ⟨s - s % 4, h.2.2.2.2.2.1, by omega, ?_⟩
  have hs32 : s < 2 ^ 32 := by omega
  have m2 : s % 2 < 2 ^ 32 := by omega
  have r1 := cu_r32 hpre (i := s - s % 4 + 2) (by omega)
  have r0 := cu_r32 hpre (i := s - s % 4 + 1) (by omega)
  have sw := step_word hpre (i := s - s % 4 + 1) (j := s - s % 4 + 2) (by omega) (by omega)
  have pw := ptr_word hpre (j := s - s % 4 + 2) (by omega)
  have r1s := cu_r32 hpre (i := s + 1) (by omega)
  have r0s := cu_r32 hpre (i := s) (by omega)
  have l0 := len_word hpre (i := s) hsq
  have t0 := tiles_word hpre (i := s) hsq
  have a1 := and1 hs32
  by_cases hodd : s % 2 ≠ 0
  · have c22 := (cmp_ne0 m2).trans (decide_eq_true hodd)
    have e1 : s - 1 = s - s % 4 + 2 := by omega
    scan_at (.load 20) [after_load_19, h, a1, c22, r1, r0, sw, pw, e1]
  · have c22 := (cmp_ne0 m2).trans (decide_eq_false hodd)
    have es : ft P (s - s % 4 + 2) = ft P s := by rw [show s - s % 4 + 2 = s by omega]
    scan_at (.elect 4) [after_load_19, h, a1, c22, r1, r0, sw, r1s, r0s, l0, t0, es]

theorem st_load_20 (hpre : Pre P L mem0) (h : RefAt P g (.load 20) ⟨.load 20, w, p, x⟩) :
    LoadOK P g 20 2288 1 w (after_load_20 L g ⟨.load 20, w, p, x⟩) := by
  scan_pre
  refine ⟨s - 1, h.2.2.2.2.2.1, by omega, ?_⟩
  have e : s - 1 + 1 = s := by omega
  have r1 := cu_r32 hpre (i := s) (by omega)
  have r0 := cu_r32 hpre (i := s - 1) (by omega)
  have sw := step_word hpre (i := s - 1) (j := s) (by omega) (by omega)
  have r1s := cu_r32 hpre (i := s + 1) (by omega)
  have l0 := len_word hpre (i := s) hsq
  have t0 := tiles_word hpre (i := s) hsq
  scan_at (.elect 4) [after_load_20, h, e, r1, r0, sw, r1s, l0, t0]

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Startup

end
end

section

public section

/-! # The reference invariant of the startup phase along every thread

`startup_inv_upto`, `startup_inv_of_shfl`: in a consistent execution, before each event of a
launched thread the state of the thread's machine satisfies the invariant of the startup phase
(`Inv`: a position, its register facts, its ledger), or the thread has left the phase through
its exit (`Out` held at an earlier position). `startup_followed`: at a state of the phase the
machine does not give up on the thread's event: this is the startup part of the tracking
theorem (`Frame.tracked_of`), and the only part with content, since the machine's only give-up
is at the 21 loads of the offsets array. The final form of the invariant, `startup_inv`, is in
`Startup/Shfl.lean`: there the hypothesis `hS` below is proved.

Hypotheses, stated exactly:

* `hpre : Pre P L mem0`: the launch facts of `Common`, the ranges of `Arith`, and (in
  `returned_offs`) the launch content of the offsets array;
* `hC : ∀ g < L.threads, (code L g).Sound`: soundness of the generated machine. It gives the
  concrete state and the firing fact at each event (`Frame.fired_site`); tracking is **not**
  assumed;
* `hX : Consistent L kernel Assumptions.all mem0 X`;
* `hS : ShflWarp X g`, or `ShflBefore X g n` for the events before position `n`: every shuffle
  of thread `g` returned a value whose word is the thread's warp index (a fact about the other
  lanes of the warp; `Startup/Shfl.lean: shflWarp` proves it by induction on the ordinal of
  the shuffle, with `startup_inv_upto` for the earlier events; the two other returned-value
  facts, elections and offset loads, are proved here from `hX` and `hpre`).

The proof is `phase_inv` (`Ref/Lib.lean`) with one step per position (`good_at`): the event's
closed form (`ev_at`), what it returned (`RetEv`), the transition equation `nextR_<site>` and
the site's lemma of `Steps` or `Scan`. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Startup
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence

noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}
  {w : Nat → BitVec 64} {p : Nat → Bool} {x : Nat → Value}
  {t : TState} {ins : Instr} {e : Event} {o : Option TState}

/-- Every shuffle of thread `g` returned a value whose word is the thread's warp index. -/
@[expose]
def ShflWarp (X : Execution) (g : Nat) : Prop :=
  ∀ {k pc b c : Nat} {md : ShflMode} {a v : Value} {ok : Bool},
    X.get (g, k) = some ⟨pc, .shfl md a b c v ok⟩ → wordOf v = some (warp g)

/-- **The returned-value facts of a thread** in a consistent execution under `Pre`. -/
theorem returned (hpre : Pre P L mem0) {K : Kernel}
    (hX : Consistent L K Assumptions.all mem0 X) (hS : ShflWarp X g) : Returned P X g :=
  ⟨returned_elect hX, hS, fun hi hpc hl he => returned_offs hpre hX hi hpc hl he⟩

/-- What one event of the thread returned. -/
structure RetEv (P : Params) (g : Nat) (e : Event) : Prop where
  elect : ∀ {pc inst ld : Nat}, e = ⟨pc, .elect 4294967295 inst ld⟩ → ld = 0
  shfl : ∀ {pc b c : Nat} {md : ShflMode} {a v : Value} {ok : Bool},
    e = ⟨pc, .shfl md a b c v ok⟩ → wordOf v = some (warp g)
  offs : ∀ {pc i : Nat} {bs : List (Option Byte)}, i ≤ P.sequences →
    Assumptions.inputReadSites.contains pc = true → bs.length = 8 →
    e = ⟨pc, .rd { loc := P.offsetLoc i, size := 8 } bs⟩ →
      rebuild 3 bs = .ok (.bits 64 (W (firstToken P.length i)))

theorem retEv_of (hR : Returned P X g) {k : Nat} (he : X.get (g, k) = some e) :
    RetEv P g e :=
  ⟨fun h => hR.elect (h ▸ he), fun h => hR.shfl (h ▸ he),
    fun hi hpc hl h => hR.offs hi hpc hl (h ▸ he)⟩

/-- **One step from a position**: the successor is at a position of the phase, with the
ledger advanced by the event, or it is the exit. -/
@[expose]
def Step (P : Params) (g : Nat) (pos : Pos) (w : Nat → BitVec 64) (e : Event) (d' : D) :
    Prop :=
  (∃ pos', RefAt P g pos' d' ∧ led g pos' = led g pos + ledEv e ∧
      elects g pos' = elects g pos + elOf pos ∧
      leftP P g pos' d'.w + (if e.counts = true then 1 else 0) ≤ leftP P g pos w) ∨
    (Exit P g d' ∧ ledExit g = led g pos + ledEv e ∧
      electsExit g = elects g pos + elOf pos ∧
      13 + (if e.counts = true then 1 else 0) ≤ leftP P g pos w)

/-- **A position is good for an event**: the event is not undefined behaviour, the machine's
successor is a state (not a give-up, not dead), and that state is a step of the phase. -/
@[expose]
def Good (P : Params) (L : Launch) (g : Nat) (pos : Pos) (w : Nat → BitVec 64)
    (p : Nat → Bool) (x : Nat → Value) (e : Event) : Prop :=
  (∀ pc f, e ≠ ⟨pc, .ub f⟩) ∧
    ∃ d', Thread.next L g ⟨pos.site, w, p, x⟩ e = some (some d') ∧ Step P g pos w e d'

theorem good_plain {pos : Pos} {δ : Led} {aft : D}
    (hnx : Thread.next L g ⟨pos.site, w, p, x⟩ e = some (some aft)) (h : Succ P g pos w δ aft)
    (hδ : ledEv e = δ) (hnu : ∀ pc f, e ≠ ⟨pc, .ub f⟩) (hcn : e.counts = true) :
    Good P L g pos w p x e := by
  obtain ⟨pos', h1, h2, h3, h4⟩ := h
  exact ⟨hnu, aft, hnx, .inl ⟨pos', h1, by rw [h2, hδ], h3, by simpa [hcn] using h4⟩⟩

theorem good_elect (hpre : Pre P L mem0) {pos : Pos} {f : Nat → Bool → D} {pc : Nat}
    (hnx : Thread.next L g ⟨pos.site, w, p, x⟩ e = elNext L g e f) (hret : RetEv P g e)
    (hev : ∃ inst ld, e = ⟨pc, .elect 4294967295 inst ld⟩)
    (h : Succ P g pos w ⟨0, 0, 0, 0, 0, 0⟩ (f 0 (decide (lane g = 0)))) :
    Good P L g pos w p x e := by
  obtain ⟨inst, ld, rfl⟩ := hev
  obtain rfl := hret.elect rfl
  obtain ⟨pos', h1, h2, h3, h4⟩ := h
  refine ⟨(fun _ _ h' => by cases h'), f 0 (decide (lane g = 0)), ?_, .inl ⟨pos', h1, (by
    rw [h2]; rfl), h3, h4⟩⟩
  rw [hnx]
  by_cases h0 : lane g = 0 <;> simp [elNext, laneOf_eq hpre, h0]

theorem good_electB (hpre : Pre P L mem0) {pos : Pos} {f : Nat → Bool → D} {pc : Nat}
    (hnx : Thread.next L g ⟨pos.site, w, p, x⟩ e = elNextB L g e f) (hret : RetEv P g e)
    (hev : ∃ inst ld, e = ⟨pc, .elect 4294967295 inst ld⟩)
    (h : Succ P g pos w ⟨0, 0, 0, 0, 0, 0⟩ (f 0 (decide (lane g = 0)))) :
    Good P L g pos w p x e := by
  obtain ⟨inst, ld, rfl⟩ := hev
  obtain rfl := hret.elect rfl
  obtain ⟨pos', h1, h2, h3, h4⟩ := h
  refine ⟨(fun _ _ h' => by cases h'), f 0 (decide (lane g = 0)), ?_, .inl ⟨pos', h1, (by
    rw [h2]; rfl), h3, h4⟩⟩
  have hb : (lane g == 0) = decide (lane g = 0) := by
    by_cases h0 : lane g = 0 <;> simp [h0]
  rw [hnx]
  simp only [elNextB, laneOf_eq hpre, hb]

theorem good_shfl {pos : Pos} {f : BitVec 64 → Bool → D} {pc b c : Nat} {a : Value}
    (hnx : Thread.next L g ⟨pos.site, w, p, x⟩ e = shNext e f) (hret : RetEv P g e)
    (hev : ∃ v ok, e = ⟨pc, .shfl .idx a b c v ok⟩)
    (h : ∀ ok, Succ P g pos w ⟨0, 0, 0, 0, 0, 1⟩ (f (W (warp g)) ok)) :
    Good P L g pos w p x e := by
  obtain ⟨v, ok, rfl⟩ := hev
  have hv := hret.shfl rfl
  obtain ⟨pos', h1, h2, h3, h4⟩ := h ok
  refine ⟨(fun _ _ h' => by cases h'), f (W (warp g)) ok, ?_, .inl ⟨pos', h1, (by
    rw [h2]; rfl), h3, h4⟩⟩
  rw [hnx]
  simp only [shNext, hv]

/-- The sites of the 21 load positions are the load instructions of the assumption
`inputReadOnly`. -/
theorem load_site (j : Fin 21) :
    Assumptions.inputReadSites.contains (Pos.load j).site.pc = true := by
  fin_cases j <;> rfl

/-- **A load through a pointer to entry `b` with displacement `8 k`** reads the eight bytes of
entry `b + k`; the address is a multiple of 8, so the load is not undefined behaviour. -/
theorem offsets_rd (hpre : Pre P L mem0) {pc base b k : Nat} {off : Int} {ds : List Nat}
    (hf : Fires pc (loadTmpl Assumptions.all L g t .global false 64 ds base off) e o)
    (hr : t.regs base = some (.bits 64 (W (P.offsetsBase + 8 * b)))) (hs : t.sub = 0)
    (hoff : off = ((8 * k : Nat) : Int)) (hk : b + k ≤ P.sequences) (hds : ds.length = 1) :
    ∃ bs, bs.length = 8 ∧ e = ⟨pc, .rd { loc := P.offsetLoc (b + k), size := 8 } bs⟩ := by
  have hlt := offsets_lt hpre
  have hal := hpre.offsetsAlign
  subst hoff
  have hl : (truncBits 64 (W (P.offsetsBase + 8 * b)) + BitVec.ofInt 64 ((8 * k : Nat) : Int)).toNat
      = P.offsetsBase + 8 * (b + k) := by
    simp only [truncBits, W, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
    omega
  have hea : effAddr L g t .global base ((8 * k : Nat) : Int) =
      .ok ⟨.global, 0, P.offsetsBase + 8 * (b + k)⟩ := by
    rw [← hl]
    simp [effAddr, readBits, readReg, hr, bind, Except.bind, pure, Except.pure]
  refine loadEvent (P := fun e' => ∃ bs, bs.length = 8 ∧
      e' = ⟨pc, .rd { loc := P.offsetLoc (b + k), size := 8 } bs⟩) hf hea hs
    (fun bs hbs => ⟨bs, hbs, ?_⟩) (fun hm => ?_)
  · simp only [Loc.at, Params.offsetLoc, Nat.reduceDiv, Nat.mul_zero, Nat.add_zero]
  · exfalso
    simp only [hds, Nat.reduceDiv, Nat.mul_one] at hm
    omega

theorem good_load (hpre : Pre P L mem0) {j : Fin 21} {ptr k : Nat} {aft : BitVec 64 → D}
    (hnx : Thread.next L g ⟨(Pos.load j).site, w, p, x⟩ e = loadWord e aft) (hret : RetEv P g e)
    (hok : LoadOK P g j ptr k w aft)
    (hacc : ∀ b, w ptr = W (P.offsetsBase + 8 * b) → b + k ≤ P.sequences → ∃ bs,
      bs.length = 8 ∧ e = ⟨(Pos.load j).site.pc,
        .rd { loc := P.offsetLoc (b + k), size := 8 } bs⟩) :
    Good P L g (.load j) w p x e := by
  obtain ⟨b, hb, hk, pos', h1, h2, h3, h4⟩ := hok
  obtain ⟨bs, hl, rfl⟩ := hacc b hb hk
  have hx := hret.offs hk (load_site j) hl rfl
  refine ⟨(fun _ _ h' => by cases h'), aft (W (cu P (b + k))), ?_, .inl ⟨pos', h1, (by
    rw [h2]; rfl), h3, h4⟩⟩
  rw [hnx, loadWord_rd hx, onWord64_bits]

theorem good_wait (hpre : Pre P L mem0) (h : RefAt P g .wait ⟨.mbarWait 0, w, p, x⟩)
    (hev : Ev P L g .wait e) : Good P L g .wait w p x e := by
  obtain ⟨ok, rfl⟩ := hev
  have hnx := nextR_mbarWait_0 (L := L) (g := g) w p x
    ⟨384, .wait ⟨.shared, g / L.block, P.sharedBase + 98384⟩ 0 ok true .cta⟩
  refine ⟨(fun _ _ h' => by cases h'), ?_⟩
  cases ok
  · obtain ⟨pos', h1, h2, h3, h4⟩ := st_wait_no (L := L) hpre h
    exact ⟨_, hnx, .inl ⟨pos', h1, (by rw [h2]; rfl), h3, h4⟩⟩
  · obtain ⟨h1, h2, h3, h4⟩ := st_wait_ok (L := L) hpre h
    exact ⟨_, hnx, .inr ⟨h1, (by rw [h2]; rfl), h3, h4⟩⟩

/-- `load_acc r k`: the access of the load of the current case, through the pointer register
`r` with displacement `8 k`. -/
syntax "load_acc " num num : tactic
set_option hygiene false in
macro_rules
  | `(tactic| load_acc $r $k) => `(tactic| (
      intro b hb hk
      obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
      have r1 := reg_w hat (r := $r) (by lit_mem) (n := 64) rfl
      dsimp only at r1
      rw [hb] at r1
      rw [eventTmpl, memTmpl_direct_weakLoad rfl rfl rfl rfl rfl] at hf
      dsimp only [PTX.DType.width] at hf
      exact offsets_rd hpre hf r1 hat.2.1 (k := $k) rfl hk rfl))

set_option maxRecDepth 8000 in
/-- **Every position of the phase is good for the event fired at it.** -/
theorem good_at (hpre : Pre P L mem0) (hg : g < L.threads) (pos : Pos)
    (h : RefAt P g pos ⟨pos.site, w, p, x⟩) (hat : (code L g).AtD ⟨pos.site, w, p, x⟩ t)
    (hc : kernel.code[pos.site.pc]? = some ins)
    (hf : Fires pos.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hret : RetEv P g e) : Good P L g pos w p x e := by
  cases pos with
  | elect j =>
    have hev := ev_at hpre hg _ h hat hc hf (fun hs => hs)
    fin_cases j
    · exact good_elect hpre (nextR_elect_0 w p x e) hret hev (st_elect_0 hpre h)
    · exact good_elect hpre (nextR_elect_1 w p x e) hret hev (st_elect_1 hpre h)
    · exact good_elect hpre (nextR_elect_2 w p x e) hret hev (st_elect_2 hpre h)
    · exact good_elect hpre (nextR_elect_3 w p x e) hret hev (st_elect_3 hpre h)
    · exact good_electB hpre (nextR_elect_4 w p x e) hret hev (st_elect_4 hpre h)
  | shfl j =>
    have hev := ev_at hpre hg _ h hat hc hf (fun hs => hs)
    fin_cases j
    · obtain ⟨v, ok, rfl⟩ := hev
      exact good_plain (nextR_shfl_0 w p x _) (st_shfl_0 hpre ok h) rfl
          (fun _ _ h' => by cases h') rfl
    · exact good_shfl (nextR_shfl_1 w p x e) hret hev fun ok => st_shfl_1 hpre ok h
    · exact good_shfl (nextR_shfl_2 w p x e) hret hev fun ok => st_shfl_2 hpre ok h
  | init j =>
    have hev := ev_at hpre hg _ h hat hc hf (fun hs => hs)
    fin_cases j
    · exact good_plain (nextR_mbarInit_0 w p x e) (st_init_0 hpre h) (by rw [hev]; rfl)
        (by rw [hev]; intro _ _ h'; cases h') (by rw [hev]; rfl)
    · exact good_plain (nextR_mbarInit_1 w p x e) (st_init_1 hpre h) (by rw [hev]; rfl)
        (by rw [hev]; intro _ _ h'; cases h') (by rw [hev]; rfl)
    · exact good_plain (nextR_mbarInit_2 w p x e) (st_init_2 hpre h) (by rw [hev]; rfl)
        (by rw [hev]; intro _ _ h'; cases h') (by rw [hev]; rfl)
    · exact good_plain (nextR_mbarInit_3 w p x e) (st_init_3 hpre h) (by rw [hev]; rfl)
        (by rw [hev]; intro _ _ h'; cases h') (by rw [hev]; rfl)
    · exact good_plain (nextR_mbarInit_4 w p x e) (st_init_4 hpre h) (by rw [hev]; rfl)
        (by rw [hev]; intro _ _ h'; cases h') (by rw [hev]; rfl)
    · exact good_plain (nextR_mbarInit_5 w p x e) (st_init_5 hpre h) (by rw [hev]; rfl)
        (by rw [hev]; intro _ _ h'; cases h') (by rw [hev]; rfl)
    · exact good_plain (nextR_mbarInit_6 w p x e) (st_init_6 hpre h) (by rw [hev]; rfl)
        (by rw [hev]; intro _ _ h'; cases h') (by rw [hev]; rfl)
    · exact good_plain (nextR_mbarInit_7 w p x e) (st_init_7 hpre h) (by rw [hev]; rfl)
        (by rw [hev]; intro _ _ h'; cases h') (by rw [hev]; rfl)
    · exact good_plain (nextR_mbarInit_8 w p x e) (st_init_8 hpre h) (by rw [hev]; rfl)
        (by rw [hev]; intro _ _ h'; cases h') (by rw [hev]; rfl)
    · exact good_plain (nextR_mbarInit_9 w p x e) (st_init_9 hpre h) (by rw [hev]; rfl)
        (by rw [hev]; intro _ _ h'; cases h') (by rw [hev]; rfl)
    · exact good_plain (nextR_mbarInit_10 w p x e) (st_init_10 hpre h) (by rw [hev]; rfl)
        (by rw [hev]; intro _ _ h'; cases h') (by rw [hev]; rfl)
  | fence j =>
    have hev := ev_at hpre hg _ h hat hc hf (fun hs => hs)
    fin_cases j
    · exact good_plain (nextR_fenceMbarInit_0 w p x e) (st_fence_0 hpre h) (by rw [hev]; rfl)
        (by rw [hev]; intro _ _ h'; cases h') (by rw [hev]; rfl)
    · exact good_plain (nextR_fenceMbarInit_1 w p x e) (st_fence_1 hpre h) (by rw [hev]; rfl)
        (by rw [hev]; intro _ _ h'; cases h') (by rw [hev]; rfl)
    · exact good_plain (nextR_fenceMbarInit_2 w p x e) (st_fence_2 hpre h) (by rw [hev]; rfl)
        (by rw [hev]; intro _ _ h'; cases h') (by rw [hev]; rfl)
  | bar j =>
    have hev := ev_at hpre hg _ h hat hc hf (fun hs => hs)
    fin_cases j
    · exact good_plain (nextR_bar_0 w p x e) (st_bar_0 hpre hg h) (by rw [hev]; rfl)
        (by rw [hev]; intro _ _ h'; cases h') (by rw [hev]; rfl)
    · exact good_plain (nextR_bar_1 w p x e) (st_bar_1 hpre hg h) (by rw [hev]; rfl)
        (by rw [hev]; intro _ _ h'; cases h') (by rw [hev]; rfl)
    · exact good_plain (nextR_bar_2 w p x e) (st_bar_2 hpre h) (by rw [hev]; rfl)
        (by rw [hev]; intro _ _ h'; cases h') (by rw [hev]; rfl)
  | load j =>
    fin_cases j
    · exact good_load hpre (nextR_load_0 w p x e) hret (st_load_0 hpre h) (by load_acc 2264 0)
    · exact good_load hpre (nextR_load_1 w p x e) hret (st_load_1 hpre h) (by load_acc 2264 1)
    · exact good_load hpre (nextR_load_2 w p x e) hret (st_load_2 hpre h) (by load_acc 2247 0)
    · exact good_load hpre (nextR_load_3 w p x e) hret (st_load_3 hpre h) (by load_acc 2266 1)
    · exact good_load hpre (nextR_load_4 w p x e) hret (st_load_4 hpre h) (by load_acc 2266 2)
    · exact good_load hpre (nextR_load_5 w p x e) hret (st_load_5 hpre h) (by load_acc 2266 3)
    · exact good_load hpre (nextR_load_6 w p x e) hret (st_load_6 hpre h) (by load_acc 2266 4)
    · exact good_load hpre (nextR_load_7 w p x e) hret (st_load_7 hpre h) (by load_acc 2266 5)
    · exact good_load hpre (nextR_load_8 w p x e) hret (st_load_8 hpre h) (by load_acc 2266 6)
    · exact good_load hpre (nextR_load_9 w p x e) hret (st_load_9 hpre h) (by load_acc 2266 7)
    · exact good_load hpre (nextR_load_10 w p x e) hret (st_load_10 hpre h) (by load_acc 2266 8)
    · exact good_load hpre (nextR_load_11 w p x e) hret (st_load_11 hpre h) (by load_acc 2275 1)
    · exact good_load hpre (nextR_load_12 w p x e) hret (st_load_12 hpre h) (by load_acc 2275 0)
    · exact good_load hpre (nextR_load_13 w p x e) hret (st_load_13 hpre h) (by load_acc 2275 2)
    · exact good_load hpre (nextR_load_14 w p x e) hret (st_load_14 hpre h) (by load_acc 2275 3)
    · exact good_load hpre (nextR_load_15 w p x e) hret (st_load_15 hpre h) (by load_acc 2275 4)
    · exact good_load hpre (nextR_load_16 w p x e) hret (st_load_16 hpre h) (by load_acc 2286 0)
    · exact good_load hpre (nextR_load_17 w p x e) hret (st_load_17 hpre h) (by load_acc 2282 1)
    · exact good_load hpre (nextR_load_18 w p x e) hret (st_load_18 hpre h) (by load_acc 2282 0)
    · exact good_load hpre (nextR_load_19 w p x e) hret (st_load_19 hpre h) (by load_acc 2282 2)
    · exact good_load hpre (nextR_load_20 w p x e) hret (st_load_20 hpre h) (by load_acc 2288 1)
  | arrive =>
    have hev := ev_at hpre hg _ h hat hc hf (fun hs => hs)
    exact good_plain (nextR_mbarArrive_0 w p x e) (st_arrive hpre hg h) (by rw [hev]; rfl)
        (by rw [hev]; intro _ _ h'; cases h') (by rw [hev]; rfl)
  | copy j =>
    have hev := ev_at hpre hg _ h hat hc hf (fun hs => hs)
    fin_cases j
    · exact good_plain (nextR_tensorCopy_0 w p x e) (st_copy_0 hpre h) (by rw [hev]; rfl)
        (by rw [hev]; intro _ _ h'; cases h') (by rw [hev]; rfl)
    · exact good_plain (nextR_tensorCopy_1 w p x e) (st_copy_1 hpre h) (by rw [hev]; rfl)
        (by rw [hev]; intro _ _ h'; cases h') (by rw [hev]; rfl)
    · exact good_plain (nextR_tensorCopy_2 w p x e) (st_copy_2 hpre h) (by rw [hev]; rfl)
        (by rw [hev]; intro _ _ h'; cases h') (by rw [hev]; rfl)
    · exact good_plain (nextR_tensorCopy_3 w p x e) (st_copy_3 hpre h) (by rw [hev]; rfl)
        (by rw [hev]; intro _ _ h'; cases h') (by rw [hev]; rfl)
    · exact good_plain (nextR_tensorCopy_4 w p x e) (st_copy_4 hpre h) (by rw [hev]; rfl)
        (by rw [hev]; intro _ _ h'; cases h') (by rw [hev]; rfl)
    · exact good_plain (nextR_tensorCopy_5 w p x e) (st_copy_5 hpre h) (by rw [hev]; rfl)
        (by rw [hev]; intro _ _ h'; cases h') (by rw [hev]; rfl)
    · exact good_plain (nextR_tensorCopy_6 w p x e) (st_copy_6 hpre h) (by rw [hev]; rfl)
        (by rw [hev]; intro _ _ h'; cases h') (by rw [hev]; rfl)
    · exact good_plain (nextR_tensorCopy_7 w p x e) (st_copy_7 hpre h) (by rw [hev]; rfl)
        (by rw [hev]; intro _ _ h'; cases h') (by rw [hev]; rfl)
    · exact good_plain (nextR_tensorCopy_8 w p x e) (st_copy_8 hpre h) (by rw [hev]; rfl)
        (by rw [hev]; intro _ _ h'; cases h') (by rw [hev]; rfl)
    · exact good_plain (nextR_tensorCopy_9 w p x e) (st_copy_9 hpre h) (by rw [hev]; rfl)
        (by rw [hev]; intro _ _ h'; cases h') (by rw [hev]; rfl)
    · exact good_plain (nextR_tensorCopy_10 w p x e) (st_copy_10 hpre h) (by rw [hev]; rfl)
        (by rw [hev]; intro _ _ h'; cases h') (by rw [hev]; rfl)
    · exact good_plain (nextR_tensorCopy_11 w p x e) (st_copy_11 hpre h) (by rw [hev]; rfl)
        (by rw [hev]; intro _ _ h'; cases h') (by rw [hev]; rfl)
    · exact good_plain (nextR_tensorCopy_12 w p x e) (st_copy_12 hpre h) (by rw [hev]; rfl)
        (by rw [hev]; intro _ _ h'; cases h') (by rw [hev]; rfl)
    · exact good_plain (nextR_tensorCopy_13 w p x e) (st_copy_13 hpre h) (by rw [hev]; rfl)
        (by rw [hev]; intro _ _ h'; cases h') (by rw [hev]; rfl)
    · exact good_plain (nextR_tensorCopy_14 w p x e) (st_copy_14 hpre h) (by rw [hev]; rfl)
        (by rw [hev]; intro _ _ h'; cases h') (by rw [hev]; rfl)
    · exact good_plain (nextR_tensorCopy_15 w p x e) (st_copy_15 hpre h) (by rw [hev]; rfl)
        (by rw [hev]; intro _ _ h'; cases h') (by rw [hev]; rfl)
  | wait => exact good_wait hpre h (ev_at hpre hg _ h hat hc hf (fun hs => hs))

/-- The event of a load of the offsets array, from the step lemma of its site (the pointer and
its range) and the access the pointer gives. -/
theorem load_ev {j : Fin 21} {ptr k : Nat} {aft : BitVec 64 → D}
    (hok : LoadOK P g j ptr k w aft)
    (hacc : ∀ b, w ptr = W (P.offsetsBase + 8 * b) → b + k ≤ P.sequences → ∃ bs,
      bs.length = 8 ∧ e = ⟨(Pos.load j).site.pc,
        .rd { loc := P.offsetLoc (b + k), size := 8 } bs⟩) : Ev P L g (.load j) e := by
  obtain ⟨b, hb, hk, -⟩ := hok
  obtain ⟨bs, hl, rfl⟩ := hacc b hb hk
  exact ⟨b + k, hk, bs, hl, rfl⟩

set_option maxRecDepth 8000 in
/-- **The event at a load of the offsets array**: a read of the eight bytes of an entry
`i ≤ N` of the array (never undefined behaviour: the address is a multiple of 8). -/
theorem ev_load (hpre : Pre P L mem0) (j : Fin 21)
    (h : RefAt P g (.load j) ⟨(Pos.load j).site, w, p, x⟩)
    (hat : (code L g).AtD ⟨(Pos.load j).site, w, p, x⟩ t)
    (hc : kernel.code[(Pos.load j).site.pc]? = some ins)
    (hf : Fires (Pos.load j).site.pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load j) e := by
  fin_cases j
  · exact load_ev (st_load_0 hpre h) (by load_acc 2264 0)
  · exact load_ev (st_load_1 hpre h) (by load_acc 2264 1)
  · exact load_ev (st_load_2 hpre h) (by load_acc 2247 0)
  · exact load_ev (st_load_3 hpre h) (by load_acc 2266 1)
  · exact load_ev (st_load_4 hpre h) (by load_acc 2266 2)
  · exact load_ev (st_load_5 hpre h) (by load_acc 2266 3)
  · exact load_ev (st_load_6 hpre h) (by load_acc 2266 4)
  · exact load_ev (st_load_7 hpre h) (by load_acc 2266 5)
  · exact load_ev (st_load_8 hpre h) (by load_acc 2266 6)
  · exact load_ev (st_load_9 hpre h) (by load_acc 2266 7)
  · exact load_ev (st_load_10 hpre h) (by load_acc 2266 8)
  · exact load_ev (st_load_11 hpre h) (by load_acc 2275 1)
  · exact load_ev (st_load_12 hpre h) (by load_acc 2275 0)
  · exact load_ev (st_load_13 hpre h) (by load_acc 2275 2)
  · exact load_ev (st_load_14 hpre h) (by load_acc 2275 3)
  · exact load_ev (st_load_15 hpre h) (by load_acc 2275 4)
  · exact load_ev (st_load_16 hpre h) (by load_acc 2286 0)
  · exact load_ev (st_load_17 hpre h) (by load_acc 2282 1)
  · exact load_ev (st_load_18 hpre h) (by load_acc 2282 0)
  · exact load_ev (st_load_19 hpre h) (by load_acc 2282 2)
  · exact load_ev (st_load_20 hpre h) (by load_acc 2288 1)

/-- **The event at every position of the phase**, in closed form (`Ev`); in particular it is
not undefined behaviour (`Ev.noUb`). -/
theorem ev_full (hpre : Pre P L mem0) (hg : g < L.threads) (pos : Pos)
    (h : RefAt P g pos ⟨pos.site, w, p, x⟩) (hat : (code L g).AtD ⟨pos.site, w, p, x⟩ t)
    (hc : kernel.code[pos.site.pc]? = some ins)
    (hf : Fires pos.site.pc (eventTmpl Assumptions.all L g t ins.op) e o) : Ev P L g pos e := by
  cases pos with
  | load j => exact ev_load hpre j h hat hc hf
  | _ => exact ev_at hpre hg _ h hat hc hf (fun hs => hs)

/-! ### Along the trace -/

/-- Every shuffle among the first `n` events of thread `g` returned a value whose word is the
thread's warp index. -/
@[expose]
def ShflBefore (X : Execution) (g n : Nat) : Prop :=
  ∀ {k pc b c : Nat} {md : ShflMode} {a v : Value} {ok : Bool}, k < n →
    X.get (g, k) = some ⟨pc, .shfl md a b c v ok⟩ → wordOf v = some (warp g)

theorem ShflWarp.before (hS : ShflWarp X g) (n : Nat) : ShflBefore X g n := fun _ he => hS he

/-- What the event `k` returned, when the shuffles before `n > k` are known. -/
theorem retEv_upto (hpre : Pre P L mem0) {K : Kernel}
    (hX : Consistent L K Assumptions.all mem0 X) {n k : Nat} (hS : ShflBefore X g n)
    (hk : k < n) (he : X.get (g, k) = some e) : RetEv P g e :=
  ⟨fun h => returned_elect hX (h ▸ he), fun h => hS hk (h ▸ he),
    fun hi hpc hl h => returned_offs hpre hX hi hpc hl (h ▸ he)⟩

/-- **The warp collectives of an event of a position**: a shuffle at a shuffle position (the
ledger counts it), an election at an election position. -/
theorem Ev.coll {pos : Pos} (h : Ev P L g pos e) :
    (if V5.Progress.isWarpColl e = true then 1 else 0) = (ledEv e).shfls + elOf pos := by
  rcases pos with j | j | j | j | j | j | _ | j | _ <;> simp only [Ev] at h
  · obtain ⟨inst, ld, rfl⟩ := h
    rfl
  · obtain ⟨v, ok, rfl⟩ := h
    rfl
  · subst h
    rfl
  · subst h
    rfl
  · subst h
    rfl
  · obtain ⟨i, hi, bs, hbs, rfl⟩ := h
    rfl
  · subst h
    rfl
  · subst h
    rfl
  · obtain ⟨ok, rfl⟩ := h
    rfl

section
variable (hpre : Pre P L mem0) (hC : ∀ g < L.threads, (code L g).Sound)
  (hX : Consistent L kernel Assumptions.all mem0 X) (hg : g < L.threads)
include hpre hC hX hg

omit hC hX in
/-- The step of `phase_inv` for the startup phase. -/
theorem inv_step (k : Nat) (e : Event) (s s' : D) (t : TState) (ins : Instr)
    (o : Option TState) (he : X.get (g, k) = some e) (hI : InvE P X g k s)
    (hat : (code L g).AtD s t) (hc : kernel.code[s.site.pc]? = some ins)
    (hf : Fires s.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hub : ∀ pc f, e ≠ ⟨pc, .ub f⟩) (hret : RetEv P g e)
    (hn : Thread.next L g s e = some (some s')) :
    InvE P X g (k + 1) s' ∨ OutE P X g (k + 1) s' := by
  obtain ⟨pos, hr, hl, hcl⟩ := hI
  obtain ⟨site, w, p, x⟩ := s
  obtain rfl : site = pos.site := hr.site
  have hled : ledOf ((X.tr g).take (k + 1)) = ledOf ((X.tr g).take k) + ledEv e := by
    simp only [ledOf, ledEv, Led.add_def, count_snoc _ he]
  have hcc := count_snoc V5.Progress.isWarpColl he
  have hco := (ev_full hpre hg pos hr hat hc hf).coll
  obtain ⟨-, d', hd, hstep⟩ := good_at hpre hg pos hr hat hc hf hret
  rw [hd] at hn
  obtain rfl := Option.some.inj (Option.some.inj hn)
  rcases hstep with ⟨pos', h1, h2, h3, -⟩ | ⟨h1, h2, h3, -⟩
  · refine .inl ⟨pos', h1, by rw [hled, hl, h2], ?_⟩
    have h4 : (led g pos').shfls = (led g pos).shfls + (ledEv e).shfls := by
      rw [h2]
      rfl
    rw [hcc, hcl, h4, h3]
    omega
  · refine .inr ⟨⟨h1, by rw [hled, hl, h2]⟩, ?_⟩
    have h4 : (ledExit g).shfls = (led g pos).shfls + (ledEv e).shfls := by
      rw [h2]
      rfl
    have h5 : (ledExit g).shfls = 3 := rfl
    rw [hcc, hcl, h3]
    omega

/-- **The counted events left at a state, at most**: a function of the state (the site's
instruction and, inside the scan's loop of eight, the loop's index register); `leftP` of
`Steps.lean` at the state's position (`leftOf_pos`). The exit state of the phase has 13. -/
@[expose]
def leftOf (P : Params) (g : Nat) (d : D) : Nat :=
  (400 - d.site.pc) + 100 * (if d.site.pc < 131 then seqOf P g - seqOf P g % 8
    else if d.site.pc ≤ 196 then seqOf P g - seqOf P g % 8 - (d.w 2097).toNat else 0)

omit hpre hC hX hg in
theorem leftOf_pos (pos : Pos) (w : Nat → BitVec 64) (p : Nat → Bool) (x : Nat → Value) :
    leftOf P g ⟨pos.site, w, p, x⟩ = leftP P g pos w := by
  rcases pos with j | j | j | j | j | j | _ | j | _ <;> (try fin_cases j) <;> rfl

omit hC hX in
/-- **Every step from a state of the phase lowers the measure by the event's count**: a
counted event (every event but a failed poll) lowers `leftOf` by at least one, a failed poll
does not raise it. -/
theorem left_step (k : Nat) (e : Event) (s s' : D) (t : TState) (ins : Instr)
    (o : Option TState) (hI : Inv P X g k s)
    (hat : (code L g).AtD s t) (hc : kernel.code[s.site.pc]? = some ins)
    (hf : Fires s.site.pc (eventTmpl Assumptions.all L g t ins.op) e o) (hret : RetEv P g e)
    (hn : Thread.next L g s e = some (some s')) :
    leftOf P g s' + (if e.counts = true then 1 else 0) ≤ leftOf P g s := by
  obtain ⟨pos, hr, -⟩ := hI
  obtain ⟨site, w, p, x⟩ := s
  obtain rfl : site = pos.site := hr.site
  obtain ⟨-, d', hd, hstep⟩ := good_at hpre hg pos hr hat hc hf hret
  rw [hd] at hn
  obtain rfl := Option.some.inj (Option.some.inj hn)
  rw [leftOf_pos]
  rcases hstep with ⟨pos', h1, -, -, h4⟩ | ⟨h1, -, -, h4⟩
  · obtain ⟨site', w', p', x'⟩ := d'
    obtain rfl : site' = pos'.site := h1.site
    rw [leftOf_pos]
    exact h4
  · have h13 : leftOf P g d' = 13 := by
      obtain ⟨site', w', p', x'⟩ := d'
      obtain rfl : site' = .fenceProxy 0 := h1.site
      rfl
    rw [h13]
    exact h4

omit hC hX hg in
/-- **The first state of a thread** is at the first election in the load warp and at the
first shuffle elsewhere, with the role flags of its class. -/
theorem st_init :
    ∃ pos, RefAt P g pos (init L g) ∧ led g pos = ⟨0, 0, 0, 0, 0, 0⟩ ∧ elects g pos = 0 := by
  have ht := tid_lt g
  have e1 := tidWord (g := g) hpre
  have e2 := offsetsWord hpre
  by_cases h1 : tid g < 128
  · refine ⟨.shfl 0, ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩, rfl, (by
          simp only [elects, finVal]
          have := w4_cases g
          omega)⟩ <;>
      file_simp [init, entry, e1, e2, warpWord, tid_lt128, tid_lt160, h1, decide_true,
        Arith32.sel, cmpLit, ↓reduceIte, AtPos, finVal, Flags, flagsOf, roleFlags, Pos.site,
        and_self]
  · by_cases h2 : tid g < 160
    · have hw : warp g = 4 := (warp_eq4_iff g).mpr ⟨by omega, h2⟩
      refine ⟨.elect 0, ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩, rfl, rfl⟩ <;>
        file_simp [init, entry, e1, e2, warpWord, tid_lt128, tid_lt160, h1, h2, decide_true,
          decide_false, Arith32.sel, cmpLit, ↓reduceIte, Bool.false_eq_true, AtPos, finVal,
          Pos.site, hw, and_self, true_and]
      rfl
    · refine ⟨.shfl 0, ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩, rfl, (by
          simp only [elects, finVal]
          have := w4_cases g
          omega)⟩ <;>
        file_simp [init, entry, e1, e2, warpWord, tid_lt128, tid_lt160, h1, h2, decide_true,
          decide_false, Arith32.sel, cmpLit, ↓reduceIte, Bool.false_eq_true, AtPos, finVal,
          Flags, flagsOf, roleFlags, Pos.site, and_self]

set_option maxRecDepth 8000 in
/-- **The invariant with the count of warp collectives, up to position `n`**: it needs the
shuffles' values only for the events before `n`. -/
theorem startup_invE_upto {n : Nat} (hS : ShflBefore X g n) {k : Nat} {s : D} (hkn : k ≤ n)
    (hk : k < (X.tr g).length) (hσ : Frame.stateAt (code L) X g k = some (some s)) :
    InvE P X g k s ∨ ∃ j ≤ k, ∃ s0, Frame.stateAt (code L) X g j = some (some s0) ∧
      OutE P X g j s0 := by
  have h0 : (0 ≤ n → InvE P X g 0 (init L g)) := fun _ => by
    obtain ⟨pos, h1, h2, h3⟩ := st_init (L := L) (g := g) hpre
    refine ⟨pos, h1, ?_, ?_⟩
    · rw [h2, List.take_zero]
      rfl
    · rw [h2, h3, List.take_zero]
      rfl
  have key := phase_inv (C := code L) hC hX (fun k s => k ≤ n → InvE P X g k s)
    (fun k s => k ≤ n ∧ OutE P X g k s) h0 (by
      intro k e s s' t ins o he _ hI hat hc hf hub hn
      by_cases hkn : k + 1 ≤ n
      · rcases inv_step hpre hg k e s s' t ins o he (hI (by omega)) hat hc hf hub
            (retEv_upto hpre hX hS (by omega) he) hn with h | h
        · exact .inl fun _ => h
        · exact .inr ⟨hkn, h⟩
      · exact .inl fun h => absurd h hkn) k s hk hσ
  rcases key with h | ⟨j, hj, s0, h1, -, h2⟩
  · exact .inl (h hkn)
  · exact .inr ⟨j, hj, s0, h1, h2⟩

/-- **The reference invariant of the startup phase, up to position `n`**: it needs the
shuffles' values only for the events before `n`. -/
theorem startup_inv_upto {n : Nat} (hS : ShflBefore X g n) {k : Nat} {s : D} (hkn : k ≤ n)
    (hk : k < (X.tr g).length) (hσ : Frame.stateAt (code L) X g k = some (some s)) :
    Inv P X g k s ∨ ∃ j ≤ k, ∃ s0, Frame.stateAt (code L) X g j = some (some s0) ∧
      Out P X g j s0 := by
  rcases startup_invE_upto hpre hC hX hg hS hkn hk hσ with h | ⟨j, hj, s0, h1, h2⟩
  · exact .inl h.inv
  · exact .inr ⟨j, hj, s0, h1, h2.1⟩

/-- **The reference invariant of the startup phase, given the shuffles' values**: before each
event of a launched thread, the state of its machine is at a position of the phase with the
position's register facts and ledger, or the thread has left the phase through its exit. -/
theorem startup_inv_of_shfl (hS : ShflWarp X g) {k : Nat} {s : D} (hk : k < (X.tr g).length)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) :
    Inv P X g k s ∨ ∃ j ≤ k, ∃ s0, Frame.stateAt (code L) X g j = some (some s0) ∧
      Out P X g j s0 :=
  startup_inv_upto hpre hC hX hg (hS.before k) le_rfl hk hσ

/-- **At a state of the phase the thread's event is not undefined behaviour and the machine's
successor is a state** (not a give-up, not dead), at every site of the phase. `hret` is what
the event returned (`retEv_upto`). -/
theorem startup_ok {k : Nat} {s : D} {e : Event} (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k s)
    (hret : RetEv P g e) :
    (∀ pc f, e ≠ ⟨pc, .ub f⟩) ∧ ∃ s', Thread.next L g s e = some (some s') := by
  obtain ⟨pos, hr, -⟩ := hI
  obtain ⟨site, w, p, x⟩ := s
  obtain rfl : site = pos.site := hr.site
  obtain ⟨t, ins, o, hat, -, hc, hf⟩ := Frame.fired_site hC hX he hσ
  obtain ⟨h1, d', h2, -⟩ := good_at hpre hg pos hr hat hc hf hret
  exact ⟨h1, d', h2⟩

/-- **The machine follows the thread through the startup phase**: at a state of the phase the
successor along the thread's event is not a give-up. -/
theorem startup_followed {k : Nat} {s : D} {e : Event} (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k s)
    (hret : RetEv P g e) : Thread.next L g s e ≠ some none := by
  obtain ⟨-, s', h⟩ := startup_ok hpre hC hX hg he hσ hI hret
  rw [h]
  intro h'
  cases h'

end

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Startup

end
end

section

public section

/-! # The shuffles of the startup phase return the warp index; the invariant without hypothesis

The invariant of the startup phase states the role of a thread, and the role is decided by what
the thread's three shuffles returned (instructions 48, 55 and 87: `shfl.sync.idx` of the warp
index from lane 0). `Trace.lean` takes this as a hypothesis (`ShflWarp X g`, or `ShflBefore X g
n` for the events before position `n`): a shuffle of thread `g` returned a value whose word is
the thread's warp index. This file proves it for the first three shuffles of every thread
(`shfl_first`), which is all the invariant needs, and so states the invariant with no
returned-value hypothesis and no premise left to the later phases:

    theorem startup_inv (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
        (hg : g < L.threads) (hk : k < (X.tr g).length)
        (hσ : Frame.stateAt (code L) X g k = some (some s)) : Inv P X g k s ∨ Left P L X g k

(The lemmas of this file take the soundness of the machine as the hypothesis `hC`, like
`Trace.lean`; `startup_inv` discharges it with `Thread.sound`, in the form `Ref.sounds`.)

**Proof of `shfl_first`**, by induction on the ordinal `n < 3` of a shuffle among the shuffles
of its thread (Core's `Execution.ShflK`), for all threads at once. Take the `n`-th shuffle of
thread `g`, at trace position `k`.

1. The shuffles of `g` before `k` have smaller ordinals, so the invariant holds up to `k`
   (`startup_inv_upto`) and the machine has followed the thread up to `k` (`followed_upto`: the
   machine's only give-up is at a load of the offsets array, excluded inside the phase by
   `startup_followed`). The thread has not left the phase: a thread that has left it has made
   three shuffles (the ledger of the exit, `Left.shfls`), and this one has made `n < 3`.
2. So the state before the shuffle is at a shuffle position (`shfl_shape`): the event is
   `shfl.sync.idx` of the word of the thread's warp index with lane operand 0 and clamp 31.
3. Core's rule for shuffles (`Consistent.shfl`) says the value received is the operand of the
   `n`-th shuffle of the source lane, which for these operands is lane 0 of the same warp
   (`shflSource_idx`), or that the source lane exited before its `n`-th shuffle. In the first
   case step 2 for the source thread gives the operand: the word of the warp index. The second
   case is impossible (`exit_shfls`): a thread that exits with fewer than three shuffles would
   be inside the phase at its exit, and no position of the phase fires an exit.

**Proof of `startup_inv`.** If at most three shuffles precede position `k`, every shuffle
before `k` is one of the first three and `startup_inv_upto` applies. Otherwise take the fourth
shuffle, at a position `m < k`: the invariant up to `m` says the thread is at a shuffle position
with three shuffles before it, which no position has, or has left the phase at or before `m`.

**What the later phases owe** is needed only for tracking (`Startup/Tracked.lean`), not here:
`Later P L X` says that a followed state of a thread that has left the startup phase (`Left`)
is at no site of the startup phase. Each later phase's invariant says at which sites its states
are, so the assembly discharges `Later` by a comparison of sites. `Later.notLoad`: such a state
is at none of the 21 loads of the offsets array (the machine's only give-up). With the fact
of `Ref/Kinds/Event.lean` "an event of kind shuffle is fired only at a shuffle site"
(`shfl_sites`), `Later.noShfl`: a thread that has left the phase makes no shuffle, and so
*every* shuffle returns the warp index (`Tracked.lean: shflWarp`; no theorem of the phase needs
this complete form). -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Startup
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence

noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}

/-! ### After the phase -/

/-- A thread that has left the phase has made its three shuffles. -/
theorem Left.shfls {k : Nat} (h : Left P L X g k) :
    3 ≤ ((X.tr g).take k).countP Execution.isShfl := by
  obtain ⟨j, hj, s0, -, -, hl⟩ := h
  have h3 : ((X.tr g).take j).countP Execution.isShfl = 3 := congrArg Led.shfls hl
  have := V5.Core.countP_take_mono Execution.isShfl (X.tr g) hj
  omega

/-- A thread that has left the phase has polled successfully. -/
theorem Left.polls {k : Nat} (h : Left P L X g k) : 1 ≤ ((X.tr g).take k).countP isOkPoll := by
  obtain ⟨j, hj, s0, -, -, hl⟩ := h
  have h1 : ((X.tr g).take j).countP isOkPoll = 1 := congrArg Led.polls hl
  have := V5.Core.countP_take_mono isOkPoll (X.tr g) hj
  omega

/-- No position of the phase has a successful poll before it. -/
theorem led_polls (g : Nat) (pos : Pos) : (led g pos).polls = 0 := by
  cases pos <;> simp only [led] <;> repeat' split
  all_goals rfl

/-- At most three shuffles precede a position. -/
theorem led_shfls_le (g : Nat) (pos : Pos) : (led g pos).shfls ≤ 3 := by
  cases pos <;> simp only [led] <;> repeat' split
  all_goals (first | exact Nat.le_refl 3 | (simp only; omega))

/-- Exactly `j` shuffles precede the `j`-th shuffle position. -/
theorem led_shfl (g : Nat) (j : Fin 3) : (led g (.shfl j)).shfls = j.val := by
  fin_cases j <;> rfl

/-- **A thread inside the phase has not left it.** -/
theorem Inv.not_left {k : Nat} {s : D} (h : Inv P X g k s) : ¬ Left P L X g k := by
  obtain ⟨pos, -, hl⟩ := h
  intro hleft
  have h1 := Left.polls hleft
  have h0 : ((X.tr g).take k).countP isOkPoll = (led g pos).polls := congrArg Led.polls hl
  rw [led_polls] at h0
  omega

/-- The indices of the 21 loads of the offsets array. -/
theorem offsetLoads_lt {j : Nat} (h : offsetLoads.contains j = true) : j < 21 := by
  simp only [offsetLoads, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false,
    decide_eq_true_eq] at h
  omega

/-- **After the phase a state is at none of the 21 loads of the offsets array** (the
machine's only give-up). -/
theorem Later.notLoad (h : Later P L X) (g k : Nat) (s : D) (j : Fin 178)
    (hg : g < L.threads) (hl : Left P L X g k)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hs : s.site = .load j) :
    offsetLoads.contains j.val = false := by
  by_contra hc
  have hj := offsetLoads_lt (by simpa using hc)
  exact h g k s hg hl hσ (.load ⟨j.val, hj⟩) (by rw [hs]; rfl)

/-- **After the phase a thread makes no shuffle**: a shuffle event is fired only at one of the
three shuffle sites (`Ref/Kinds/Event.lean: shfl_sites`), which are sites of the phase. -/
theorem Later.noShfl (h : Later P L X) (hpre : Pre P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) {k pc b c : Nat}
    {md : ShflMode} {a v : Value} {ok : Bool} {s : D} (hg : g < L.threads)
    (hl : Left P L X g k) (hσ : Frame.stateAt (code L) X g k = some (some s))
    (he : X.get (g, k) = some ⟨pc, .shfl md a b c v ok⟩) : False := by
  obtain ⟨j, hj⟩ := shfl_sites hpre hX g k s pc md a b c v ok hg hσ he
  exact h g k s hg hl hσ (.shfl j) hj

/-- The warp of lane 0 of a thread's warp is the thread's. -/
theorem warp_lane0 (g : Nat) : warp (g - lane g) = warp g := by
  unfold warp lane
  omega

section
variable (hpre : Pre P L mem0) (hC : ∀ g < L.threads, (code L g).Sound)
  (hX : Consistent L kernel Assumptions.all mem0 X)
include hpre hC hX

/-! ### The machine follows a thread through its first three shuffles -/

/-- **Prefix tracking**: when the shuffles of thread `g` before `n` returned the warp index and
fewer than three shuffles precede `n`, the machine has not given up at any position up to
`n`. -/
theorem followed_upto (hg : g < L.threads) {n : Nat} (hS : ShflBefore X g n)
    (h3 : ((X.tr g).take n).countP Execution.isShfl < 3) :
    ∀ k, k ≤ n → k ≤ (X.tr g).length → Frame.stateAt (code L) X g k ≠ some none := by
  intro k
  induction k with
  | zero => intro _ _; rw [Frame.stateAt_zero]; simp
  | succ k ih =>
    intro hkn hk
    obtain ⟨e, he⟩ : ∃ e, (X.tr g)[k]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    rw [Frame.stateAt_succ he]
    cases hs : Frame.stateAt (code L) X g k with
    | none => intro h; cases h
    | some σ =>
      cases σ with
      | none => exact absurd hs (ih (by omega) (by omega))
      | some d =>
        simp only [Option.bind_some]
        intro hn
        obtain ⟨j, hsite, hj, a, bs, v, hkind, -, -⟩ := next_giveUp L g d e hn
        rcases startup_inv_upto hpre hC hX hg hS (by omega) (by omega) hs with hI | hleft
        · exact startup_followed hpre hC hX hg he hs hI (retEv_upto hpre hX hS (by omega) he) hn
        · have h1 := Left.shfls hleft
          have h2 := V5.Core.countP_take_mono Execution.isShfl (X.tr g) (show k ≤ n by omega)
          omega

/-- **The state before one of the first events of a thread**: an event that is not undefined
behaviour, with fewer than three shuffles before it, all of which returned the warp index, is
fired at a state of the startup phase. -/
theorem inv_upto (hg : g < L.threads) {k : Nat} {e : Event} (hS : ShflBefore X g k)
    (h3 : ((X.tr g).take k).countP Execution.isShfl < 3) (he : X.get (g, k) = some e)
    (hub : ∀ pc f, e ≠ ⟨pc, .ub f⟩) :
    ∃ s, Frame.stateAt (code L) X g k = some (some s) ∧ Inv P X g k s := by
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨s, hσ⟩ : ∃ s, Frame.stateAt (code L) X g k = some (some s) := by
    rcases Frame.fired hC hX he with ⟨σ, o, hσ, -⟩ | ⟨-, pc, f, rfl⟩
    · cases σ with
      | none => exact absurd hσ (followed_upto hpre hC hX hg hS h3 k le_rfl (by omega))
      | some d => exact ⟨d, hσ⟩
    · exact absurd rfl (hub pc f)
  rcases startup_inv_upto hpre hC hX hg hS le_rfl hk hσ with hI | hleft
  · exact ⟨s, hσ, hI⟩
  · have := Left.shfls hleft
    omega

/-- **The shape of one of the first three shuffles**, when the shuffles before it are known:
`shfl.sync.idx` of the word of the thread's warp index from lane 0. -/
theorem shfl_shape (hg : g < L.threads) {k pc b c : Nat} {md : ShflMode} {a v : Value}
    {ok : Bool} (hS : ShflBefore X g k)
    (h3 : ((X.tr g).take k).countP Execution.isShfl < 3)
    (he : X.get (g, k) = some ⟨pc, .shfl md a b c v ok⟩) :
    md = .idx ∧ a = .bits 32 (W (warp g)) ∧ b = 0 ∧ c = 31 := by
  obtain ⟨s, hσ, pos, hr, hl⟩ := inv_upto hpre hC hX hg hS h3 he (fun _ _ h => by cases h)
  obtain ⟨site, w, p, x⟩ := s
  obtain rfl : site = pos.site := hr.site
  obtain ⟨t, ins, o, hat, -, hc, hf⟩ := Frame.fired_site hC hX he hσ
  have hev := ev_full hpre hg pos hr hat hc hf
  rcases pos with j | j | j | j | j | j | _ | j | _ <;>
    simp only [Ev, Event.mk.injEq, reduceCtorEq, and_false, exists_false, exists_const,
      false_and] at hev
  obtain ⟨v', ok', -, hkd⟩ := hev
  cases hkd
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **A thread that exits has made three shuffles**, when the shuffles before the exit are
known: no position of the startup phase fires an exit. -/
theorem exit_shfls (hg : g < L.threads) {k pc : Nat} (hS : ShflBefore X g k)
    (he : X.get (g, k) = some ⟨pc, .exit⟩) :
    3 ≤ ((X.tr g).take k).countP Execution.isShfl := by
  by_contra h3
  obtain ⟨s, hσ, pos, hr, hl⟩ :=
    inv_upto hpre hC hX hg hS (by omega) he (fun _ _ h => by cases h)
  obtain ⟨site, w, p, x⟩ := s
  obtain rfl : site = pos.site := hr.site
  obtain ⟨t, ins, o, hat, -, hc, hf⟩ := Frame.fired_site hC hX he hσ
  have hev := ev_full hpre hg pos hr hat hc hf
  rcases pos with j | j | j | j | j | j | _ | j | _ <;>
    simp only [Ev, Event.mk.injEq, reduceCtorEq, and_false, exists_false, exists_const,
      false_and] at hev

/-! ### The induction on the ordinal of a shuffle -/

/-- **The `n`-th shuffle of every launched thread returned the thread's warp index**, for
`n < 3`. -/
theorem shflWarp_ord (n : Nat) (hn3 : n < 3) :
    ∀ g < L.threads, ∀ {k pc b c : Nat} {md : ShflMode} {a v : Value} {ok : Bool},
      X.get (g, k) = some ⟨pc, .shfl md a b c v ok⟩ →
      ((X.tr g).take k).countP Execution.isShfl = n → wordOf v = some (warp g) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    -- the shuffles of a thread before a position with at most `n` shuffles are known
    have before : ∀ h < L.threads, ∀ k,
        ((X.tr h).take k).countP Execution.isShfl ≤ n → ShflBefore X h k := by
      intro h hh k hle k' pc b c md a v ok hk' he'
      have h1 := count_snoc Execution.isShfl he'
      have h2 := V5.Core.countP_take_mono Execution.isShfl (X.tr h) (show k' + 1 ≤ k by omega)
      simp only [Execution.isShfl, ↓reduceIte] at h1
      exact ih _ (by omega) (by omega) h hh he' rfl
    intro g hg k pc b c md a v ok he hn
    have hSg : ShflBefore X g k := before g hg k (by omega)
    obtain ⟨rfl, rfl, rfl, rfl⟩ := shfl_shape hpre hC hX hg hSg (by omega) he
    have hsrc : g - laneOf L g + (shflSource .idx (laneOf L g) 0 31).1 = g - lane g := by
      have hzero : shflSource .idx (laneOf L g) 0 31 = (0, true) := by
        simp [shflSource]
      rw [hzero, laneOf_eq hpre]
      exact Nat.add_zero _
    obtain ⟨-, ⟨j, pc', b', c', r', o', hj, hv⟩ | hexit⟩ :=
      hX.shfl g k n pc .idx _ 0 31 v ok he ⟨⟨_, _, _, _, _, _, _, he⟩, hn⟩
    · rw [hsrc] at hj hv
      have hlt : g - lane g < L.threads := by omega
      have hSs : ShflBefore X (g - lane g) j := before _ hlt j (by rw [hj.2])
      obtain ⟨-, rfl, -⟩ := shfl_shape hpre hC hX hlt hSs (by rw [hj.2]; exact hn3) hv
      rw [warp_lane0, wordOf_bits]
      have := warp_lt g
      simp only [W, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega)]
    · rw [hsrc] at hexit
      obtain ⟨k', pc', hex, hle⟩ := hexit
      have hlt : g - lane g < L.threads := by omega
      have hSx : ShflBefore X (g - lane g) k' := before _ hlt k' hle
      have := exit_shfls hpre hC hX hlt hSx hex
      omega

/-- **The first three shuffles of every launched thread returned its warp index**: the
shuffles before a position that at most three shuffles precede. -/
theorem shfl_first (hg : g < L.threads) {k : Nat}
    (h : ((X.tr g).take k).countP Execution.isShfl ≤ 3) : ShflBefore X g k := by
  intro k' pc b c md a v ok hk' he'
  have h1 := count_snoc Execution.isShfl he'
  have h2 := V5.Core.countP_take_mono Execution.isShfl (X.tr g) (show k' + 1 ≤ k by omega)
  simp only [Execution.isShfl, ↓reduceIte] at h1
  exact shflWarp_ord hpre hC hX _ (by omega) g hg he' rfl

/-- The invariant of the startup phase, with the soundness of the machine as a hypothesis. -/
theorem startup_inv_sound (hg : g < L.threads) {k : Nat} {s : D} (hk : k < (X.tr g).length)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) : Inv P X g k s ∨ Left P L X g k := by
  by_cases h3 : ((X.tr g).take k).countP Execution.isShfl ≤ 3
  · exact startup_inv_upto hpre hC hX hg (shfl_first hpre hC hX hg h3) le_rfl hk hσ
  · -- the fourth shuffle, at `m < k`: the thread has left the phase before it
    obtain ⟨m, hm, e, he, hsh, hcnt⟩ :=
      exists_nth Execution.isShfl (X.tr g) (n := 3) (k := k) (by omega)
    obtain ⟨sm, hσm⟩ := followed_of_le hσ (show m ≤ k by omega)
    have hSm : ShflBefore X g m := shfl_first hpre hC hX hg (by omega)
    rcases startup_inv_upto hpre hC hX hg hSm le_rfl (by omega) hσm with ⟨pos, hr, hl⟩ | hleft
    · exfalso
      obtain ⟨site, w, p, x⟩ := sm
      obtain rfl : site = pos.site := hr.site
      obtain ⟨t, ins, o, hat, -, hc, hf⟩ := Frame.fired_site hC hX he hσm
      obtain ⟨pc, md, a, b, c, v, ok, rfl⟩ :
          ∃ pc md a b c v ok, e = ⟨pc, .shfl md a b c v ok⟩ := by
        obtain ⟨pc, kd⟩ := e
        cases kd <;> first | exact ⟨_, _, _, _, _, _, _, rfl⟩ | cases hsh
      have hev := ev_full hpre hg pos hr hat hc hf
      have hn : ((X.tr g).take m).countP Execution.isShfl = (led g pos).shfls :=
        congrArg Led.shfls hl
      rcases pos with j | j | j | j | j | j | _ | j | _ <;>
        simp only [Ev, Event.mk.injEq, reduceCtorEq, and_false, exists_false, exists_const,
          false_and] at hev
      rw [led_shfl] at hn
      omega
    · exact .inr (Left.mono hleft (by omega))

/-- The invariant with the count of warp collectives (`InvE`), with the soundness of the
machine as a hypothesis: the proof of `startup_inv_sound` on `startup_invE_upto`. -/
theorem startup_invE_sound (hg : g < L.threads) {k : Nat} {s : D} (hk : k < (X.tr g).length)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) : InvE P X g k s ∨ LeftE P L X g k := by
  by_cases h3 : ((X.tr g).take k).countP Execution.isShfl ≤ 3
  · exact startup_invE_upto hpre hC hX hg (shfl_first hpre hC hX hg h3) le_rfl hk hσ
  · -- the fourth shuffle, at `m < k`: the thread has left the phase before it
    obtain ⟨m, hm, e, he, hsh, hcnt⟩ :=
      exists_nth Execution.isShfl (X.tr g) (n := 3) (k := k) (by omega)
    obtain ⟨sm, hσm⟩ := followed_of_le hσ (show m ≤ k by omega)
    have hSm : ShflBefore X g m := shfl_first hpre hC hX hg (by omega)
    rcases startup_invE_upto hpre hC hX hg hSm le_rfl (by omega) hσm with
      ⟨pos, hr, hl, -⟩ | ⟨j, hj, s0, h1, h2⟩
    · exfalso
      obtain ⟨site, w, p, x⟩ := sm
      obtain rfl : site = pos.site := hr.site
      obtain ⟨t, ins, o, hat, -, hc, hf⟩ := Frame.fired_site hC hX he hσm
      obtain ⟨pc, md, a, b, c, v, ok, rfl⟩ :
          ∃ pc md a b c v ok, e = ⟨pc, .shfl md a b c v ok⟩ := by
        obtain ⟨pc, kd⟩ := e
        cases kd <;> first | exact ⟨_, _, _, _, _, _, _, rfl⟩ | cases hsh
      have hev := ev_full hpre hg pos hr hat hc hf
      have hn : ((X.tr g).take m).countP Execution.isShfl = (led g pos).shfls :=
        congrArg Led.shfls hl
      rcases pos with j | j | j | j | j | j | _ | j | _ <;>
        simp only [Ev, Event.mk.injEq, reduceCtorEq, and_false, exists_false, exists_const,
          false_and] at hev
      rw [led_shfl] at hn
      omega
    · exact .inr ⟨j, by omega, s0, h1, h2⟩

end

/-- **The reference invariant of the startup phase**: before each event of a launched thread,
the state of its machine is at a position of the phase with the position's register facts and
ledger (`Inv`), or the thread has left the phase through its exit (`Left`). The hypotheses are
the precondition and consistency; nothing is assumed about returned values or about the later
phases. -/
theorem startup_inv (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (hg : g < L.threads) {k : Nat} {s : D} (hk : k < (X.tr g).length)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) : Inv P X g k s ∨ Left P L X g k :=
  startup_inv_sound hpre (sounds hpre) hX hg hk hσ

/-- **The reference invariant with the count of warp collectives**: `startup_inv` with, on
both sides, the number of the thread's shuffles and elections before the position (`InvE`,
`OutE`): what the progress contract's field `coll` reads. -/
theorem startup_invE (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (hg : g < L.threads) {k : Nat} {s : D} (hk : k < (X.tr g).length)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) :
    InvE P X g k s ∨ LeftE P L X g k :=
  startup_invE_sound hpre (sounds hpre) hX hg hk hσ

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Startup

end
end

section

public section

/-! # Exports of the startup phase: facts about the events of a consistent execution

What the layers above read off the reference invariant of the startup phase (instructions 0 to
387). Every theorem is about one event `X.get (g, k) = some e` of a launched thread whose
machine state before it is `s` (`Frame.stateAt (code L) X g k = some (some s)`), under the
hypotheses of `startup_inv` (the precondition and consistency), and has
two alternatives: the closed form, or `Left P L X g k`: the thread left the startup phase at or
before position `k` (then the event belongs to a later phase, whose exports describe it).

* `event_at`: the event is the closed-form event `Ev` of a position whose register facts and
  ledger hold; it is not undefined behaviour (`noUb_startup`).
* `mbInit_startup`: an `mbarrier.init` event initializes the barrier at shared offset
  `initOff j` of the thread's own block with the count `initCnt j`; the thread is thread 0 of
  its block for the ten pipeline barriers and thread 128 for the state barrier; it has
  performed 0, 1 or 2 `bar.sync 0` (pipeline barriers of the load ring, of the store ring, the
  state barrier) and `j` initializations (0 for the state barrier) before.
* `bar_startup`: a barrier event is `bar.sync 0`, the `j`-th of the thread, at instruction
  85, 110 or 379.
* `arrive_startup`: an arrival is thread 128's first, on the state barrier, expecting 65536
  bytes with count 1, after two `bar.sync 0`.
* `issue_startup`: a tensor load issue is thread 128's `j`-th (`j < 16`), the copy
  `stateSpec P L g j` through the map of the initial state (parameter object 8), after the
  arrival and two `bar.sync 0`.
* `read_startup`: a read is of the eight bytes of an entry `i ≤ N` of the offsets array.
* `wait_startup`: a poll is of the state barrier of the thread's block with parity 0,
  acquiring, after three `bar.sync 0` and no successful poll.
* `scan_head`: the closed form of the registers the scan loop carries, at its head.
* `left_exit`: what holds when the thread has left the phase (the exit state).

Roles (which thread can be where) are the `tid g = …` and `warp g = …` conjuncts; they rest on
what the shuffles return (`Shfl.lean`) and on the assumption `electZero`. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Startup
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence

noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}

/-- The thread that initializes a barrier: thread 0 of its block for the ten pipeline
barriers, thread 128 for the state barrier. -/
theorem init_owner (j : Fin 11) {d : D} (h : AtPos P g (.init j) d) :
    tid g = if j.val < 10 then 0 else 128 := by
  fin_cases j <;> simp only [AtPos, finVal] at h <;> simp [h]

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
  (hg : g < L.threads)
include hpre hX hg

/-- **An event at a state of the phase is the closed-form event of its position.** -/
theorem event_at {k : Nat} {s : D} {e : Event} (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) :
    (∃ pos, RefAt P g pos s ∧ ledOf ((X.tr g).take k) = led g pos ∧ Ev P L g pos e) ∨
      Left P L X g k := by
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  rcases startup_inv hpre hX hg hk hσ with ⟨pos, hr, hl⟩ | h
  · obtain ⟨site, w, p, x⟩ := s
    obtain rfl : site = pos.site := hr.site
    obtain ⟨t, ins, o, hat, -, hc, hf⟩ := Frame.fired_site (sounds hpre) hX he hσ
    exact .inl ⟨pos, hr, hl, ev_full hpre hg pos hr hat hc hf⟩
  · exact .inr h

/-- **No event of the phase is undefined behaviour.** -/
theorem noUb_startup {k pc : Nat} {f : Fault} {s : D} (he : X.get (g, k) = some ⟨pc, .ub f⟩)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) : Left P L X g k := by
  rcases event_at hpre hX hg he hσ with ⟨pos, -, -, hev⟩ | h
  · exact absurd rfl (hev.noUb pc f)
  · exact h

/-- **Every `mbarrier.init` of the phase.** -/
theorem mbInit_startup {k pc n : Nat} {m : Loc} {s : D}
    (he : X.get (g, k) = some ⟨pc, .mbInit m n⟩)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) :
    (∃ j : Fin 11, pc = (Site.mbarInit j).pc ∧
        m = ⟨.shared, g / L.block, P.sharedBase + initOff j.val⟩ ∧ n = initCnt j.val ∧
        tid g = (if j.val < 10 then 0 else 128) ∧
        ledOf ((X.tr g).take k) = led g (.init j)) ∨ Left P L X g k := by
  rcases event_at hpre hX hg he hσ with ⟨pos, hr, hl, hev⟩ | h
  · refine .inl ?_
    rcases pos with j | j | j | j | j | j | _ | j | _ <;>
      simp only [Ev, Event.mk.injEq, reduceCtorEq, and_false, exists_false, exists_const,
        false_and] at hev
    obtain ⟨rfl, hk⟩ := hev
    cases hk
    exact ⟨j, rfl, rfl, rfl, init_owner j hr.pos, hl⟩
  · exact .inr h

/-- **Every barrier event of the phase** is `bar.sync 0`, at the position of its ordinal. -/
theorem bar_startup {k pc id : Nat} {cnt : Option Nat} {mode : BarMode} {s : D}
    (he : X.get (g, k) = some ⟨pc, .bar id cnt mode⟩)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) :
    (id = 0 ∧ cnt = none ∧ mode = .sync ∧ ∃ j : Fin 3, pc = (Pos.bar j).site.pc ∧
        (ledOf ((X.tr g).take k)).bars = j.val) ∨ Left P L X g k := by
  rcases event_at hpre hX hg he hσ with ⟨pos, hr, hl, hev⟩ | h
  · refine .inl ?_
    rcases pos with j | j | j | j | j | j | _ | j | _ <;>
      simp only [Ev, Event.mk.injEq, reduceCtorEq, and_false, exists_false, exists_const,
        false_and] at hev
    obtain ⟨rfl, hk⟩ := hev
    cases hk
    refine ⟨rfl, rfl, rfl, j, rfl, ?_⟩
    rw [hl]
    fin_cases j <;> simp [led]
  · exact .inr h

/-- **The arrival on the state barrier**: thread 128's first, expecting 65536 bytes. -/
theorem arrive_startup {k pc tx c : Nat} {m : Loc} {rel : Bool} {sc : MbarScope} {s : D}
    (he : X.get (g, k) = some ⟨pc, .arrive m tx c rel sc⟩)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) :
    (pc = 327 ∧ m = ⟨.shared, g / L.block, P.sharedBase + 98384⟩ ∧ tx = 65536 ∧ c = 1 ∧
        rel = true ∧ sc = .cta ∧ tid g = 128 ∧
        ledOf ((X.tr g).take k) = ⟨2, 1, 0, 0, 0, 3⟩) ∨ Left P L X g k := by
  rcases event_at hpre hX hg he hσ with ⟨pos, hr, hl, hev⟩ | h
  · refine .inl ?_
    rcases pos with j | j | j | j | j | j | _ | j | _ <;>
      simp only [Ev, Event.mk.injEq, reduceCtorEq, and_false, exists_false, exists_const,
        false_and] at hev
    obtain ⟨rfl, hk⟩ := hev
    cases hk
    have ht : tid g = 128 := by
      have := hr.pos
      simp only [AtPos] at this
      exact this.2.2.2.2.1
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, ht, hl⟩
  · exact .inr h

/-- **The sixteen loads of the initial state**: thread 128's; the `j`-th has `j`
predecessors and is the copy `stateSpec P L g j` through the map of parameter object 8. -/
theorem issue_startup {k pc a : Nat} {sp : TensorCopy.Spec} {s : D}
    (he : X.get (g, k) = some ⟨pc, .tensorIssue a sp⟩)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) :
    (∃ j : Fin 16, pc = (Pos.copy j).site.pc ∧ a = P.objectBase 8 ∧
        sp = stateSpec P L g j.val ∧ tid g = 128 ∧
        ledOf ((X.tr g).take k) = ⟨2, 1, 1, j.val, 0, 3⟩) ∨ Left P L X g k := by
  rcases event_at hpre hX hg he hσ with ⟨pos, hr, hl, hev⟩ | h
  · refine .inl ?_
    rcases pos with j | j | j | j | j | j | _ | j | _ <;>
      simp only [Ev, Event.mk.injEq, reduceCtorEq, and_false, exists_false, exists_const,
        false_and] at hev
    obtain ⟨rfl, hk⟩ := hev
    cases hk
    have ht : tid g = 128 := by
      have := hr.pos
      simp only [AtPos] at this
      exact this.2.2.2.1
    exact ⟨j, rfl, rfl, rfl, ht, hl⟩
  · exact .inr h

/-- **The reads of the phase** are the 21 loads of the offsets array: eight bytes of an entry
`i ≤ N`, at one of the load instructions of the assumption `inputReadOnly`. -/
theorem read_startup {k pc : Nat} {a : Acc} {bs : List (Option Byte)} {s : D}
    (he : X.get (g, k) = some ⟨pc, .rd a bs⟩)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) :
    (∃ i ≤ P.sequences, a = { loc := P.offsetLoc i, size := 8 } ∧ bs.length = 8 ∧
        Assumptions.inputReadSites.contains pc = true) ∨ Left P L X g k := by
  rcases event_at hpre hX hg he hσ with ⟨pos, hr, hl, hev⟩ | h
  · refine .inl ?_
    rcases pos with j | j | j | j | j | j | _ | j | _ <;>
      simp only [Ev, Event.mk.injEq, reduceCtorEq, and_false, exists_false, exists_const,
        false_and] at hev
    obtain ⟨i, hi, bs', hl', rfl, hk⟩ := hev
    cases hk
    exact ⟨i, hi, rfl, hl', load_site j⟩
  · exact .inr h

/-- **The poll of the state barrier**: of the thread's own block, parity 0, acquiring, after
three `bar.sync 0` and before any successful poll. -/
theorem wait_startup {k pc q : Nat} {m : Loc} {ok acq : Bool} {sc : MbarScope} {s : D}
    (he : X.get (g, k) = some ⟨pc, .wait m q ok acq sc⟩)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) :
    (pc = 384 ∧ m = ⟨.shared, g / L.block, P.sharedBase + 98384⟩ ∧ q = 0 ∧ acq = true ∧
        sc = .cta ∧ (ledOf ((X.tr g).take k)).bars = 3 ∧
        (ledOf ((X.tr g).take k)).polls = 0) ∨ Left P L X g k := by
  rcases event_at hpre hX hg he hσ with ⟨pos, hr, hl, hev⟩ | h
  · refine .inl ?_
    rcases pos with j | j | j | j | j | j | _ | j | _ <;>
      simp only [Ev, Event.mk.injEq, reduceCtorEq, and_false, exists_false, exists_const,
        false_and] at hev
    obtain ⟨ok', rfl, hk⟩ := hev
    cases hk
    exact ⟨rfl, rfl, rfl, rfl, rfl, by rw [hl]; rfl, by rw [hl]; rfl⟩
  · exact .inr h

/-- **The loop head of the scan** (instruction 129, at the load of instruction 131): with `i`
the sequence index the loop has reached, the carried registers are `%r1791 = %r1792 = i`,
`%r1793` = the number of tiles of the sequences before `i`, `%rd1166` = entry `i` of the
offsets array, and the pointer `%rd20 = cu_seqlens + 8 i`. -/
theorem scan_head {k : Nat} {s : D} (hk : k < (X.tr g).length)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hs : s.site = .load 3) :
    (∃ i, i % 8 = 0 ∧ i + 8 ≤ seqOf P g ∧ s.w 2097 = W i ∧ s.w 2098 = W i ∧
        s.w 2099 = W (firstTile P.length i) ∧ s.w 3412 = W (firstToken P.length i) ∧
        s.w 2266 = W (P.offsetsBase + 8 * i)) ∨ Left P L X g k := by
  rcases startup_inv hpre hX hg hk hσ with ⟨pos, hr, hl⟩ | h
  · refine .inl ?_
    have hsite := hr.site
    rw [hs] at hsite
    rcases pos with j | j | j | j | j | j | _ | j | _ <;> simp only [Pos.site] at hsite <;>
      try cases hsite
    have hj : j = 3 := Fin.ext (by
      have := congrArg Fin.val (Site.load.inj hsite)
      simpa using this.symm)
    subst hj
    have h := hr.pos
    simp only [AtPos, finVal, Loop8] at h
    obtain ⟨-, -, -, -, i, ⟨h1, h2, -, -, h3, h4⟩, h5, h6, h7⟩ := h
    exact ⟨i, h1, h2, h3, h5, h6, h7, h4⟩
  · exact .inr h

end

/-- **After the phase**: the exit state and its ledger held at an earlier position. -/
theorem left_exit {k : Nat} (h : Left P L X g k) :
    ∃ j ≤ k, ∃ s0, Frame.stateAt (code L) X g j = some (some s0) ∧ Exit P g s0 ∧
      ledOf ((X.tr g).take j) = ledExit g :=
  let ⟨j, hj, s0, h1, h2, h3⟩ := h
  ⟨j, hj, s0, h1, h2, h3⟩

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Startup

end
end

section

public section

/-! # Tracking: the machine follows every thread

The generated machine gives up (`next d e = some none`) only at one of the 21 loads of the
offsets array, when the bytes read rebuild to a value that is not a 64-bit integer
(`Thread.next_giveUp`). All 21 loads are in the startup phase, and at a state of that phase the
reference invariant places the read inside the array, where the assumption `inputReadOnly` and
`Pre.offsets` make it return a 64-bit integer (`startup_followed`). So every launched thread is
followed (`Frame.Tracked`), given one fact about the later phases, `Later P L X`
(`Startup/Shfl.lean`): a followed state of a thread that has left the startup phase is at no
site of the startup phase, in particular at none of these loads (`Later.notLoad`). Each later
phase's invariant says at which sites its states are.

Soundness of the machine (`Thread.sound`) and consistency are used; tracking is the conclusion,
not a hypothesis.

`shflWarp`: with tracking and the fact that a shuffle event is fired only at a shuffle site
(`Ref/Kinds/Event.lean: shfl_sites`), every shuffle of every launched thread returned a value
whose word is the thread's warp index: the complete form of the hypothesis `ShflWarp` of
`Trace.lean`. No theorem of the phase needs it (the invariant uses only the first three
shuffles, `Shfl.lean: shfl_first`); it is stated for the record. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Startup
open PTX PTX.Proof PTX.PCC
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref

noncomputable section
set_option linter.unusedSimpArgs false

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **Every launched thread is followed by its machine.** -/
theorem tracked (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (hlater : Later P L X) : Frame.Tracked (code L) X := by
  have hC := sounds hpre
  refine Frame.tracked_of fun g k d e hg he hσ hn => ?_
  obtain ⟨j, hsite, hj, a, bs, v, hk, -, -⟩ := next_giveUp L g d e hn
  have hklt : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  rcases startup_inv hpre hX hg hklt hσ with hI | hleft
  · have h3 : ((X.tr g).take (k + 1)).countP Execution.isShfl ≤ 3 := by
      obtain ⟨pos, -, hl⟩ := hI
      have h1 : ((X.tr g).take k).countP Execution.isShfl = (led g pos).shfls :=
        congrArg Led.shfls hl
      have h2 := count_snoc Execution.isShfl he
      have h4 := led_shfls_le g pos
      have h5 : Execution.isShfl e = false := by
        obtain ⟨pc, kd⟩ := e
        simp only at hk
        subst hk
        rfl
      simp only [h5, Bool.false_eq_true, ↓reduceIte] at h2
      omega
    exact startup_followed hpre hC hX hg he hσ hI
      (retEv_upto hpre hX (shfl_first hpre hC hX hg h3) (Nat.lt_succ_self k) he) hn
  · rw [hlater.notLoad g k d j hg hleft hσ hsite] at hj
    cases hj

/-- **Every shuffle of a launched thread returned a value whose word is the thread's warp
index.** `hlater` is what the later phases owe (their sites are not startup sites). -/
theorem shflWarp (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (hlater : Later P L X) : ∀ g < L.threads, ShflWarp X g := by
  have hC := sounds hpre
  intro g hg k pc b c md a v ok he
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨s, hσ⟩ := Frame.event_state hC hX (tracked hpre hX hlater) he
    (fun _ _ h => by cases h)
  rcases startup_inv hpre hX hg hk hσ with ⟨pos, hr, hl⟩ | hleft
  · have h1 : ((X.tr g).take k).countP Execution.isShfl = (led g pos).shfls :=
      congrArg Led.shfls hl
    have h2 := count_snoc Execution.isShfl he
    simp only [Execution.isShfl, ↓reduceIte] at h2
    have h3 : (led g pos).shfls < 3 := by
      obtain ⟨site, w, p, x⟩ := s
      obtain rfl : site = pos.site := hr.site
      obtain ⟨t, ins, o, hat, -, hc, hf⟩ := Frame.fired_site hC hX he hσ
      have hev := ev_full hpre hg pos hr hat hc hf
      rcases pos with j | j | j | j | j | j | _ | j | _ <;>
        simp only [Ev, Event.mk.injEq, reduceCtorEq, and_false, exists_false, exists_const,
          false_and] at hev
      rw [led_shfl]
      exact j.isLt
    exact shfl_first hpre hC hX hg (k := k + 1) (by omega) (Nat.lt_succ_self k) he
  · exact (hlater.noShfl hpre hX hg hleft hσ he).elim

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Startup

end

public section

/-! # The startup exports in the vocabulary of the protocol layer

The protocol layer (`Proof/Protocol/`) names the eleven mbarriers of a thread block (`Bar`),
their locations, counts, owners and the `bar.sync 0` that publishes each (`Bar.loc`,
`Bar.count`, `Bar.owner`, `Bar.gen`), and counts barrier events with `bar0Before`. This file
restates exports of `Startup/Exports.lean` in that vocabulary, for the events of the startup
phase: each theorem is the statement of one field of a contract structure of the protocol layer
for an event fired at a followed state, with the second alternative `Left P L X g k` ("the
thread has left the startup phase": the event belongs to a later phase, whose share covers it).

Fields of `Protocol.InitFacts`:

* `init_ev_startup`: `init_ev` (all eleven initializations are in the phase). `barOf j` is the
  barrier that the `j`-th `mbarrier.init` site initializes, `siteOf b` the site of barrier `b`.
* `init_once_startup`: `init_once` (two initializations of one location are at one position).
* `init_done_startup`: `init_done` (at the `bar.sync 0` that publishes a barrier, its owner has
  initialized it: `init_before` finds the earlier event from the ledger's count).
* `use_ev_startup`: `use_ev` (the arrival and the 16 loads are the load leader's, after its
  initialization of the state barrier; the poll is after three `bar.sync 0`).

`Protocol.BarFacts`: `bar_ev_startup` (`shape` and `bar0_pc`).

`Protocol.StateFacts`: `state_arrive_startup` (`arrive`), `state_issue_startup` (`issue`:
4096 bytes, fewer than 16 predecessors), `state_poll_startup` (`poll`). The counts by object
(`arrivals m`, `okPolls m`, `issuesTo m`) are read off the ledger's counts by kind
(`arrivals_zero`, `okPolls_zero`, `issues_state`).

`Protocol.LifeFacts`: `state_polled_startup` (`state_polled`; no alternative: a thread that
exits has left the phase, and `Left.statePolled` says that a thread that has left the phase has
polled the state barrier of its block successfully; the later phases can use that lemma for
the same conjunct of `UnionFacts.thread` and `UnionFacts.store`).

`Protocol.UnionFacts`: `union_load_startup` (`load`, class `init`): a load of the phase that
writes a byte of the union region completes on the state barrier, and with `q` earlier loads
on that barrier it writes block `q`; `stateBlock P l` is the owner function for these bytes
(`Owners.block`): the index of the 4096-byte block of the state buffer that holds byte `l`.

`state_issue_spec`: the load with `q` earlier loads on the state barrier is the copy
`stateSpec P L g q` (for the layer that derives the content of the state buffer). -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Startup
open PTX PTX.Proof PTX.PCC PTX.Kernels.FlashKdaFwd.Frame
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Protocol
open PTX.Kernels.FlashKdaFwd.Recurrence

noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- The barrier initialized at the `j`-th `mbarrier.init` site: the load pipeline's full and
empty barriers of stage 0, 1, 2 (instructions 69 to 80), the store pipeline's (101 to 108),
the state barrier (324). -/
@[expose]
def barOf (j : Fin 11) : Bar :=
  match j.val with
  | 0 => .loadFull 0
  | 1 => .loadEmpty 0
  | 2 => .loadFull 1
  | 3 => .loadEmpty 1
  | 4 => .loadFull 2
  | 5 => .loadEmpty 2
  | 6 => .storeFull 0
  | 7 => .storeEmpty 0
  | 8 => .storeFull 1
  | 9 => .storeEmpty 1
  | _ => .state

theorem barOf_off (j : Fin 11) : (barOf j).off = initOff j.val := by
  fin_cases j <;> rfl

theorem barOf_count (j : Fin 11) : (barOf j).count = initCnt j.val := by
  fin_cases j <;> rfl

theorem barOf_gen (g : Nat) (j : Fin 11) : (barOf j).gen = (led g (.init j)).bars := by
  fin_cases j <;> rfl

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}

/-- The owner of the barrier of site `j` is the thread the invariant places there. -/
theorem barOf_owner (hb : L.block = 192) (j : Fin 11)
    (ht : tid g = if j.val < 10 then 0 else 128) : g = (barOf j).owner L (g / L.block) := by
  unfold tid at ht
  fin_cases j <;>
    simp [barOf, Bar.owner, initLeader, loadLeader, thr, hb] at ht ⊢ <;> omega

/-- **`Protocol.InitFacts.init_ev` for the startup phase**: an initialization is the owner's,
of a barrier of its block, with the barrier's count, after the barrier's number of
`bar.sync 0`. -/
theorem init_ev_startup (hpre : Pre P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) (hg : g < L.threads)
    {k pc n : Nat} {m : Loc} {s : D} (he : X.get (g, k) = some ⟨pc, .mbInit m n⟩)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) :
    (∃ b : Bar, m = b.loc L (g / L.block) ∧ n = b.count ∧ g = b.owner L (g / L.block) ∧
      bar0Before X (g, k) = b.gen) ∨ Left P L X g k := by
  rcases mbInit_startup hpre hX hg he hσ with ⟨j, -, rfl, rfl, ht, hl⟩ | h
  · refine .inl ⟨barOf j, ?_, (barOf_count j).symm, barOf_owner hpre.block j ht, ?_⟩
    · simp only [Bar.loc, hpre.sharedBase, barOf_off]
    · rw [barOf_gen g j, ← hl]
      rfl
  · exact .inr h

/-- No arrival at all is no arrival on `m`. -/
theorem arrivals_zero {m : Loc} {es : List Event} (h : es.countP isArr = 0) :
    arrivals m es = 0 := by
  have h' := List.countP_eq_zero.mp h
  refine List.countP_eq_zero.mpr fun a ha hon => h' a ha ?_
  obtain ⟨tx, c, rel, sc, hk⟩ := V5.Domain.arrivesOn_form hon
  simp [isArr, hk]

/-- No successful poll at all is no successful poll of `m`. -/
theorem okPolls_zero {m : Loc} {es : List Event} (h : es.countP isOkPoll = 0) :
    okPolls m es = 0 := by
  have h' := List.countP_eq_zero.mp h
  refine List.countP_eq_zero.mpr fun a ha hon => h' a ha ?_
  obtain ⟨q, acq, sc, hk⟩ := V5.Domain.okPoll_wait_form hon
  simp [isOkPoll, hk]

/-! ### Events of a prefix -/

/-- An element of a prefix of the trace is an earlier event of the thread. -/
theorem mem_take {k : Nat} {x : Event} (h : x ∈ (X.tr g).take k) :
    ∃ i < k, X.get (g, i) = some x := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  have h1 : ((X.tr g).take k).length ≤ k := List.length_take_le _ _
  have h2 : ((X.tr g).take k).length ≤ (X.tr g).length := List.length_take_le' _ _
  refine ⟨i, by omega, ?_⟩
  rw [List.getElem_take]
  show (X.tr g)[i]? = _
  exact List.getElem?_eq_getElem (by omega)

/-- An earlier event of the thread is an element of the prefix. -/
theorem get_mem_take {i k : Nat} {x : Event} (h : X.get (g, i) = some x) (hik : i < k) :
    x ∈ (X.tr g).take k :=
  List.mem_of_getElem? (i := i) (by rw [List.getElem?_take_of_lt hik]; exact h)

theorem led_init_inits (j : Fin 11) :
    (led g (.init j)).inits = if j.val < 10 then j.val else 0 := by
  fin_cases j <;> rfl

theorem led_bar_bars (j : Fin 3) : (led g (.bar j)).bars = j.val := by
  fin_cases j <;> rfl

/-- The eleven barriers are at different offsets. -/
theorem initOff_inj : ∀ {j j' : Fin 11}, initOff j.val = initOff j'.val → j = j' := by
  decide

/-- The `mbarrier.init` site of a barrier (the inverse of `barOf`). -/
@[expose]
def siteOf : Bar → Fin 11
  | .loadFull s => ⟨2 * s.val, by omega⟩
  | .loadEmpty s => ⟨2 * s.val + 1, by omega⟩
  | .storeFull o => ⟨6 + 2 * o.val, by omega⟩
  | .storeEmpty o => ⟨7 + 2 * o.val, by omega⟩
  | .state => 10

theorem barOf_siteOf (b : Bar) : barOf (siteOf b) = b := by
  cases b with
  | loadFull s => fin_cases s <;> rfl
  | loadEmpty s => fin_cases s <;> rfl
  | storeFull o => fin_cases o <;> rfl
  | storeEmpty o => fin_cases o <;> rfl
  | state => rfl

/-- The owner of a barrier has initialized it before the `bar.sync 0` that publishes it. -/
theorem init_lt_bar {q : Fin 11} {j : Fin 3} (ht : tid g = if q.val < 10 then 0 else 128)
    (hb : (led g (.init q)).bars = j.val) :
    (led g (.init q)).inits < (led g (.bar j)).inits := by
  fin_cases q <;> fin_cases j <;> simp [led] at ht hb ⊢ <;> simp [ht]

/-- An issue on a barrier is an issue. -/
theorem issuesTo_isIssue {m : Loc} {x : Event} (h : issuesTo m x = true) : isIssue x = true := by
  obtain ⟨pc, kd⟩ := x
  cases kd <;> first | rfl | cases h

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
  (hg : g < L.threads)
include hpre hX hg

/-- **`Protocol.BarFacts.shape` and `bar0_pc` for the startup phase**: a barrier event is
`bar.sync 0`, at the position of its ordinal among the thread's `bar.sync 0`. -/
theorem bar_ev_startup {k pc id : Nat} {cnt : Option Nat} {mode : BarMode} {s : D}
    (he : X.get (g, k) = some ⟨pc, .bar id cnt mode⟩)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) :
    (mode = .sync ∧ id = 0 ∧ cnt = none ∧ bar0Pcs[bar0Before X (g, k)]? = some pc) ∨
      Left P L X g k := by
  rcases bar_startup hpre hX hg he hσ with ⟨rfl, rfl, rfl, j, rfl, hj⟩ | h
  · refine .inl ⟨rfl, rfl, rfl, ?_⟩
    have hb : bar0Before X (g, k) = j.val := hj
    rw [hb]
    fin_cases j <;> rfl
  · exact .inr h

/-- **`Protocol.StateFacts.arrive` for the startup phase**: an arrival on the state barrier
is the load leader's first, releasing, expecting 65536 bytes with count 1. -/
theorem state_arrive_startup {i pc tx cnt c : Nat} {rel : Bool} {sc : MbarScope} {s : D}
    (he : X.get (g, i) = some ⟨pc, .arrive (Bar.state.loc L c) tx cnt rel sc⟩)
    (hσ : Frame.stateAt (code L) X g i = some (some s)) :
    (g = loadLeader L c ∧ tx = 65536 ∧ cnt = 1 ∧ rel = true ∧
      arrivals (Bar.state.loc L c) ((X.tr g).take i) = 0) ∨ Left P L X g i := by
  rcases arrive_startup hpre hX hg he hσ with ⟨-, hm, rfl, rfl, rfl, -, ht, hl⟩ | h
  · have hc : c = g / L.block := congrArg Loc.cta hm
    have hb := hpre.block
    refine .inl ⟨?_, rfl, rfl, rfl, arrivals_zero (congrArg Led.arrs hl)⟩
    unfold tid at ht
    simp only [loadLeader, thr, hc, hb]
    omega
  · exact .inr h

/-- **`Protocol.StateFacts.poll` for the startup phase**: a poll of the state barrier names
the barrier of the thread's own block, has parity 0, and a successful one acquires and is the
thread's first. -/
theorem state_poll_startup {i pc q c : Nat} {ok acq : Bool} {sc : MbarScope} {s : D}
    (he : X.get (g, i) = some ⟨pc, .wait (Bar.state.loc L c) q ok acq sc⟩)
    (hσ : Frame.stateAt (code L) X g i = some (some s)) :
    (c = g / L.block ∧ q % 2 = 0 ∧
      (ok = true → acq = true ∧ okPolls (Bar.state.loc L c) ((X.tr g).take i) = 0)) ∨
      Left P L X g i := by
  rcases wait_startup hpre hX hg he hσ with ⟨-, hm, rfl, rfl, -, -, hp⟩ | h
  · exact .inl ⟨congrArg Loc.cta hm, rfl, fun _ => ⟨rfl, okPolls_zero hp⟩⟩
  · exact .inr h

/-! ### `InitFacts`: `init_once`, `init_done`, `use_ev` -/

/-- **`Protocol.InitFacts.init_once` for the startup phase**: two initializations of one
location by one thread are one event. -/
theorem init_once_startup {k k' pc pc' n n' : Nat} {m : Loc} {s s' : D}
    (he : X.get (g, k) = some ⟨pc, .mbInit m n⟩)
    (he' : X.get (g, k') = some ⟨pc', .mbInit m n'⟩)
    (hσ : Frame.stateAt (code L) X g k = some (some s))
    (hσ' : Frame.stateAt (code L) X g k' = some (some s')) :
    k = k' ∨ Left P L X g k ∨ Left P L X g k' := by
  rcases mbInit_startup hpre hX hg he hσ with ⟨j, -, hm, -, -, hl⟩ | h
  · rcases mbInit_startup hpre hX hg he' hσ' with ⟨j', -, hm', -, -, hl'⟩ | h'
    · have hj : j = j' := initOff_inj (by
        have := hm.symm.trans hm'
        simp only [Loc.mk.injEq, true_and] at this
        omega)
      subst hj
      exact .inl (eq_of_count_eq isInit (X.tr g) he rfl he' rfl
        ((congrArg Led.inits hl).trans (congrArg Led.inits hl').symm))
    · exact .inr (.inr h')
  · exact .inr (.inl h)

/-- **The initialization of the barrier of site `q`, from the ledger**: a thread of the role
that initializes site `q`, with more initializations behind it than the position of site `q`
has before it, has initialized that barrier. -/
theorem init_before {k : Nat} {s : D} (q : Fin 11)
    (hσ : Frame.stateAt (code L) X g k = some (some s))
    (hq : tid g = if q.val < 10 then 0 else 128)
    (hcnt : (led g (.init q)).inits < ((X.tr g).take k).countP isInit) :
    (∃ j pcj, j < k ∧ X.get (g, j) = some ⟨pcj,
        .mbInit ⟨.shared, g / L.block, P.sharedBase + initOff q.val⟩ (initCnt q.val)⟩) ∨
      Left P L X g k := by
  obtain ⟨i, hi, x, hx, hxi, hc⟩ := exists_nth isInit (X.tr g) hcnt
  obtain ⟨pcj, kd⟩ := x
  obtain ⟨m', n', rfl⟩ : ∃ m' n', kd = .mbInit m' n' := by
    cases kd <;> first | exact ⟨_, _, rfl⟩ | cases hxi
  obtain ⟨si, hσi⟩ := followed_of_le hσ (show i ≤ k by omega)
  rcases mbInit_startup hpre hX hg hx hσi with ⟨j', -, rfl, rfl, ht, hl⟩ | h
  · have hin : (led g (.init j')).inits = (led g (.init q)).inits :=
      (congrArg Led.inits hl).symm.trans hc
    rw [led_init_inits, led_init_inits] at hin
    have hjq : j' = q := by
      apply Fin.ext
      rw [hq] at ht
      have := j'.isLt
      have := q.isLt
      split_ifs at ht hin <;> omega
    subst hjq
    exact .inl ⟨i, pcj, hi, hx⟩
  · exact .inr (h.mono (by omega))

omit hX hg in
/-- The location and the count of a barrier, in the closed form of its site. -/
theorem bar_loc_count (b : Bar) (c : Nat) :
    b.loc L c = ⟨.shared, c, P.sharedBase + initOff (siteOf b).val⟩ ∧
      b.count = initCnt (siteOf b).val := by
  have h1 := barOf_off (siteOf b)
  have h2 := barOf_count (siteOf b)
  rw [barOf_siteOf] at h1 h2
  exact ⟨by simp only [Bar.loc, hpre.sharedBase, h1], h2⟩

omit hX hg in
/-- The owner of a barrier is thread 0 of its block (the ten pipeline barriers) or thread
128 (the state barrier). -/
theorem tid_owner (b : Bar) {c : Nat} (hgb : g = b.owner L c) :
    tid g = (if (siteOf b).val < 10 then 0 else 128) ∧ g / L.block = c := by
  have hb := hpre.block
  subst hgb
  refine ⟨?_, Bar.owner_div hb b⟩
  unfold tid
  cases b with
  | loadFull x =>
    have := x.isLt
    show (c * L.block + 0) % 192 = if 2 * x.val < 10 then 0 else 128
    rw [ite_eq_left (by omega), hb]
    omega
  | loadEmpty x =>
    have := x.isLt
    show (c * L.block + 0) % 192 = if 2 * x.val + 1 < 10 then 0 else 128
    rw [ite_eq_left (by omega), hb]
    omega
  | storeFull x =>
    have := x.isLt
    show (c * L.block + 0) % 192 = if 6 + 2 * x.val < 10 then 0 else 128
    rw [ite_eq_left (by omega), hb]
    omega
  | storeEmpty x =>
    have := x.isLt
    show (c * L.block + 0) % 192 = if 7 + 2 * x.val < 10 then 0 else 128
    rw [ite_eq_left (by omega), hb]
    omega
  | state =>
    show (c * L.block + 128) % 192 = 128
    rw [hb]
    omega

/-- **`Protocol.InitFacts.init_done` for the startup phase**: at the `bar.sync 0` that
publishes a barrier, the barrier's owner has initialized it. -/
theorem init_done_startup {c k pc : Nat} {cnt : Option Nat} {mode : BarMode} {s : D} (b : Bar)
    (hgb : g = b.owner L c) (he : X.get (g, k) = some ⟨pc, .bar 0 cnt mode⟩)
    (hb : bar0Before X (g, k) = b.gen)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) :
    (∃ j pcj, j < k ∧ X.get (g, j) = some ⟨pcj, .mbInit (b.loc L c) b.count⟩) ∨
      Left P L X g k := by
  obtain ⟨ht, hc⟩ := tid_owner hpre b hgb
  obtain ⟨hloc, hcount⟩ := bar_loc_count hpre b c
  rcases event_at hpre hX hg he hσ with ⟨pos, hr, hl, hev⟩ | h
  · rcases pos with j | j | j | j | j | j | _ | j | _ <;>
      simp only [Ev, Event.mk.injEq, reduceCtorEq, and_false, exists_false, exists_const,
        false_and] at hev
    have hbars : (led g (.init (siteOf b))).bars = j.val := by
      have h1 : bar0Before X (g, k) = (led g (.bar j)).bars := congrArg Led.bars hl
      have h2 := barOf_gen g (siteOf b)
      rw [barOf_siteOf] at h2
      rw [← h2, ← hb, h1, led_bar_bars]
    have hcnt : (led g (.init (siteOf b))).inits < ((X.tr g).take k).countP isInit := by
      have h1 : ((X.tr g).take k).countP isInit = (led g (.bar j)).inits :=
        congrArg Led.inits hl
      rw [h1]
      exact init_lt_bar ht hbars
    rw [hloc, hcount, ← hc]
    exact init_before hpre hX hg (siteOf b) hσ ht hcnt
  · exact .inr h

/-- The load leader at a position after its initialization of the state barrier: it owns the
barrier and has initialized it. -/
theorem state_owner_init {k : Nat} {s : D}
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (ht : tid g = 128)
    (hcnt : 0 < ((X.tr g).take k).countP isInit) :
    (g = Bar.state.owner L (g / L.block) ∧ ∃ j pcj, j < k ∧
      X.get (g, j) = some ⟨pcj, .mbInit (Bar.state.loc L (g / L.block)) Bar.state.count⟩) ∨
      Left P L X g k := by
  have hown : g = Bar.state.owner L (g / L.block) :=
    barOf_owner hpre.block 10 (by rw [ht]; rfl)
  rcases init_before hpre hX hg 10 hσ (by rw [ht]; rfl) hcnt with h | h
  · refine .inl ⟨hown, ?_⟩
    obtain ⟨hloc, hcount⟩ := bar_loc_count hpre .state (g / L.block)
    rw [hloc, hcount]
    exact h
  · exact .inr h

/-- **`Protocol.InitFacts.use_ev` for the startup phase**: an event other than its
initialization that names a barrier names one of the thread's block, after the `bar.sync 0`
that publishes it or, in the owner, after the initialization. -/
theorem use_ev_startup {k : Nat} {e : Event} {m : Loc} {s : D} (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hm : MbarOf e m)
    (hni : ∀ n, e.kind ≠ .mbInit m n) :
    (∃ b : Bar, m = b.loc L (g / L.block) ∧
        (b.gen + 1 ≤ bar0Before X (g, k) ∨
          g = b.owner L (g / L.block) ∧
            ∃ j pcj, j < k ∧ X.get (g, j) = some ⟨pcj, .mbInit m b.count⟩)) ∨
      Left P L X g k := by
  have hstate : Bar.state.loc L (g / L.block) = ⟨.shared, g / L.block, P.sharedBase + 98384⟩ := by
    simp only [Bar.loc, Bar.off, hpre.sharedBase]
  rcases event_at hpre hX hg he hσ with ⟨pos, hr, hl, hev⟩ | h
  · rcases pos with j | j | j | j | j | j | _ | j | _ <;> simp only [Ev] at hev
    · obtain ⟨inst, ld, rfl⟩ := hev
      exact hm.elim
    · obtain ⟨v, ok, rfl⟩ := hev
      exact hm.elim
    · subst hev
      obtain rfl : m = _ := hm
      exact absurd rfl (hni _)
    · subst hev
      exact hm.elim
    · subst hev
      exact hm.elim
    · obtain ⟨i, hi, bs, hbs, rfl⟩ := hev
      exact hm.elim
    · subst hev
      obtain rfl : m = _ := hm
      have ht : tid g = 128 := by
        have := hr.pos
        simp only [AtPos] at this
        exact this.2.2.2.2.1
      have hcnt : ((X.tr g).take k).countP isInit = 1 := congrArg Led.inits hl
      rcases state_owner_init hpre hX hg hσ ht (by omega) with ⟨h1, h2⟩ | h
      · exact .inl ⟨.state, hstate.symm, .inr ⟨h1, by rw [← hstate]; exact h2⟩⟩
      · exact .inr h
    · subst hev
      obtain rfl : _ = m := hm
      have ht : tid g = 128 := by
        have := hr.pos
        simp only [AtPos] at this
        exact this.2.2.2.1
      have hcnt : ((X.tr g).take k).countP isInit = 1 := congrArg Led.inits hl
      rcases state_owner_init hpre hX hg hσ ht (by omega) with ⟨h1, h2⟩ | h
      · exact .inl ⟨.state, hstate.symm, .inr ⟨h1, by
          rw [show (stateSpec P L g j.val).mbar = Bar.state.loc L (g / L.block) from hstate.symm]
          exact h2⟩⟩
      · exact .inr h
    · obtain ⟨ok, rfl⟩ := hev
      obtain rfl : m = _ := hm
      have hbars : bar0Before X (g, k) = 3 := congrArg Led.bars hl
      exact .inl ⟨.state, hstate.symm, .inl (by rw [hbars]; rfl)⟩
  · exact .inr h

/-! ### `StateFacts.issue`, `LifeFacts.state_polled`, `UnionFacts.load` -/

/-- **`Protocol.StateFacts.issue` for the startup phase**: a load that completes on the state
barrier is the load leader's, moves 4096 bytes and has fewer than 16 predecessors. -/
theorem state_issue_startup {i pc al c : Nat} {sp : TensorCopy.Spec} {s : D}
    (he : X.get (g, i) = some ⟨pc, .tensorIssue al sp⟩) (hm : sp.mbar = Bar.state.loc L c)
    (hσ : Frame.stateAt (code L) X g i = some (some s)) :
    (g = loadLeader L c ∧ TensorTransfer.bytes sp.descriptor = 4096 ∧
      ((X.tr g).take i).countP (issuesTo (Bar.state.loc L c)) < 16) ∨ Left P L X g i := by
  rcases issue_startup hpre hX hg he hσ with ⟨j, -, -, rfl, ht, hl⟩ | h
  · have hc : c = g / L.block := (congrArg Loc.cta hm).symm
    have hb := hpre.block
    refine .inl ⟨?_, loadSpec_bytes P _ 8 _ _ _, ?_⟩
    · unfold tid at ht
      simp only [loadLeader, thr, hc, hb]
      omega
    · have h1 : ((X.tr g).take i).countP (issuesTo (Bar.state.loc L c)) ≤
          ((X.tr g).take i).countP isIssue :=
        List.countP_mono_left fun x _ hx => issuesTo_isIssue hx
      have h2 : ((X.tr g).take i).countP isIssue = j.val := congrArg Led.issues hl
      have := j.isLt
      omega
  · exact .inr h

/-- **A thread that has left the startup phase has polled the state barrier of its block
successfully.** -/
theorem Left.statePolled {k : Nat} (h : Left P L X g k) :
    1 ≤ okPolls (Bar.state.loc L (g / L.block)) ((X.tr g).take k) := by
  obtain ⟨j0, hj0, s0, hσ0, -, hl⟩ := h
  have h1 : ((X.tr g).take j0).countP isOkPoll = 1 := congrArg Led.polls hl
  obtain ⟨i, hi, x, hx, hxp, hc⟩ :=
    exists_nth isOkPoll (X.tr g) (n := 0) (k := j0) (by omega)
  obtain ⟨pc, kd⟩ := x
  obtain ⟨m, q, acq, sc, rfl⟩ : ∃ m q acq sc, kd = .wait m q true acq sc := by
    cases kd with
    | wait m q ok acq sc =>
      cases ok with
      | false => cases hxp
      | true => exact ⟨m, q, acq, sc, rfl⟩
    | _ => cases hxp
  obtain ⟨si, hσi⟩ := followed_of_le hσ0 (show i ≤ j0 by omega)
  rcases wait_startup hpre hX hg hx hσi with ⟨-, rfl, -⟩ | hleft
  · refine List.countP_pos_iff.mpr ⟨_, get_mem_take hx (by omega), ?_⟩
    rw [okPoll_wait rfl]
    simp only [Bar.loc, Bar.off, hpre.sharedBase, decide_true, Bool.and_self]
  · have := Left.polls hleft
    omega

/-- **`Protocol.LifeFacts.state_polled` for a thread whose machine is at a state at its
exit**: a thread that exits has polled the state barrier of its block successfully (no
position of the startup phase fires an exit, so the thread has left the phase). -/
theorem state_polled_startup {j pcx : Nat} {s : D} (he : X.get (g, j) = some ⟨pcx, .exit⟩)
    (hσ : Frame.stateAt (code L) X g j = some (some s)) :
    1 ≤ okPolls (Bar.state.loc L (g / L.block)) ((X.tr g).take j) := by
  rcases event_at hpre hX hg he hσ with ⟨pos, -, -, hev⟩ | h
  · exfalso
    rcases pos with j | j | j | j | j | j | _ | j | _ <;>
      simp only [Ev, Event.mk.injEq, reduceCtorEq, and_false, exists_false, exists_const,
        false_and] at hev
  · exact Left.statePolled hpre hX hg h

/-- **Inside the phase every tensor load issued so far completes on the state barrier**: the
count by object is the ledger's count by kind. -/
theorem issues_state {k : Nat} {s : D} (hσ : Frame.stateAt (code L) X g k = some (some s))
    (hI : Inv P X g k s) :
    ((X.tr g).take k).countP (issuesTo ⟨.shared, g / L.block, P.sharedBase + 98384⟩) =
      ((X.tr g).take k).countP isIssue := by
  refine List.countP_congr fun x hx => ?_
  obtain ⟨i, hi, hxi⟩ := mem_take hx
  obtain ⟨si, hσi⟩ := followed_of_le hσ (show i ≤ k by omega)
  rcases event_at hpre hX hg hxi hσi with ⟨pos, -, -, hev⟩ | hleft
  · rcases pos with j | j | j | j | j | j | _ | j | _ <;> simp only [Ev] at hev
    · obtain ⟨inst, ld, rfl⟩ := hev
      simp [issuesTo, isIssue]
    · obtain ⟨v, ok, rfl⟩ := hev
      simp [issuesTo, isIssue]
    · subst hev
      simp [issuesTo, isIssue]
    · subst hev
      simp [issuesTo, isIssue]
    · subst hev
      simp [issuesTo, isIssue]
    · obtain ⟨i', hi', bs, hbs, rfl⟩ := hev
      simp [issuesTo, isIssue]
    · subst hev
      simp [issuesTo, isIssue]
    · subst hev
      simp [issuesTo, isIssue, stateSpec]
    · obtain ⟨ok, rfl⟩ := hev
      simp [issuesTo, isIssue]
  · exact absurd (hleft.mono (by omega)) hI.not_left

end

/-- **The block of the state buffer that holds a byte**: the owner function `Owners.block` of
the protocol's contract `UnionFacts` for the bytes the 16 loads of the initial state write
(the `j`-th load writes the 4096 bytes from `shared_mem + 32768 + 4096 j`). -/
@[expose]
def stateBlock (P : Params) (l : Loc) : Nat := (l.addr - (P.sharedBase + 32768)) / 4096

/-- **`Protocol.UnionFacts.load` for the startup phase** (class `init`): a load of the phase
that writes a byte of the union region completes on the state barrier of that block, and with
`q` earlier loads on that barrier it writes block `q` of the state buffer. -/
theorem union_load_startup (hpre : Pre P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) (hg : g < L.threads) {O : Owners}
    (hO : O.block = stateBlock P) {i pc al x y z c : Nat} {sp : TensorCopy.Spec} {l : Loc}
    {s : D} (he : X.get (g, i) = some ⟨pc, .tensorIssue al sp⟩)
    (hw : TensorCopy.writeLoc sp x y z = some l) (hl : InUnion L c l)
    (hσ : Frame.stateAt (code L) X g i = some (some s)) :
    LoadClass L X O c g i sp l ∨ Left P L X g i := by
  have hi : i < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  rcases startup_inv hpre hX hg hi hσ with hI | hleft
  · rcases issue_startup hpre hX hg he hσ with ⟨j, -, -, rfl, ht, hled⟩ | h
    · obtain ⟨-, hcta, hlo, hhi⟩ := writeLoc_range hw
      obtain rfl : c = g / L.block := hl.2.1.symm.trans hcta
      have hstate : Bar.state.loc L (g / L.block) =
          ⟨.shared, g / L.block, P.sharedBase + 98384⟩ := by
        simp only [Bar.loc, Bar.off, hpre.sharedBase]
      refine .inl (.init hstate.symm ?_)
      rw [hO, hstate, issues_state hpre hX hg hσ hI]
      have h2 : ((X.tr g).take i).countP isIssue = j.val := congrArg Led.issues hled
      have h8 : mapBytes 8 = 4096 := rfl
      rw [h2]
      unfold stateBlock
      omega
    · exact .inr h
  · exact .inr hleft

/-- **The load of the phase with `q` earlier loads on the state barrier is the copy
`stateSpec P L g q`** through the map of parameter object 8 (the map of the initial state). -/
theorem state_issue_spec (hpre : Pre P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) (hg : g < L.threads) {i pc al c : Nat}
    {sp : TensorCopy.Spec} {s : D} (he : X.get (g, i) = some ⟨pc, .tensorIssue al sp⟩)
    (hm : sp.mbar = Bar.state.loc L c)
    (hσ : Frame.stateAt (code L) X g i = some (some s)) :
    (al = P.objectBase 8 ∧
      sp = stateSpec P L g (((X.tr g).take i).countP (issuesTo (Bar.state.loc L c)))) ∨
      Left P L X g i := by
  have hi : i < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  rcases startup_inv hpre hX hg hi hσ with hI | hleft
  · rcases issue_startup hpre hX hg he hσ with ⟨j, -, rfl, rfl, -, hled⟩ | h
    · have hc : c = g / L.block := (congrArg Loc.cta hm).symm
      have hstate : Bar.state.loc L c = ⟨.shared, g / L.block, P.sharedBase + 98384⟩ := by
        simp only [Bar.loc, Bar.off, hpre.sharedBase, hc]
      have h2 : ((X.tr g).take i).countP isIssue = j.val := congrArg Led.issues hled
      rw [hstate, issues_state hpre hX hg hσ hI, h2]
      exact .inl ⟨rfl, rfl⟩
    · exact .inr h
  · exact .inr hleft

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Startup

end

public section

/-! # The startup share of the direct safety facts

`Proof/Top/Wire.lean: DirectFacts` lists the fields of the safety facts that the protocol
contract does not give: footprints of memory accesses, operands of tensor copies, absence of
undefined-behaviour events. This file proves the share of the startup phase (instructions 0 to
387) of the fields that concern it. Every theorem is about an operation whose issuing event is
fired at a followed state `Frame.stateAt (code L) X g k = some (some s)`, and has the second
alternative `Left P L X g k` ("the thread has left the startup phase").

The phase touches memory in two ways (`touch_startup`, and `memTouches_startup` in the
vocabulary of `Execution.MemTouches`): the 21 loads of the offsets array (eight bytes of an
entry `i ≤ N` in global memory) and the 16 asynchronous loads of the initial state (`stateSpec P
L g j`: source bytes in global memory, destination the `j`-th 4096-byte block of the state
buffer in the shared window of the issuer's block). It writes no global memory and has no
`nc` read, no thread write and no atomic.

* `memSpaces_startup`: field `memSpaces`.
* `sharedFrame_startup`: field `sharedFrame` (the destination of a load lies in the bytes
  32768 to 98304 of the window).
* `globalReadFrame_startup`: field `globalReadFrame`. The bytes of the offsets array are
  allocated and apart from the outputs by `Pre` (`offsets_frame`); for the source bytes of the
  16 loads the theorem takes `StateSource P L` (see below).
* `loadFill_startup`: field `loadFill` (the map of the initial state fills with zero and has
  FP32 elements).
* `loadBounds_startup`: field `loadBounds`, from `StateSource P L`.
* The control half of `computeNoUb` / `loadNoUb` / `storeNoUb` is `Exports.lean:
  noUb_startup`: an undefined-behaviour event at a followed state belongs to a thread that has
  left the phase.

`StateSource P L` is the one fact not derived here: the source footprint of the 16 loads (every
byte one of them reads is a byte of the initial-state array, and its box selects no element
outside the array). It is a property of the tensor map of the initial state and of the
coordinates `(8 j, 0, H * seq + head)`, announced as a generic lemma of `Ref/TensorLoad.lean`
(the Producer phase's file). -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Startup
open PTX PTX.Proof PTX.PCC PTX.Kernels.FlashKdaFwd.Frame
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Protocol
open PTX.Kernels.FlashKdaFwd.Recurrence

noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}

/-- **What an operation of the phase touches**: eight bytes of an entry of the offsets array,
or one byte that a load of the initial state reads or writes. -/
@[expose]
def Touch (P : Params) (L : Launch) (g : Nat) (a : Acc) : Prop :=
  (∃ i ≤ P.sequences, a = { loc := P.offsetLoc i, size := 8 }) ∨
    ∃ j : Fin 16, a.size = 1 ∧ ∃ x y z,
      TensorCopy.readLoc (stateSpec P L g j.val) x y z = some a.loc ∨
        TensorCopy.writeLoc (stateSpec P L g j.val) x y z = some a.loc

/-- **The source footprint of the 16 loads of the initial state** (not derived in this file):
the box of each load selects no element outside the array, and every byte it reads is a byte of
the initial-state array. -/
@[expose]
def StateSource (P : Params) (L : Launch) : Prop :=
  ∀ g < L.threads, ∀ j < 16,
    ¬ TensorHasOob (stateSpec P L g j).descriptor (stateSpec P L g j).origin
        (stateSpec P L g j).rows ∧
      ∀ x y z l, TensorCopy.readLoc (stateSpec P L g j) x y z = some l →
        ∃ k < P.stateBytes, l = ⟨.global, 0, P.initialBase + k⟩

/-- **The bytes of the offsets array are allocated and are no output**: a byte of the eight
bytes of entry `i ≤ N` has launch content (`Pre.offsets`) and is no byte of `out` and no byte
of the final state (the outputs do not overlap the inputs). -/
theorem offsets_frame (hpre : Pre P L mem0) {i : Nat} (hi : i ≤ P.sequences) {l : Loc}
    (hc : ({ loc := P.offsetLoc i, size := 8 } : Acc).Covers l) :
    mem0 l ≠ none ∧ ¬ P.OutputByte l ∧ ¬ P.StateByte l := by
  obtain ⟨h1, h2, h3, h4⟩ := hc
  obtain ⟨sp, ct, ad⟩ := l
  simp only [Params.offsetLoc] at h1 h2 h3 h4
  subst h1 h2
  have hk : ad - (P.offsetsBase + 8 * i) < 8 := by omega
  have hl : (⟨.global, 0, ad⟩ : Loc) = (P.offsetLoc i).at (ad - (P.offsetsBase + 8 * i)) := by
    simp only [Params.offsetLoc, Loc.at, Loc.mk.injEq, true_and]
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hl, hpre.offsets i hi _ hk]
    simp
  · intro ho
    obtain ⟨k, hk', he⟩ := Top.outputByte_range ho
    have hap := hpre.outputApartInputs.offsets
    simp only [Loc.mk.injEq, true_and] at he
    unfold Apart Params.offsetBytes at hap
    omega
  · intro ho
    obtain ⟨k, hk', he⟩ := Top.stateByte_range ho
    have hap := hpre.finalApartInputs.offsets
    simp only [Loc.mk.injEq, true_and] at he
    unfold Apart Params.offsetBytes at hap
    omega

/-- **The bytes of the initial-state array are allocated and are no output.** -/
theorem initial_frame (hpre : Pre P L mem0) {k : Nat} (hk : k < P.stateBytes) :
    mem0 ⟨.global, 0, P.initialBase + k⟩ ≠ none ∧ ¬ P.OutputByte ⟨.global, 0, P.initialBase + k⟩ ∧
      ¬ P.StateByte ⟨.global, 0, P.initialBase + k⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · -- byte `k` is byte `b` of entry `(v, f)` of plane `p = s * H + h`
    unfold Params.stateBytes at hk
    have hH := hpre.headsPos
    have hp : k / 65536 < P.sequences * P.heads := by omega
    have hs : k / 65536 / P.heads < P.sequences := Nat.div_lt_of_lt_mul (by
      rwa [Nat.mul_comm] at hp)
    have hh : k / 65536 % P.heads < P.heads := Nat.mod_lt _ hH
    have hv : k % 65536 / 512 < 128 := by omega
    have hf : k % 512 / 4 < 128 := by omega
    have hb : k % 4 < 4 := by omega
    have hpl : k / 65536 / P.heads * P.heads + k / 65536 % P.heads = k / 65536 := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod _ _
    have h := hpre.initialState _ hs _ hh ⟨_, hv⟩ ⟨_, hf⟩ _ hb
    have hl : (⟨.global, 0, P.initialBase + k⟩ : Loc) =
        (P.initialLoc (k / 65536 / P.heads) (k / 65536 % P.heads) ⟨_, hv⟩ ⟨_, hf⟩).at (k % 4) := by
      simp only [Params.initialLoc, Loc.at, Loc.mk.injEq, true_and, hpl]
      omega
    rw [hl, h]
    simp
  · intro ho
    obtain ⟨k', hk', he⟩ := Top.outputByte_range ho
    have hap := hpre.outputApartInputs.initial
    simp only [Loc.mk.injEq, true_and] at he
    unfold Apart at hap
    omega
  · intro ho
    obtain ⟨k', hk', he⟩ := Top.stateByte_range ho
    have hap := hpre.finalApartInputs.initial
    simp only [Loc.mk.injEq, true_and] at he
    unfold Apart at hap
    omega

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
  (hg : g < L.threads)
include hpre hX hg

/-- **What an event of the phase accesses or issues an access of.** -/
theorem touch_startup {k : Nat} {e : Event} {a : Acc} {s : D} (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (ha : AccessOf e a ∨ AsyncOf e a) :
    Touch P L g a ∨ Left P L X g k := by
  rcases event_at hpre hX hg he hσ with ⟨pos, -, -, hev⟩ | h
  · refine .inl ?_
    rcases pos with j | j | j | j | j | j | _ | j | _ <;> simp only [Ev] at hev
    · obtain ⟨inst, ld, rfl⟩ := hev
      rcases ha with ha | ha <;> exact ha.elim
    · obtain ⟨v, ok, rfl⟩ := hev
      rcases ha with ha | ha <;> exact ha.elim
    · subst hev
      rcases ha with ha | ha <;> exact ha.elim
    · subst hev
      rcases ha with ha | ha <;> exact ha.elim
    · subst hev
      rcases ha with ha | ha <;> exact ha.elim
    · obtain ⟨i, hi, bs, hbs, rfl⟩ := hev
      rcases ha with ha | ha
      · exact .inl ⟨i, hi, ha⟩
      · exact ha.elim
    · subst hev
      rcases ha with ha | ha <;> exact ha.elim
    · subst hev
      rcases ha with ha | ha
      · exact ha.elim
      · exact .inr ⟨j, ha⟩
    · obtain ⟨ok, rfl⟩ := hev
      rcases ha with ha | ha <;> exact ha.elim
  · exact .inr h

/-- **What a memory operation issued in the phase touches** (`Execution.MemTouches`: thread
accesses, `nc` reads and the stages of asynchronous operations, pending or performed). -/
theorem memTouches_startup {r : AsyncCopy.Ref} {a : Acc} {k : Nat} {s : D}
    (hr : r.issuer = (g, k)) (ht : X.MemTouches r a)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) : Touch P L g a ∨ Left P L X g k := by
  rcases ht with ⟨w, hi⟩ | ⟨i, bs, hri, pc, hnc⟩
  · obtain ⟨e, he, ha⟩ := Protocol.intent_issuer hi
    rw [hr] at he
    exact touch_startup hpre hX hg he hσ ha
  · subst hri
    have hi : i = (g, k) := hr
    subst hi
    exact touch_startup hpre hX hg hnc hσ (.inl rfl)

/-- **`DirectFacts.memSpaces` for the startup phase.** -/
theorem memSpaces_startup {r : AsyncCopy.Ref} {a : Acc} {k : Nat} {s : D}
    (hr : r.issuer = (g, k)) (ht : X.MemTouches r a)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) :
    (a.loc.space = .shared ∨ a.loc.space = .global) ∨ Left P L X g k := by
  rcases memTouches_startup hpre hX hg hr ht hσ with (⟨i, -, rfl⟩ | ⟨j, -, x, y, z, h | h⟩) | h
  · exact .inl (.inr rfl)
  · exact .inl (.inr (Execution.tensor_readLoc_global h))
  · exact .inl (.inl (writeLoc_range h).1)
  · exact .inr h

/-- **`DirectFacts.sharedFrame` for the startup phase**: a shared byte the phase touches is a
byte of the state buffer (bytes 32768 to 98304) of the window of the issuer's own block. -/
theorem sharedFrame_startup {r : AsyncCopy.Ref} {a : Acc} {k : Nat} {s : D}
    (hr : r.issuer = (g, k)) (ht : X.MemTouches r a) (hsh : a.loc.space = .shared)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) :
    (a.loc.cta = g / L.block ∧ P.sharedBase ≤ a.loc.addr ∧
      a.loc.addr + a.size ≤ P.sharedBase + 98304) ∨ Left P L X g k := by
  rcases memTouches_startup hpre hX hg hr ht hσ with (⟨i, -, rfl⟩ | ⟨j, hs, x, y, z, h | h⟩) | h
  · cases hsh
  · rw [Execution.tensor_readLoc_global h] at hsh
    cases hsh
  · obtain ⟨-, hc, hlo, hhi⟩ := writeLoc_range h
    have h8 : mapBytes 8 = 4096 := rfl
    have := j.isLt
    exact .inl ⟨hc, by omega, by omega⟩
  · exact .inr h

/-- **`DirectFacts.globalReadFrame` for the startup phase**: a global byte the phase touches
(it writes none) is allocated and is no output byte and no byte of the final state. -/
theorem globalReadFrame_startup (hsrc : StateSource P L) {r : AsyncCopy.Ref} {a : Acc}
    {l : Loc} {k : Nat} {s : D} (hr : r.issuer = (g, k)) (ht : X.MemTouches r a)
    (hc : a.Covers l) (hgl : l.space = .global)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) :
    (mem0 l ≠ none ∧ ¬ P.OutputByte l ∧ ¬ P.StateByte l) ∨ Left P L X g k := by
  rcases memTouches_startup hpre hX hg hr ht hσ with (⟨i, hi, rfl⟩ | ⟨j, hs, x, y, z, h | h⟩) | h
  · exact .inl (offsets_frame hpre hi hc)
  · obtain ⟨k', hk', hl⟩ := (hsrc g hg j.val j.isLt).2 x y z _ h
    obtain rfl : a.loc = l := covers_one hs hc
    rw [hl]
    exact .inl (initial_frame hpre hk')
  · have h1 := (writeLoc_range h).1
    rw [← hc.1, hgl] at h1
    cases h1
  · exact .inr h

/-- **`DirectFacts.loadFill` for the startup phase**: the map of the initial state fills
out-of-bounds elements with zero and its elements are FP32. -/
theorem loadFill_startup {k pc al : Nat} {sp : TensorCopy.Spec} {s : D}
    (he : X.get (g, k) = some ⟨pc, .tensorIssue al sp⟩)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) :
    (sp.descriptor.fill = .zero ∧ sp.descriptor.format ≠ .f64) ∨ Left P L X g k := by
  rcases issue_startup hpre hX hg he hσ with ⟨j, -, -, rfl, -, -⟩ | h
  · exact .inl (loadSpec_fill P _ 8 _ _ _)
  · exact .inr h

/-- **`DirectFacts.loadBounds` for the startup phase**: a load of the initial state selects
no out-of-bounds element. -/
theorem loadBounds_startup (hsrc : StateSource P L) {k pc al : Nat} {sp : TensorCopy.Spec}
    {s : D} (he : X.get (g, k) = some ⟨pc, .tensorIssue al sp⟩)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) :
    ¬ TensorHasOob sp.descriptor sp.origin sp.rows ∨ Left P L X g k := by
  rcases issue_startup hpre hX hg he hσ with ⟨j, -, -, rfl, -, -⟩ | h
  · exact .inl (hsrc g hg j.val j.isLt).1
  · exact .inr h

end

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Startup

end

end

section

public section

/-! # The counts at the exit of the startup phase, per mbarrier and per class

The ledger of the startup phase counts events by kind (`Led`, `ledExit`). The phases after it
count per mbarrier (`okPolls m`, `arrivals m`, `issuesTo m` for the eleven mbarriers `Bar.loc L
c b` of the protocol layer) and count classes of events that the startup phase does not have
(the named barrier, matrix events, tensor stores, group commits and waits, writes). This file
gives the values of those counts over the thread's events before its exit from the phase.

* `FirstOut P L X g j`: the thread leaves the phase at position `j`: the exit condition `Out`
  holds at `j` and the invariant `Inv` holds at every position before it. `out_first`,
  `left_first`: an exit position (`Out`, `Left`) has a first one at or before it;
  `startup_first`: the invariant in this form (`Inv`, or a first exit at or before `k`).
* `first_event`: every event before the first exit is the closed-form event (`Ev`) of a
  position of the phase, with the position's ledger before it.
* `out_bar_counts`: **at every position where `Out` holds**, for every mbarrier `b` of the
  thread's block: the successful polls of `b` are 1 for the state barrier and 0 otherwise; the
  arrivals on `b` are 1 for the state barrier in the load leader (thread 128 of its block) and
  0 otherwise; the loads completing on `b` are 16 for the state barrier in the load leader and
  0 otherwise. (Between the first exit and a later position where `Out` holds the ledger by
  kind is unchanged, so no poll succeeds, no arrival and no load is issued there.)
* `first_count_zero`: **at the first exit**, a class of events that contains no closed-form
  event of the phase has count 0; `first_kind_zero` is the same for a class that contains no
  event of the nine kinds of the phase (`phaseKind`: election, shuffle, `mbarrier.init`, its
  fence, barrier, read, arrival, tensor load issue, poll), which is immediate to check for a
  class defined by a `match` on the kind. Instances: `first_named_zero` (no named barrier
  `bar.sync 8`), `first_matrix_zero`, `first_tensorStore_zero`, `first_commit_zero`. For a
  class of another phase (bulk-group waits, writes of global memory) use `first_kind_zero`. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Startup
open PTX.V5.Domain (isCommit isTensorStore)
open PTX PTX.Proof PTX.PCC PTX.Kernels.FlashKdaFwd.Frame
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Protocol
open PTX.Kernels.FlashKdaFwd.Recurrence

noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}

/-- The kinds of events of the startup phase. -/
@[expose]
def phaseKind : Kind → Bool
  | .elect .. | .shfl .. | .mbInit .. | .fenceMbarInit | .bar .. | .rd .. | .arrive ..
  | .tensorIssue .. | .wait .. => true
  | _ => false

/-- A closed-form event of the phase has one of the nine kinds. -/
theorem Ev.phaseKind {pos : Pos} {e : Event} (h : Ev P L g pos e) :
    phaseKind e.kind = true := by
  rcases pos with j | j | j | j | j | j | _ | j | _ <;> simp only [Ev] at h
  · obtain ⟨inst, ld, rfl⟩ := h
    rfl
  · obtain ⟨v, ok, rfl⟩ := h
    rfl
  · subst h
    rfl
  · subst h
    rfl
  · subst h
    rfl
  · obtain ⟨i, hi, bs, hbs, rfl⟩ := h
    rfl
  · subst h
    rfl
  · subst h
    rfl
  · obtain ⟨ok, rfl⟩ := h
    rfl

/-- The count of a class that is a kind class restricted by a condition `b`. -/
theorem countP_obj {cK cO : Event → Bool} {es : List Event} {b : Bool}
    (h : ∀ x ∈ es, cO x = (cK x && b)) : es.countP cO = if b then es.countP cK else 0 := by
  cases b with
  | true =>
    refine List.countP_congr fun x hx => ?_
    rw [h x hx, Bool.and_true]
  | false =>
    refine List.countP_eq_zero.mpr fun x hx => ?_
    rw [h x hx, Bool.and_false]
    simp

/-- Equal counts over two prefixes: no event of the class in between. -/
theorem none_between (c : Event → Bool) {j k i : Nat} {e : Event}
    (h : ((X.tr g).take j).countP c = ((X.tr g).take k).countP c) (hji : j ≤ i) (hik : i < k)
    (he : X.get (g, i) = some e) : c e = false := by
  have h1 := V5.Core.countP_take_mono c (X.tr g) hji
  have h2 := V5.Core.countP_take_mono c (X.tr g) (show i + 1 ≤ k by omega)
  have h3 := count_snoc c he
  cases hc : c e with
  | false => rfl
  | true =>
    rw [hc] at h3
    simp only [↓reduceIte] at h3
    omega

theorem okPoll_isOkPoll {m : Loc} {e : Event} (h : okPoll m e = true) : isOkPoll e = true := by
  obtain ⟨pc, kd⟩ := e
  cases kd with
  | wait m' q ok acq sc =>
    cases ok with
    | false => cases h
    | true => rfl
  | _ => cases h

theorem arrivesOn_isArr {m : Loc} {e : Event} (h : arrivesOn m e = true) : isArr e = true := by
  obtain ⟨pc, kd⟩ := e
  cases kd <;> first | rfl | cases h

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
  (hg : g < L.threads)
include hpre hX hg

open Classical in
/-- **A position where the exit condition holds has a first one at or before it.** -/
theorem out_first {j : Nat} {s0 : D} (hσ : Frame.stateAt (code L) X g j = some (some s0))
    (ho : Out P X g j s0) : ∃ j0 ≤ j, FirstOut P L X g j0 := by
  have hex : ∃ j, ∃ s, Frame.stateAt (code L) X g j = some (some s) ∧ Out P X g j s :=
    ⟨j, s0, hσ, ho⟩
  obtain ⟨s1, hσ1, ho1⟩ := Nat.find_spec hex
  have hle : Nat.find hex ≤ j := Nat.find_min' hex ⟨s0, hσ, ho⟩
  have hlen : Nat.find hex ≤ (X.tr g).length := by
    by_contra hgt
    have hlt : (X.tr g).length < Nat.find hex := by omega
    refine Nat.find_min hex hlt ⟨s1, ?_, ?_⟩
    · rw [← Frame.stateAt_of_le (by omega : (X.tr g).length ≤ Nat.find hex)]
      exact hσ1
    · refine ⟨ho1.1, ?_⟩
      have h2 := ho1.2
      rwa [List.take_of_length_le (by omega), ← List.take_length (l := X.tr g)] at h2
  refine ⟨Nat.find hex, hle, s1, hσ1, ho1, fun i hi si hσi => ?_⟩
  rcases startup_inv hpre hX hg (by omega) hσi with hI | ⟨j', hj', s', h1, h2⟩
  · exact hI
  · exact absurd ⟨s', h1, h2⟩ (Nat.find_min hex (show j' < Nat.find hex by omega))

/-- A thread that has left the phase left it at a first position. -/
theorem left_first {k : Nat} (h : Left P L X g k) : ∃ j ≤ k, FirstOut P L X g j := by
  obtain ⟨j, hj, s0, hσ, ho⟩ := h
  obtain ⟨j0, hj0, hf⟩ := out_first hpre hX hg hσ ho
  exact ⟨j0, by omega, hf⟩

/-- **The invariant of the startup phase, with the first exit**: before each event of a
launched thread its machine is inside the phase, or the thread left the phase at a first
position at or before this one. -/
theorem startup_first {k : Nat} {s : D} (hk : k < (X.tr g).length)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) :
    Inv P X g k s ∨ ∃ j ≤ k, FirstOut P L X g j := by
  rcases startup_inv hpre hX hg hk hσ with h | h
  · exact .inl h
  · exact .inr (left_first hpre hX hg h)

/-- **Every event before the first exit is the closed-form event of a position of the
phase**, with the position's ledger before it. -/
theorem first_event {j i : Nat} {e : Event} (hf : FirstOut P L X g j) (hi : i < j)
    (he : X.get (g, i) = some e) :
    ∃ pos, Ev P L g pos e ∧ ledOf ((X.tr g).take i) = led g pos := by
  obtain ⟨s0, hσ0, -, hinv⟩ := hf
  obtain ⟨si, hσi⟩ := followed_of_le hσ0 (show i ≤ j by omega)
  obtain ⟨pos, hr, hl⟩ := hinv i hi si hσi
  obtain ⟨site, w, p, x⟩ := si
  obtain rfl : site = pos.site := hr.site
  obtain ⟨t, ins, o, hat, -, hc, hf⟩ := Frame.fired_site (sounds hpre) hX he hσi
  exact ⟨pos, ev_full hpre hg pos hr hat hc hf, hl⟩

/-- **At the first exit, a class that contains no closed-form event of the phase has count
0.** -/
theorem first_count_zero {j : Nat} (hf : FirstOut P L X g j) (c : Event → Bool)
    (hc : ∀ pos e, Ev P L g pos e → c e = false) : ((X.tr g).take j).countP c = 0 := by
  refine List.countP_eq_zero.mpr fun x hx => ?_
  obtain ⟨i, hi, hxi⟩ := mem_take hx
  obtain ⟨pos, hev, -⟩ := first_event hpre hX hg hf hi hxi
  rw [hc pos x hev]
  simp

/-- **At the first exit, a class that contains no event of the nine kinds of the phase has
count 0.** -/
theorem first_kind_zero {j : Nat} (hf : FirstOut P L X g j) (c : Event → Bool)
    (hc : ∀ e, phaseKind e.kind = true → c e = false) : ((X.tr g).take j).countP c = 0 :=
  first_count_zero hpre hX hg hf c fun _ e hev => hc e hev.phaseKind

/-- No named barrier (`bar.sync 8`) before the first exit. -/
theorem first_named_zero {j : Nat} (hf : FirstOut P L X g j) :
    ((X.tr g).take j).countP (Execution.isBarId 8) = 0 := by
  refine first_count_zero hpre hX hg hf _ fun pos e hev => ?_
  rcases pos with j | j | j | j | j | j | _ | j | _ <;> simp only [Ev] at hev
  · obtain ⟨inst, ld, rfl⟩ := hev
    rfl
  · obtain ⟨v, ok, rfl⟩ := hev
    rfl
  · subst hev
    rfl
  · subst hev
    rfl
  · subst hev
    rfl
  · obtain ⟨i, hi, bs, hbs, rfl⟩ := hev
    rfl
  · subst hev
    rfl
  · subst hev
    rfl
  · obtain ⟨ok, rfl⟩ := hev
    rfl

/-- No matrix event before the first exit. -/
theorem first_matrix_zero {j : Nat} (hf : FirstOut P L X g j) :
    ((X.tr g).take j).countP isMatrix = 0 := by
  refine first_kind_zero hpre hX hg hf _ ?_
  rintro ⟨pc, kd⟩ h
  cases kd <;> first | rfl | cases h

/-- No tensor store before the first exit. -/
theorem first_tensorStore_zero {j : Nat} (hf : FirstOut P L X g j) :
    ((X.tr g).take j).countP isTensorStore = 0 := by
  refine first_kind_zero hpre hX hg hf _ ?_
  rintro ⟨pc, kd⟩ h
  cases kd <;> first | rfl | cases h

/-- No bulk-group commit before the first exit. -/
theorem first_commit_zero {j : Nat} (hf : FirstOut P L X g j) :
    ((X.tr g).take j).countP isCommit = 0 := by
  refine first_kind_zero hpre hX hg hf _ ?_
  rintro ⟨pc, kd⟩ h
  cases kd <;> first | rfl | cases h

/-- **The counts per mbarrier at the first exit**, as conditions on the mbarrier's location:
the phase's only successful poll, arrival and load issues are on the state barrier of the
thread's block. -/
theorem first_obj_counts {j : Nat} (hf : FirstOut P L X g j) (m : Loc) :
    let m0 : Loc := ⟨.shared, g / L.block, P.sharedBase + 98384⟩
    okPolls m ((X.tr g).take j) = (if decide (m0 = m) then 1 else 0) ∧
      arrivals m ((X.tr g).take j) =
        (if decide (m0 = m) then (if tid g = 128 then 1 else 0) else 0) ∧
      ((X.tr g).take j).countP (issuesTo m) =
        (if decide (m0 = m) then (if tid g = 128 then 16 else 0) else 0) := by
  intro m0
  obtain ⟨s0, hσ0, ho, hinv⟩ := id hf
  have hpolls : ((X.tr g).take j).countP isOkPoll = 1 := congrArg Led.polls ho.2
  have harrs : ((X.tr g).take j).countP isArr = if tid g = 128 then 1 else 0 :=
    congrArg Led.arrs ho.2
  have hiss : ((X.tr g).take j).countP isIssue = if tid g = 128 then 16 else 0 :=
    congrArg Led.issues ho.2
  refine ⟨?_, ?_, ?_⟩
  · have h := countP_obj (cK := isOkPoll) (cO := okPoll m) (es := (X.tr g).take j)
      (b := decide (m0 = m)) fun x hx => by
        obtain ⟨i, hi, hxi⟩ := mem_take hx
        obtain ⟨pos, hev, -⟩ := first_event hpre hX hg hf hi hxi
        rcases pos with j | j | j | j | j | j | _ | j | _ <;> simp only [Ev] at hev
        · obtain ⟨inst, ld, rfl⟩ := hev
          rfl
        · obtain ⟨v, ok, rfl⟩ := hev
          rfl
        · subst hev
          rfl
        · subst hev
          rfl
        · subst hev
          rfl
        · obtain ⟨i', hi', bs, hbs, rfl⟩ := hev
          rfl
        · subst hev
          rfl
        · subst hev
          rfl
        · obtain ⟨ok, rfl⟩ := hev
          rw [okPoll_wait rfl]
          cases ok <;> rfl
    rw [okPolls, V5.okPolls, h, hpolls]
  · have h := countP_obj (cK := isArr) (cO := arrivesOn m) (es := (X.tr g).take j)
      (b := decide (m0 = m)) fun x hx => by
        obtain ⟨i, hi, hxi⟩ := mem_take hx
        obtain ⟨pos, hev, -⟩ := first_event hpre hX hg hf hi hxi
        rcases pos with j | j | j | j | j | j | _ | j | _ <;> simp only [Ev] at hev
        · obtain ⟨inst, ld, rfl⟩ := hev
          rfl
        · obtain ⟨v, ok, rfl⟩ := hev
          rfl
        · subst hev
          rfl
        · subst hev
          rfl
        · subst hev
          rfl
        · obtain ⟨i', hi', bs, hbs, rfl⟩ := hev
          rfl
        · subst hev
          rw [arrivesOn_arrive rfl]
          rfl
        · subst hev
          rfl
        · obtain ⟨ok, rfl⟩ := hev
          rfl
    rw [arrivals, h, harrs]
  · have h := countP_obj (cK := isIssue) (cO := issuesTo m) (es := (X.tr g).take j)
      (b := decide (m0 = m)) fun x hx => by
        obtain ⟨i, hi, hxi⟩ := mem_take hx
        obtain ⟨pos, hev, -⟩ := first_event hpre hX hg hf hi hxi
        rcases pos with j | j | j | j | j | j | _ | j | _ <;> simp only [Ev] at hev
        · obtain ⟨inst, ld, rfl⟩ := hev
          rfl
        · obtain ⟨v, ok, rfl⟩ := hev
          rfl
        · subst hev
          rfl
        · subst hev
          rfl
        · subst hev
          rfl
        · obtain ⟨i', hi', bs, hbs, rfl⟩ := hev
          rfl
        · subst hev
          rfl
        · subst hev
          rw [V5.Domain.issuesTo_tensorIssue]
          rfl
        · obtain ⟨ok, rfl⟩ := hev
          rfl
    rw [h, hiss]

/-- **The counts per mbarrier at a position where the exit condition holds**: for every
mbarrier `b` of the thread's block, one successful poll of the state barrier and none of the
others; in the load leader (thread 128 of the block) one arrival on the state barrier and 16
loads completing on it, and none of either on the others or in the other threads. -/
theorem out_bar_counts {j : Nat} {s0 : D}
    (hσ : Frame.stateAt (code L) X g j = some (some s0)) (ho : Out P X g j s0) (b : Bar) :
    okPolls (b.loc L (g / L.block)) ((X.tr g).take j) = (if b = .state then 1 else 0) ∧
      arrivals (b.loc L (g / L.block)) ((X.tr g).take j) =
        (if b = .state ∧ tid g = 128 then 1 else 0) ∧
      ((X.tr g).take j).countP (issuesTo (b.loc L (g / L.block))) =
        (if b = .state ∧ tid g = 128 then 16 else 0) := by
  obtain ⟨j0, hj0, hf⟩ := out_first hpre hX hg hσ ho
  obtain ⟨s1, hσ1, ho1, -⟩ := id hf
  have hled : ledOf ((X.tr g).take j0) = ledOf ((X.tr g).take j) := ho1.2.trans ho.2.symm
  obtain ⟨h1, h2, h3⟩ := first_obj_counts hpre hX hg hf (b.loc L (g / L.block))
  have hb : decide ((⟨.shared, g / L.block, P.sharedBase + 98384⟩ : Loc) =
      b.loc L (g / L.block)) = decide (b = .state) := by
    have hst : (⟨.shared, g / L.block, P.sharedBase + 98384⟩ : Loc) =
        Bar.state.loc L (g / L.block) := by
      simp only [Bar.loc, Bar.off, hpre.sharedBase]
    rw [hst]
    by_cases hbs : b = .state
    · subst hbs
      simp
    · have : Bar.state.loc L (g / L.block) ≠ b.loc L (g / L.block) :=
        fun h => hbs (Bar.loc_inj h).1.symm
      simp [hbs, this]
  rw [hb] at h1 h2 h3
  -- between the first exit and `j` the ledger by kind does not change
  have e1 : ((X.tr g).take j).countP (okPoll (b.loc L (g / L.block))) =
      ((X.tr g).take j0).countP (okPoll (b.loc L (g / L.block))) :=
    countP_take_eq _ hj0 fun i e h1 h2 he => by
      have := none_between isOkPoll (congrArg Led.polls hled) h1 h2 he
      cases hc : okPoll (b.loc L (g / L.block)) e with
      | false => rfl
      | true => rw [okPoll_isOkPoll hc] at this; cases this
  have e2 : ((X.tr g).take j).countP (arrivesOn (b.loc L (g / L.block))) =
      ((X.tr g).take j0).countP (arrivesOn (b.loc L (g / L.block))) :=
    countP_take_eq _ hj0 fun i e h1 h2 he => by
      have := none_between isArr (congrArg Led.arrs hled) h1 h2 he
      cases hc : arrivesOn (b.loc L (g / L.block)) e with
      | false => rfl
      | true => rw [arrivesOn_isArr hc] at this; cases this
  have e3 : ((X.tr g).take j).countP (issuesTo (b.loc L (g / L.block))) =
      ((X.tr g).take j0).countP (issuesTo (b.loc L (g / L.block))) :=
    countP_take_eq _ hj0 fun i e h1 h2 he => by
      have := none_between isIssue (congrArg Led.issues hled) h1 h2 he
      cases hc : issuesTo (b.loc L (g / L.block)) e with
      | false => rfl
      | true => rw [issuesTo_isIssue hc] at this; cases this
  refine ⟨?_, ?_, ?_⟩
  · have h1' : ((X.tr g).take j0).countP (okPoll (b.loc L (g / L.block))) = _ := h1
    rw [okPolls, V5.okPolls, e1, h1']
    simp
  · have h2' : ((X.tr g).take j0).countP (arrivesOn (b.loc L (g / L.block))) = _ := h2
    rw [arrivals, e2, h2']
    by_cases hbs : b = .state <;> by_cases ht : tid g = 128 <;> simp [hbs, ht]
  · rw [e3, h3]
    by_cases hbs : b = .state <;> by_cases ht : tid g = 128 <;> simp [hbs, ht]

end

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Startup

end
end

section

public section

/-! # The startup share of the progress contract

`Proof/Schedule/Defs.lean: RefProgress` is what the progress instance needs from the
reference layer about a followed state `d` of a thread and the counts over its earlier events.
This file proves the part of the startup phase's share that follows from the ledger and the
closed-form events. The statements do not import the progress files: each is in the terms the
field unfolds to (the field and the unfolding are named in the docstring), for a state that
satisfies the phase invariant `Inv` or, where it matters, the exit condition `Out`.

* `bar0_startup`, `bar0_out`: field `bar0`. The thread's `bar.sync 0` count is the number of
  the nine `bar.sync 0` instructions below the state's instruction (`bar0Of d.site.pc`
  unfolded: `(bar0Pcs.filter (· < pc)).length`); `led_bar0` is that fact about positions.
* `collAt_startup`: field `collAt`. A state at an election or a shuffle is at a collective
  position of the thread's own warp (`collPcs (g % L.block / 32)` unfolded, with `warp g`).
* `poll_startup`: field `poll` at the poll of instruction 384: the thread has no successful
  poll of the state barrier of its block behind it (`roundOf .state _ = 0`), and every wait
  event the state fires is on that barrier with parity 0 (`Bar.state.delta = 0`).
* `barStep_startup`: field `barStep` for the three barriers of the phase: the state is at
  sub-step 0 and the next state is at a later instruction. (The tile index is 0 on both
  sides: both instructions are at most 387.)
* `arrState_startup`: field `arrState` for the states of the phase past instruction 379 and at
  the exit: the load leader has one arrival on, and 16 loads completing on, the state barrier.
* `inv_next`: one step from a state of the phase (with the extended invariant `InvE`): the
  successor along the thread's event is a state that is in the phase or is its exit (no
  hypothesis on the trace length).

* `coll_startup`: field `coll`, for a state with the extended invariant `InvE` or the extended
  exit condition `OutE` (`Shfl.lean: startup_invE` gives one of them at every followed state):
  the thread's shuffles and elections are the collective positions of its warp (`collList`,
  the body of `collPcs`) below the state's instruction. The step lemmas prove the election
  count next to the ledger (`Steps.lean: elects`, third conjunct of `Succ`).

* `left_dec_startup`: field `left_dec` for a step from a state of the phase, with the measure
  `leftOf P g : D → Nat` (`Trace.lean`; `400 - pc` plus 100 per sequence the scan's loop of
  eight still has to scan); `leftOf_exit` (13 at the exit state) and `leftOf_le` (at most
  `400 + 100 N` at every state, for the premise `init`). The global measure is
  `E + leftOf P g d` on the states of this phase, with `E + 13` at least the measure the next
  phase gives the exit state.

* `collShape_startup`, `collTmpl_startup`, `collKind_startup`: fields `collShape` and
  `collKind`, with `F (c, w) n := collShapeAt w n` (the instruction and the static part of the
  `n`-th collective of a warp: a full-mask election, or `shfl.sync.idx` with lane operand 0
  and clamp 31) and `collShapeAt_full`. All collective sites of the kernel are in this phase.
  `startup_invE_le` gives the extended invariant at a thread's last state too. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Startup
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32 PTX.Kernels.FlashKdaFwd.Frame
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Protocol
open PTX.Kernels.FlashKdaFwd.Recurrence

noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}

/-- **The `bar.sync 0` count of a position** is the number of `bar.sync 0` instructions below
the position's instruction. -/
theorem led_bar0 (g : Nat) (pos : Pos) :
    (led g pos).bars = (bar0Pcs.filter (· < pos.site.pc)).length := by
  rcases pos with j | j | j | j | j | j | _ | j | _ <;> (try fin_cases j) <;> rfl

theorem ledExit_bar0 (g : Nat) :
    (ledExit g).bars = (bar0Pcs.filter (· < (Site.fenceProxy 0).pc)).length := rfl

/-- More `bar.sync 0` instructions below an instruction: a later instruction. -/
theorem bar0_lt {p p' : Nat}
    (h : (bar0Pcs.filter (· < p)).length < (bar0Pcs.filter (· < p')).length) : p < p' := by
  by_contra hle
  have hsub : List.Sublist (bar0Pcs.filter (· < p')) (bar0Pcs.filter (· < p)) :=
    List.monotone_filter_right _ fun a ha => by
      simp only [decide_eq_true_eq] at ha ⊢
      omega
  have := hsub.length_le
  omega

/-- The position of a state with three `bar.sync 0` behind it is the poll. -/
theorem led_bars3 {pos : Pos} (h : 3 ≤ (led g pos).bars) : pos = .wait := by
  rcases pos with j | j | j | j | j | j | _ | j | _ <;> (try fin_cases j) <;>
    first | rfl | (exfalso; rw [led_bar0] at h; revert h; decide)

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
  (hg : g < L.threads)
include hpre hX hg

omit hpre hX hg in
/-- **`RefProgress.bar0` for a state of the phase.** -/
theorem bar0_startup {k : Nat} {s : D} (hI : Inv P X g k s) :
    ((X.tr g).take k).countP (Execution.isBarId 0) =
      (bar0Pcs.filter (· < s.site.pc)).length := by
  obtain ⟨pos, hr, hl⟩ := hI
  have h1 : ((X.tr g).take k).countP (Execution.isBarId 0) = (led g pos).bars :=
    congrArg Led.bars hl
  rw [h1, led_bar0, hr.site]

omit hpre hX hg in
/-- **`RefProgress.bar0` at the exit of the phase.** -/
theorem bar0_out {k : Nat} {s : D} (ho : Out P X g k s) :
    ((X.tr g).take k).countP (Execution.isBarId 0) =
      (bar0Pcs.filter (· < s.site.pc)).length := by
  have h1 : ((X.tr g).take k).countP (Execution.isBarId 0) = (ledExit g).bars :=
    congrArg Led.bars ho.2
  rw [h1, ledExit_bar0, ho.1.site]

omit hpre hX hg in
/-- **`RefProgress.collAt` for a state of the phase**: a state at an election or a shuffle is
at a collective position of its thread's warp: warp 0 alone is at the elections 61 and 93, the
load warp alone at the election 32. -/
theorem collAt_startup {k : Nat} {s : D} (hI : Inv P X g k s)
    (hc : (∃ j, s.site = .elect j) ∨ ∃ j, s.site = .shfl j) :
    s.site.pc ∈ (if warp g = 0 then [48, 52, 55, 61, 87, 93, 312]
      else if warp g = 4 then [32, 48, 52, 55, 87, 312] else [48, 52, 55, 87, 312]) := by
  obtain ⟨pos, hr, -⟩ := hI
  have hsite := hr.site
  have hpos := hr.pos
  rw [hsite]
  rcases pos with j | j | j | j | j | j | _ | j | _
  · fin_cases j <;> simp only [AtPos, finVal] at hpos
    · rw [ite_eq_right (by omega), ite_eq_left hpos.1]
      decide
    · split_ifs <;> decide
    · rw [ite_eq_left hpos.2.1]
      decide
    · rw [ite_eq_left hpos.2.2.1]
      decide
    · split_ifs <;> decide
  · fin_cases j <;> split_ifs <;> decide
  all_goals
    exfalso
    rw [hsite] at hc
    rcases hc with ⟨j', h⟩ | ⟨j', h⟩ <;> cases h

/-- The shuffles before the next position of a state of the phase are at most three. -/
theorem shfls_succ {k : Nat} {s : D} {e : Event} (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k s) :
    ((X.tr g).take (k + 1)).countP Execution.isShfl ≤ 3 := by
  obtain ⟨pos, hr, hl⟩ := hI
  have h1 : ((X.tr g).take k).countP Execution.isShfl = (led g pos).shfls :=
    congrArg Led.shfls hl
  have h2 := count_snoc Execution.isShfl he
  have h4 := led_shfls_le g pos
  cases hsh : Execution.isShfl e with
  | false =>
    rw [hsh] at h2
    simp only [Bool.false_eq_true, ↓reduceIte] at h2
    omega
  | true =>
    obtain ⟨pc, md, a, b, c, v, ok, rfl⟩ :
        ∃ pc md a b c v ok, e = ⟨pc, .shfl md a b c v ok⟩ := by
      obtain ⟨pc, kd⟩ := e
      cases kd <;> first | exact ⟨_, _, _, _, _, _, _, rfl⟩ | cases hsh
    obtain ⟨site, w, p, x⟩ := s
    obtain rfl : site = pos.site := hr.site
    obtain ⟨t, ins, o, hat, -, hc, hf⟩ := Frame.fired_site (sounds hpre) hX he hσ
    have hev := ev_full hpre hg pos hr hat hc hf
    rcases pos with j | j | j | j | j | j | _ | j | _ <;>
      simp only [Ev, Event.mk.injEq, reduceCtorEq, and_false, exists_false, exists_const,
        false_and] at hev
    rw [led_shfl] at h1
    simp only [Execution.isShfl, ↓reduceIte] at h2
    have := j.isLt
    omega

/-- **One step from a state of the phase**: the machine's successor along the thread's event
is the state before the next event, and it is in the phase or is the exit of the phase. -/
theorem inv_next {k : Nat} {s : D} {e : Event} (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : InvE P X g k s) :
    ∃ s', Frame.stateAt (code L) X g (k + 1) = some (some s') ∧
      (InvE P X g (k + 1) s' ∨ OutE P X g (k + 1) s') := by
  have hC := sounds hpre
  have hret := retEv_upto hpre hX
    (shfl_first hpre hC hX hg (shfls_succ hpre hX hg he hσ hI.inv)) (Nat.lt_succ_self k) he
  obtain ⟨hub, s', hn⟩ := startup_ok hpre hC hX hg he hσ hI.inv hret
  obtain ⟨t, ins, o, hat, -, hc, hf⟩ := Frame.fired_site hC hX he hσ
  refine ⟨s', ?_, inv_step hpre hg k e s s' t ins o he hI hat hc hf hub hret hn⟩
  rw [Frame.stateAt_succ he, hσ]
  exact hn

/-- **`RefProgress.barStep` for the three barriers of the phase**: a barrier event is fired at
sub-step 0 and the next state is at a later instruction. -/
theorem barStep_startup {k pc bid : Nat} {cnt : Option Nat} {m : BarMode} {s s' : D}
    (hE : InvE P X g k s) (hσ : Frame.stateAt (code L) X g k = some (some s))
    (he : X.get (g, k) = some ⟨pc, .bar bid cnt m⟩)
    (hσ' : Frame.stateAt (code L) X g (k + 1) = some (some s')) :
    s.site.sub = 0 ∧ s.site.pc < s'.site.pc := by
  have hI := hE.inv
  obtain ⟨s2, hσ2, hnext⟩ := inv_next hpre hX hg he hσ hE
  have hs2 : s2 = s' := Option.some.inj (Option.some.inj (hσ2.symm.trans hσ'))
  rw [hs2] at hnext
  have hsub : s.site.sub = 0 := by
    rcases bar_startup hpre hX hg he hσ with ⟨-, -, -, j, -, -⟩ | h
    · obtain ⟨pos, hr, hl⟩ := id hI
      obtain ⟨site, w, p, x⟩ := s
      obtain rfl : site = pos.site := hr.site
      obtain ⟨t, ins, o, hat, -, hc, hf⟩ := Frame.fired_site (sounds hpre) hX he hσ
      have hev := ev_full hpre hg pos hr hat hc hf
      rcases pos with j | j | j | j | j | j | _ | j | _ <;>
        simp only [Ev, Event.mk.injEq, reduceCtorEq, and_false, exists_false, exists_const,
          false_and] at hev
      rfl
    · exact absurd h hI.not_left
  refine ⟨hsub, bar0_lt ?_⟩
  have h0 := bar0_startup hI
  have hid : bid = 0 := by
    rcases bar_startup hpre hX hg he hσ with ⟨h, -⟩ | h
    · exact h
    · exact absurd h hI.not_left
  subst hid
  have h1 := count_snoc (Execution.isBarId 0) he
  have h2 : ((X.tr g).take (k + 1)).countP (Execution.isBarId 0) =
      (bar0Pcs.filter (· < s'.site.pc)).length := by
    rcases hnext with h | h
    · exact bar0_startup h.inv
    · exact bar0_out h.1
  have h3 : Execution.isBarId 0 (⟨pc, .bar 0 cnt m⟩ : Event) = true := by
    simp [Execution.isBarId]
  rw [h3] at h1
  simp only [↓reduceIte] at h1
  omega

omit hX in
/-- **`RefProgress.poll` at the poll of the phase** (instruction 384): the polled mbarrier is
the state barrier of the thread's block; the thread has no successful poll of it behind it;
every wait event the state fires is on that barrier, with parity 0. -/
theorem poll_startup {k : Nat} {s : D} {j : Fin 10} (hI : Inv P X g k s)
    (hs : s.site = .mbarWait j) :
    okPolls (Bar.state.loc L (g / L.block)) ((X.tr g).take k) = 0 ∧
      ∀ {t : TState} {ins : Instr} {e : Event} {o : Option TState},
        (code L g).AtD s t → kernel.code[s.site.pc]? = some ins →
        Fires s.site.pc (eventTmpl Assumptions.all L g t ins.op) e o →
        ∀ l q ok acq sc, e.kind = .wait l q ok acq sc →
          l = Bar.state.loc L (g / L.block) ∧ q = 0 := by
  have hstate : Bar.state.loc L (g / L.block) = ⟨.shared, g / L.block, P.sharedBase + 98384⟩ := by
    simp only [Bar.loc, Bar.off, hpre.sharedBase]
  obtain ⟨pos, hr, hl⟩ := hI
  obtain ⟨site, w, p, x⟩ := s
  obtain rfl : site = pos.site := hr.site
  have hpos : pos = .wait := by
    rcases pos with j' | j' | j' | j' | j' | j' | _ | j' | _ <;> first | rfl | cases hs
  subst hpos
  refine ⟨okPolls_zero (congrArg Led.polls hl), ?_⟩
  intro t ins e o hat hc hf l q ok acq sc hk
  obtain ⟨ok', rfl⟩ := ev_full hpre hg .wait hr hat hc hf
  cases hk
  exact ⟨hstate.symm, rfl⟩

/-- Inside the phase every arrival made so far is on the state barrier: the count by object
is the ledger's count by kind. -/
theorem arrivals_state {k : Nat} {s : D} (hσ : Frame.stateAt (code L) X g k = some (some s))
    (hI : Inv P X g k s) :
    arrivals ⟨.shared, g / L.block, P.sharedBase + 98384⟩ ((X.tr g).take k) =
      ((X.tr g).take k).countP isArr := by
  refine List.countP_congr fun x hx => ?_
  obtain ⟨i, hi, hxi⟩ := mem_take hx
  obtain ⟨si, hσi⟩ := followed_of_le hσ (show i ≤ k by omega)
  rcases event_at hpre hX hg hxi hσi with ⟨pos, -, -, hev⟩ | hleft
  · rcases pos with j | j | j | j | j | j | _ | j | _ <;> simp only [Ev] at hev
    · obtain ⟨inst, ld, rfl⟩ := hev
      simp [arrivesOn, sourceArrive, isArr]
    · obtain ⟨v, ok, rfl⟩ := hev
      simp [arrivesOn, sourceArrive, isArr]
    · subst hev
      simp [arrivesOn, sourceArrive, isArr]
    · subst hev
      simp [arrivesOn, sourceArrive, isArr]
    · subst hev
      simp [arrivesOn, sourceArrive, isArr]
    · obtain ⟨i', hi', bs, hbs, rfl⟩ := hev
      simp [arrivesOn, sourceArrive, isArr]
    · subst hev
      simp [arrivesOn, sourceArrive, isArr]
    · subst hev
      simp [arrivesOn, sourceArrive, isArr]
    · obtain ⟨ok, rfl⟩ := hev
      simp [arrivesOn, sourceArrive, isArr]
  · exact absurd (hleft.mono (by omega)) hI.not_left

/-- **`RefProgress.arrState` for the states of the phase and its exit**: the load leader past
its third `bar.sync 0` (instruction 379) has arrived on the state barrier and issued the 16
loads of the initial state. -/
theorem arrState_startup {k : Nat} {s : D} (hσ : Frame.stateAt (code L) X g k = some (some s))
    (hI : Inv P X g k s ∨ Out P X g k s) (hgl : g = loadLeader L (g / L.block))
    (hpc : 379 < s.site.pc) :
    1 ≤ arrivals (Bar.state.loc L (g / L.block)) ((X.tr g).take k) ∧
      16 ≤ ((X.tr g).take k).countP (issuesTo (Bar.state.loc L (g / L.block))) := by
  have hstate : Bar.state.loc L (g / L.block) = ⟨.shared, g / L.block, P.sharedBase + 98384⟩ := by
    simp only [Bar.loc, Bar.off, hpre.sharedBase]
  have ht : tid g = 128 := by
    have hb := hpre.block
    unfold tid
    rw [hgl]
    simp only [loadLeader, thr, hb]
    omega
  rcases hI with hI | ho
  · obtain ⟨pos, hr, hl⟩ := id hI
    have hb3 : 3 ≤ (led g pos).bars := by
      rw [led_bar0, ← hr.site]
      have : List.Sublist (bar0Pcs.filter (· < 380)) (bar0Pcs.filter (· < s.site.pc)) :=
        List.monotone_filter_right _ fun a ha => by
          simp only [decide_eq_true_eq] at ha ⊢
          omega
      exact this.length_le
    obtain rfl := led_bars3 hb3
    have h1 : ((X.tr g).take k).countP isArr = 1 := by
      have h : ((X.tr g).take k).countP isArr = (led g .wait).arrs := congrArg Led.arrs hl
      rw [h]
      simp [led, ht]
    have h2 : ((X.tr g).take k).countP isIssue = 16 := by
      have h : ((X.tr g).take k).countP isIssue = (led g .wait).issues :=
        congrArg Led.issues hl
      rw [h]
      simp [led, ht]
    rw [hstate, arrivals_state hpre hX hg hσ hI, issues_state hpre hX hg hσ hI, h1, h2]
    exact ⟨le_rfl, le_rfl⟩
  · obtain ⟨-, h2, h3⟩ := out_bar_counts hpre hX hg hσ ho .state
    rw [h2, h3]
    simp [ht]

end

/-! ### The warp collectives: field `coll` -/

/-- The positions of the warp collectives of a warp, in program order (the body of
`Schedule/Defs.lean: collPcs`): warp 0 also elects the lane that initializes the mbarriers
(61, 93), the load warp first elects the load leader (32). -/
@[expose]
def collList (w : Nat) : List Nat :=
  if w = 0 then [48, 52, 55, 61, 87, 93, 312]
  else if w = 4 then [32, 48, 52, 55, 87, 312]
  else [48, 52, 55, 87, 312]

theorem w0_eq (g : Nat) : w0 g = if warp g = 0 then 1 else 0 := by
  have h1 := tid_eq g
  have h2 := lane_lt g
  unfold w0
  split_ifs <;> first | rfl | omega

theorem w4_eq (g : Nat) : w4 g = if warp g = 4 then 1 else 0 := by
  have h1 := tid_eq g
  have h2 := lane_lt g
  unfold w4
  split_ifs <;> first | rfl | omega

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- **The shuffles and elections of a position** are the collective positions of the thread's
warp below the position's instruction (the role facts of the position decide the warp where
only one warp reaches it). -/
theorem led_coll {pos : Pos} {d : D} (h : AtPos P g pos d) :
    (led g pos).shfls + elects g pos =
      ((collList (warp g)).filter (· < pos.site.pc)).length := by
  have h1 := tid_eq g
  have h2 := lane_lt g
  have h3 := warp_lt g
  rcases pos with j | j | j | j | j | j | _ | j | _ <;> (try fin_cases j) <;>
    simp only [AtPos, finVal] at h <;>
    simp only [led, elects, finVal, w0_eq, w4_eq, collList] <;>
    (by_cases hw0 : warp g = 0
     · simp only [hw0, ↓reduceIte]
       first | rfl | decide | (exfalso; omega)
     · by_cases hw4 : warp g = 4
       · simp only [hw4, ↓reduceIte]
         first | rfl | decide | (exfalso; omega)
       · simp only [hw0, hw4, ↓reduceIte]
         first | rfl | decide | (exfalso; omega))

/-- The same at the exit: all collectives of the warp. -/
theorem ledExit_coll (g : Nat) :
    3 + electsExit g = ((collList (warp g)).filter (· < (Site.fenceProxy 0).pc)).length := by
  simp only [electsExit, w0_eq, w4_eq, collList]
  by_cases hw0 : warp g = 0
  · simp only [hw0, ↓reduceIte]
    rfl
  · by_cases hw4 : warp g = 4
    · simp only [hw4, ↓reduceIte]
      rfl
    · simp only [hw0, hw4, ↓reduceIte]
      rfl

/-- **`RefProgress.coll` for a state of the phase and for its exit** (`collOf (g % L.block /
32) d.site.pc` unfolded, with `warp g`): the thread's shuffles and elections before the
position are the collective positions of its warp below the state's instruction. -/
theorem coll_startup {k : Nat} {s : D} (hI : InvE P X g k s ∨ OutE P X g k s) :
    ((X.tr g).take k).countP V5.Progress.isWarpColl =
      ((collList (warp g)).filter (· < s.site.pc)).length := by
  rcases hI with ⟨pos, hr, -, hc⟩ | ⟨ho, hc⟩
  · rw [hc, led_coll hr.pos, hr.site]
  · rw [hc, ledExit_coll, ho.1.site]

/-! ### The counted events left: field `left_dec` -/

/-- **`RefProgress.left_dec` for a step from a state of the phase**, with the measure
`leftOf P g` of `Trace.lean` (a function of the state): a counted event lowers it, a failed
poll does not raise it. The successor `s'` is a state of the phase or its exit state. -/
theorem left_dec_startup (hpre : Pre P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) (hg : g < L.threads) {k : Nat}
    {s s' : D} {e : Event} (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P X g k s)
    (hn : Thread.next L g s e = some (some s')) :
    leftOf P g s' + (if e.counts = true then 1 else 0) ≤ leftOf P g s := by
  have hC := sounds hpre
  have hret := retEv_upto hpre hX
    (shfl_first hpre hC hX hg (shfls_succ hpre hX hg he hσ hI)) (Nat.lt_succ_self k) he
  obtain ⟨t, ins, o, hat, -, hc, hf⟩ := Frame.fired_site hC hX he hσ
  exact left_step hpre hg k e s s' t ins o hI hat hc hf hret hn

/-- The measure of the exit state of the phase (the proxy fence at instruction 387) is 13:
the next phase continues from there. -/
theorem leftOf_exit {s : D} (h : Exit P g s) : leftOf P g s = 13 := by
  obtain ⟨site, w, p, x⟩ := s
  obtain rfl : site = .fenceProxy 0 := h.site
  rfl

/-- **A bound on the measure of every state**, in particular of the first one (the premise
`init` of the termination bound): at most `400 + 100 N` for `N` sequences. -/
theorem leftOf_le (hpre : Pre P L mem0) (d : D) : leftOf P g d ≤ 400 + 100 * P.sequences := by
  have h := seqOf_lt hpre g
  unfold leftOf
  split_ifs <;> omega

/-! ### The static parts of the warp collectives: fields `collShape`, `collKind` -/

/-- **The instruction and the static part of the `n`-th warp collective of a thread of warp
`w`**: the shuffles (48, 55, 87) are `shfl.sync.idx` with lane operand 0 and clamp 31, the
others elections over the full mask. With `F (c, w) n := collShapeAt w n` this is the function
the field `RefProgress.collShape` asks for. -/
@[expose]
def collShapeAt (w n : Nat) : Nat × V5.Progress.CollShape :=
  match (collList w)[n]? with
  | some pc => (pc, if pc = 48 ∨ pc = 55 ∨ pc = 87 then .shfl .idx 0 31 else .elect 4294967295)
  | none => (0, .shfl .idx 0 31)

theorem collShapeAt_full (w n : Nat) : (collShapeAt w n).2.Full := by
  unfold collShapeAt
  split
  · split_ifs
    · trivial
    · rfl
  · trivial

theorem collShapeAt_tag (w n : Nat) : (collShapeAt w n).2.tag ≤ 1 := by
  unfold collShapeAt
  split
  · split_ifs <;> simp [V5.Progress.CollShape.tag]
  · simp [V5.Progress.CollShape.tag]

/-- The static part of the collective of a shuffle or election position. -/
@[expose]
def posShape : Pos → V5.Progress.CollShape
  | .shfl _ => .shfl .idx 0 31
  | _ => .elect 4294967295

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- At a collective position, the collective with the position's count of predecessors is
the position's: its instruction and its static part. -/
theorem collShapeAt_pos {pos : Pos} {d : D} (h : AtPos P g pos d)
    (hc : (∃ j, pos = .elect j) ∨ ∃ j, pos = .shfl j) :
    collShapeAt (warp g) ((led g pos).shfls + elects g pos) = (pos.site.pc, posShape pos) := by
  have h1 := tid_eq g
  have h2 := lane_lt g
  have h3 := warp_lt g
  rcases pos with j | j | j | j | j | j | _ | j | _
  case elect =>
    fin_cases j <;> simp only [AtPos, finVal] at h <;>
      simp only [led, elects, finVal, w0_eq, w4_eq, collShapeAt, collList] <;>
      (by_cases hw0 : warp g = 0
       · simp only [hw0, ↓reduceIte]
         first | rfl | (exfalso; omega)
       · by_cases hw4 : warp g = 4
         · simp only [hw4, ↓reduceIte]
           first | rfl | (exfalso; omega)
         · simp only [hw0, hw4, ↓reduceIte]
           first | rfl | (exfalso; omega))
  case shfl =>
    fin_cases j <;>
      simp only [led, elects, finVal, w0_eq, w4_eq, collShapeAt, collList] <;>
      (by_cases hw0 : warp g = 0
       · simp only [hw0, ↓reduceIte]
         rfl
       · by_cases hw4 : warp g = 4
         · simp only [hw4, ↓reduceIte]
           rfl
         · simp only [hw0, hw4, ↓reduceIte]
           rfl)
  all_goals
    exfalso
    rcases hc with ⟨j', h'⟩ | ⟨j', h'⟩ <;> cases h'

/-- The template of an election whose mask register holds `-1` is an election over the full
mask. -/
theorem elect_tmplShape {t : TState} {r pr : Nat} {dst : Option Nat} {ty : Option DType}
    (hr : t.regs r = some (.bits 32 (i32 (-1)))) :
    V5.Progress.tmplShape (eventTmpl Assumptions.all L g t
      (.warp ⟨.elect, ty, [dst, some pr], [], some (.reg r)⟩)) = some (.elect 4294967295) := by
  rw [full_mask] at hr
  have hm := readBits_b32 (L := L) (g := g) hr (by decide)
  have hmem : electMember (BitVec.ofNat 64 4294967295).toNat (laneOf L g) :=
    V5.Progress.full_member (Nat.mod_lt _ (by decide))
  simp only [eventTmpl, warpTmpl_elect, electTmpl, hm, hmem, ↓reduceIte, V5.Progress.tmplShape]
  rfl

/-- The template of `shfl.sync.idx` with the immediate lane operand 0, clamp 31 and mask -1
is undefined behaviour or a shuffle with that static part. (The library's `V5.Progress.warpOp_tmpl`
says this for every warp instruction with immediate operands, but its file cannot be imported
next to the thread layer: `Lemmas/Flow/NotWarpColl.lean` and `Lemmas/Flow/WordRead.lean` both
declare `PTX.PCC.readBits_imm`.) -/
theorem shfl_tmplShape {t : TState} {d pr ar : Nat} :
    (∃ f, eventTmpl Assumptions.all L g t (.warp ⟨.shfl .idx, some (.int .b 32),
        [some d, some pr], [.reg ar, .imm 0, .imm 31], some (.imm (-1))⟩) = .ub f) ∨
      V5.Progress.tmplShape (eventTmpl Assumptions.all L g t (.warp ⟨.shfl .idx, some (.int .b 32),
        [some d, some pr], [.reg ar, .imm 0, .imm 31], some (.imm (-1))⟩)) =
        some (.shfl .idx 0 31) := by
  change (∃ f, shflTmpl L g t .idx d (some pr) (.reg ar) (.imm 0) (.imm 31) (.imm (-1)) =
      .ub f) ∨ V5.Progress.tmplShape (shflTmpl L g t .idx d (some pr) (.reg ar) (.imm 0) (.imm 31)
      (.imm (-1))) = some (.shfl .idx 0 31)
  have hb : readBits L g t 32 (.imm 0) = .ok (truncBits 32 (BitVec.ofInt 64 0)) := rfl
  have hc : readBits L g t 32 (.imm 31) = .ok (truncBits 32 (BitVec.ofInt 64 31)) := rfl
  have hmk : readBits L g t 32 (.imm (-1)) = .ok (truncBits 32 (BitVec.ofInt 64 (-1))) := rfl
  cases hav : readValue L g t 32 (.reg ar) with
  | error f =>
    refine .inl ⟨f, ?_⟩
    simp only [shflTmpl, hav, hb, hc, hmk]
  | ok av =>
    by_cases h1 : (truncBits 32 (BitVec.ofInt 64 (-1))).toNat = 2 ^ 32 - 1 ∧ L.block % 32 = 0
    · by_cases h2 : av.bytes = 4
      · refine .inr ?_
        simp only [shflTmpl, hav, hb, hc, hmk, h1, h2, and_self, ↓reduceIte, V5.Progress.tmplShape]
        rfl
      · refine .inl ⟨.typeMismatch, ?_⟩
        simp only [shflTmpl, hav, hb, hc, hmk, h1, h2, and_self, ↓reduceIte]
    · refine .inl ⟨.noRule, ?_⟩
      simp only [shflTmpl, hav, hb, hc, hmk, h1, ↓reduceIte]

/-- The initial state satisfies the extended invariant. -/
theorem invE_init (hpre : Pre P L mem0) : InvE P X g 0 (init L g) := by
  obtain ⟨pos, h1, h2, h3⟩ := st_init (L := L) (g := g) hpre
  refine ⟨pos, h1, ?_, ?_⟩
  · rw [h2, List.take_zero]
    rfl
  · rw [h2, h3, List.take_zero]
    rfl

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
  (hg : g < L.threads)
include hpre hX hg

set_option maxRecDepth 8000 in
/-- **The extended invariant at every followed state, the last one included** (`startup_invE`
asks for a position before an event; the state after a thread's last event is the one the
progress argument looks at). -/
theorem startup_invE_le {k : Nat} {s : D} (hk : k ≤ (X.tr g).length)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) :
    InvE P X g k s ∨ LeftE P L X g k := by
  rcases Nat.lt_or_ge k (X.tr g).length with h | h
  · exact startup_invE hpre hX hg h hσ
  · cases k with
    | zero =>
      rw [Frame.stateAt_zero] at hσ
      obtain rfl := Option.some.inj (Option.some.inj hσ)
      exact .inl (invE_init hpre)
    | succ k =>
      obtain ⟨e, he⟩ : ∃ e, (X.tr g)[k]? = some e :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨sk, hσk⟩ := followed_of_le hσ (Nat.le_succ k)
      rcases startup_invE hpre hX hg (by omega) hσk with hI | ⟨j, hj, s0, h1, h2⟩
      · obtain ⟨s2, hσ2, hn⟩ := inv_next hpre hX hg he hσk hI
        have hs2 : s2 = s := Option.some.inj (Option.some.inj (hσ2.symm.trans hσ))
        rw [hs2] at hn
        rcases hn with h1 | h1
        · exact .inl h1
        · exact .inr ⟨k + 1, le_rfl, s, hσ, h1⟩
      · exact .inr ⟨j, by omega, s0, h1, h2⟩

/-- **`RefProgress.collShape`, events**: a shuffle or an election fired at a state of the
phase has the static part of the collective of its ordinal. -/
theorem collShape_startup {k : Nat} {s : D} {e : Event} (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : InvE P X g k s)
    (hc : V5.Progress.isWarpColl e = true) :
    V5.Progress.kindShape e.kind =
      some (collShapeAt (warp g) (((X.tr g).take k).countP V5.Progress.isWarpColl)).2 := by
  obtain ⟨pos, hr, -, hcl⟩ := hI
  obtain ⟨site, w, p, x⟩ := s
  obtain rfl : site = pos.site := hr.site
  obtain ⟨t, ins, o, hat, -, hcode, hf⟩ := Frame.fired_site (sounds hpre) hX he hσ
  have hev := ev_full hpre hg pos hr hat hcode hf
  rw [hcl]
  rcases pos with j | j | j | j | j | j | _ | j | _ <;> simp only [Ev] at hev
  · obtain ⟨inst, ld, rfl⟩ := hev
    rw [collShapeAt_pos hr.pos (.inl ⟨j, rfl⟩)]
    rfl
  · obtain ⟨v, ok, rfl⟩ := hev
    rw [collShapeAt_pos hr.pos (.inr ⟨j, rfl⟩)]
    rfl
  · subst hev
    cases hc
  · subst hev
    cases hc
  · subst hev
    cases hc
  · obtain ⟨i, hi, bs, hbs, rfl⟩ := hev
    cases hc
  · subst hev
    cases hc
  · subst hev
    cases hc
  · obtain ⟨ok, rfl⟩ := hev
    cases hc

omit hX in
/-- **`RefProgress.collShape`, templates**: at a state of the phase at an election or a
shuffle, the template of the instruction is undefined behaviour or is the collective of the
state's ordinal: its instruction and its static part. -/
theorem collTmpl_startup {k : Nat} {s : D} {t : TState} {m : Tmpl} (hI : InvE P X g k s)
    (hcoll : (∃ j, s.site = .elect j) ∨ ∃ j, s.site = .shfl j)
    (hat : (code L g).AtD s t) (hinv : (code L g).inv s)
    (hout : out kernel Assumptions.all L g t = .ev m) :
    (∃ f, m = .ub f) ∨
      (t.pc = (collShapeAt (warp g) (((X.tr g).take k).countP V5.Progress.isWarpColl)).1 ∧
        V5.Progress.tmplShape m =
          some (collShapeAt (warp g) (((X.tr g).take k).countP V5.Progress.isWarpColl)).2) := by
  obtain ⟨pos, hr, -, hcl⟩ := hI
  obtain ⟨site, w, p, x⟩ := s
  obtain rfl : site = pos.site := hr.site
  have hC := sounds hpre g hg
  obtain ⟨ins, hcode, hnl, hgd⟩ := (hC.steps ⟨pos.site, w, p, x⟩).site hinv
  have hgh : guardHolds t ins.guard = .ok true := by
    cases hgi : ins.guard with
    | none => rfl
    | some pg =>
      rw [hgi] at hgd
      obtain ⟨r, neg⟩ := pg
      have hr : t.regs r = some (.pred (!neg)) := by
        have hmem : ∀ F, Holds t.regs F → (r, Value.pred (!neg)) ∈ F →
            t.regs r = some (.pred (!neg)) := fun F => by
          induction F with
          | nil => intro _ hm; cases hm
          | cons y ys ih =>
            intro hh hm
            rcases List.mem_cons.mp hm with rfl | hm
            · exact hh.1
            · exact ih hh.2 hm
        exact hmem _ hat.2.2.2.2 hgd
      cases neg <;> simp [guardHolds, readReg, hr, bind, Except.bind, pure, Except.pure]
  have hso : out kernel Assumptions.all L g t = .ev (eventTmpl Assumptions.all L g t ins.op) := by
    simp [out, hat.1, hat.2.2.2.1, hcode, hgh, hnl]
  rw [hso] at hout
  have hm : m = eventTmpl Assumptions.all L g t ins.op := by injection hout with h; exact h.symm
  subst hm
  have hpc : t.pc = pos.site.pc := hat.1
  have hpos := hr.pos
  rw [hcl]
  rcases pos with j | j | j | j | j | j | _ | j | _
  case elect =>
    rw [collShapeAt_pos hpos (.inl ⟨j, rfl⟩)]
    refine .inr ⟨hpc, ?_⟩
    fin_cases j <;> simp only [AtPos, Fin.isValue] at hpos <;>
      obtain rfl := Option.some.inj (hcode.symm.trans (by code_lookup))
    · have r1 := reg_w hat (r := 331) (by lit_mem) (n := 32) rfl
      simp only [hpos] at r1
      exact elect_tmplShape r1
    · have r1 := reg_w hat (r := 334) (by lit_mem) (n := 32) rfl
      simp only [hpos] at r1
      exact elect_tmplShape r1
    · have r1 := reg_w hat (r := 339) (by lit_mem) (n := 32) rfl
      simp only [hpos] at r1
      exact elect_tmplShape r1
    · have r1 := reg_w hat (r := 356) (by lit_mem) (n := 32) rfl
      simp only [hpos] at r1
      exact elect_tmplShape r1
    · have r1 := reg_w hat (r := 487) (by lit_mem) (n := 32) rfl
      simp only [hpos] at r1
      exact elect_tmplShape r1
  case shfl =>
    rw [collShapeAt_pos hpos (.inr ⟨j, rfl⟩)]
    fin_cases j <;> obtain rfl := Option.some.inj (hcode.symm.trans (by code_lookup)) <;>
      (rcases shfl_tmplShape (L := L) (g := g) (t := t) with hu | hsh
       · exact .inl hu
       · exact .inr ⟨hpc, hsh⟩)
  all_goals
    exfalso
    rcases hcoll with ⟨j', h'⟩ | ⟨j', h'⟩ <;> cases h'

omit hX in
/-- **`RefProgress.collKind`**: the template at an election or a shuffle of the phase, when
it has a static part, is a shuffle or an election (tag at most 1). -/
theorem collKind_startup {k : Nat} {s : D} {t : TState} {m : Tmpl} {sh : V5.Progress.CollShape}
    (hI : InvE P X g k s) (hcoll : (∃ j, s.site = .elect j) ∨ ∃ j, s.site = .shfl j)
    (hat : (code L g).AtD s t) (hinv : (code L g).inv s)
    (hout : out kernel Assumptions.all L g t = .ev m) (hsh : V5.Progress.tmplShape m = some sh) :
    sh.tag ≤ 1 := by
  rcases collTmpl_startup hpre hg hI hcoll hat hinv hout with ⟨f, rfl⟩ | ⟨-, h⟩
  · cases hsh
  · rw [h] at hsh
    obtain rfl := Option.some.inj hsh
    exact collShapeAt_tag _ _

end

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Startup

end
end
