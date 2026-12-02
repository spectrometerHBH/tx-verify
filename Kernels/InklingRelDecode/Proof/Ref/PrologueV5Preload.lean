-- SPDX-License-Identifier: Apache-2.0
module

import Tactics.KernelRfl
import Kernels.InklingRelDecode.Proof.Cert.Paths0
public import Kernels.InklingRelDecode.Proof.Ref.PrologueV5PreloadCode
public import Kernels.InklingRelDecode.Proof.Ref.PrologueV5Scan

/-! ## Ref.PrologueV5Preload -/

section

public section

/-! # The prologue's V5 steps: the preload gate and the preload blocks

After the barrier of pc 180 (`Site.bar2`) the data threads compute the number of blocks to preload
(pcs 181 to 188) and skip to pc 316 when there is none. Each preloaded block `b` runs five
`bar.sync 0, 128` (`Site.pb b j`), a guarded `kv_ready` arrive (`Site.arr b`), two block-table
loads (`Site.lb b h`), a broadcast of the warp index (`Site.psh b`) and four elections
(`Site.pel b j`), each followed by a guarded tensor copy (`Site.ptc b j`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Prologue
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert
open Proof.Prologue
open Proof.Prologue.Control (D)

noncomputable section
set_option maxRecDepth 65536

variable {Q : Params} {L : Launch} {g : Nat} {w : Value} {m : Mem0}

/-! ## Simple walks between preload sites -/

/-- A walk of local instructions between two preload sites whose registers it does not touch. -/
private def PWalk (Q : Params) (L : Launch) (g : Nat) (w : Value) (path : List (Nat × Instr))
    (pc : Nat) (s s' : Site) : Prop :=
  ∀ {R0 regs : Nat → Option Value} {cf : Option Bool} {x y z : Value} {e : Bool} {f : Value},
    Entry Q L g w R0 → (∀ r, r ∉ prologueWrites → regs r = R0 r) →
    Pre5 Q L g ⟨s, x, y, z, e, f⟩ ⟨pc, regs, cf, 0, [], none⟩ →
    Walk L g path ⟨pc, toRegsOver [] regs, cf, 0, [], none⟩
      (fun t' => AtD Q L g w ⟨s', x, y, z, e, f⟩ t')

/-- Read a register through an overlay and match the evaluation lemma's operand. -/
local macro "prd" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (pread [$ts,*] <;> try exact rfl))

set_option hygiene false in
/-- A 32-bit or 64-bit word equation of the preload's addresses, by the numbers. -/
local macro "p32" : tactic => `(tactic| (
  try simp only [u32, b32, b64, Option.some.injEq, Value.bits.injEq, true_and]
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, blkOff, copyBaseN, copyOff, ctaX, Nat.reducePow,
    Int.reduceMod, Int.reduceToNat, Nat.reduceMod, Nat.reduceLeDiff, ↓reduceIte,
    Nat.cast_ofNat, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceDiv]
  omega))

set_option hygiene false in
/-- The value of a new address key through an overlay. -/
local macro "pnew" : tactic => `(tactic| (
  intro k hk
  obtain rfl := List.mem_singleton.mp hk
  simp only [AKey.regN, AKey.val, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    List.getD_cons_succ, List.getD_cons_zero, Nat.reduceMul, Nat.reduceAdd]
  pread []
  rfl))

set_option hygiene false in
/-- The value of a new 32-bit address key through an overlay, by the numbers. -/
local macro "pnew32" : tactic => `(tactic| (
  intro k hk
  obtain rfl := List.mem_singleton.mp hk
  simp only [AKey.regN, AKey.val, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    List.getD_cons_succ, List.getD_cons_zero, Nat.reduceMul, Nat.reduceAdd]
  pread []
  p32))

set_option hygiene false in
local macro "pw_close" p:ident : tactic => `(tactic| (
  intro R0 regs cf x y z e f hR hF hp5
  dsimp only [$p:ident]
  pwalk []
  apply walk_nil
  exact ⟨R0, rfl, rfl, rfl, rfl, hR, by pframe hF,
    pre5_keep hp5 (by decide) (by decide +kernel) (.inl rfl) (by pkeep)⟩))

set_option hygiene false in
/-- The walk from the arrive of block `b` to its first block-table load: the table address. -/
local macro "pw_blk0" p:ident b:num : tactic => `(tactic| (
  intro R0 regs cf x y z e f hR hF hp5
  have hbt := pre5_key hp5 .bt (by decide)
  have hoff := pre5_key hp5 (.off $b) (by decide)
  simp only [AKey.regN, AKey.val, List.getD_cons_succ, List.getD_cons_zero, Fin.isValue,
    Fin.val_zero, Fin.val_one, Fin.val_two] at hbt hoff
  dsimp only [$p:ident]
  pex_step (ex_shrs (by prd [hoff, u32, b32]))
  pex_step (ex_madws (by prd []) (by prd [hbt, b64]) (by decide))
  pwalk []
  apply walk_nil
  refine ⟨R0, rfl, rfl, rfl, rfl, hR, by pframe hF,
    pre5_upd hp5 (by decide) [.blk $b 0] (by decide +kernel) (.inl rfl) (by pkeep) ?_⟩
  pnew))

set_option hygiene false in
/-- The walk from copy 1 of block `b` to its second block-table load: the table address. -/
local macro "pw_blk1" p:ident b:num : tactic => `(tactic| (
  intro R0 regs cf x y z e f hR hF hp5
  have hblk := pre5_key hp5 (.blk $b 0) (by decide)
  simp only [AKey.regN, AKey.val, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    Nat.reduceMul, Nat.reduceAdd] at hblk
  dsimp only [$p:ident]
  pex_step (ex_add64i (k := 4) (by prd [hblk, b64]))
  pwalk []
  apply walk_nil
  refine ⟨R0, rfl, rfl, rfl, rfl, hR, by pframe hF,
    pre5_upd hp5 (by decide) [.blk $b 1] (by decide +kernel) (.inl rfl) (by pkeep) ?_⟩
  pnew))

set_option linter.unusedSimpArgs false

private theorem pw22 : PWalk Q L g w Cert.Paths0.path_entry_22 194 (.arr 0) (.lb 0 0) := by
  pw_blk0 Cert.Paths0.path_entry_22 0
private theorem pw32 : PWalk Q L g w Cert.Paths0.path_entry_32 238 (.arr 1) (.lb 1 0) := by
  pw_blk0 Cert.Paths0.path_entry_32 1
private theorem pw42 : PWalk Q L g w Cert.Paths0.path_entry_42 280 (.arr 2) (.lb 2 0) := by
  pw_blk0 Cert.Paths0.path_entry_42 2
private theorem pw23 : PWalk Q L g w Cert.Paths0.path_entry_23 198 (.lb 0 0) (.pb 0 1) := by
  pw_close Cert.Paths0.path_entry_23
private theorem pw33 : PWalk Q L g w Cert.Paths0.path_entry_33 242 (.lb 1 0) (.pb 1 1) := by
  pw_close Cert.Paths0.path_entry_33
private theorem pw43 : PWalk Q L g w Cert.Paths0.path_entry_43 284 (.lb 2 0) (.pb 2 1) := by
  pw_close Cert.Paths0.path_entry_43
private theorem pw27 : PWalk Q L g w Cert.Paths0.path_entry_27 221 (.lb 0 1) (.pb 0 3) := by
  pw_close Cert.Paths0.path_entry_27
private theorem pw37 : PWalk Q L g w Cert.Paths0.path_entry_37 263 (.lb 1 1) (.pb 1 3) := by
  pw_close Cert.Paths0.path_entry_37
private theorem pw47 : PWalk Q L g w Cert.Paths0.path_entry_47 305 (.lb 2 1) (.pb 2 3) := by
  pw_close Cert.Paths0.path_entry_47
private theorem pw26 : PWalk Q L g w Cert.Paths0.path_entry_26 218 (.ptc 0 1) (.lb 0 1) := by
  pw_blk1 Cert.Paths0.path_entry_26 0
private theorem pw36 : PWalk Q L g w Cert.Paths0.path_entry_36 260 (.ptc 1 1) (.lb 1 1) := by
  pw_blk1 Cert.Paths0.path_entry_36 1
private theorem pw46 : PWalk Q L g w Cert.Paths0.path_entry_46 302 (.ptc 2 1) (.lb 2 1) := by
  pw_blk1 Cert.Paths0.path_entry_46 2

/-- The walk from the arrive of block `k` to its first block-table load. -/
private def arrPath : Fin 3 → List (Nat × Instr)
  | 0 => Cert.Paths0.path_entry_22 | 1 => Cert.Paths0.path_entry_32
  | 2 => Cert.Paths0.path_entry_42

private theorem arrPath_ok : ∀ k : Fin 3, checkCodeTable kernel (arrPath k)
  | 0 => Cert.Paths0.path_entry_22_ok | 1 => Cert.Paths0.path_entry_32_ok
  | 2 => Cert.Paths0.path_entry_42_ok

private theorem arrPath_walk : ∀ k : Fin 3,
    PWalk Q L g w (arrPath k) (Site.pc (.arr k) + 1) (.arr k) (.lb k 0)
  | 0 => pw22 | 1 => pw32 | 2 => pw42

/-- The walk after block-table load `h` of block `k`. -/
private def lbPath : Fin 3 → Fin 2 → List (Nat × Instr)
  | 0, 0 => Cert.Paths0.path_entry_23 | 1, 0 => Cert.Paths0.path_entry_33
  | 2, 0 => Cert.Paths0.path_entry_43 | 0, 1 => Cert.Paths0.path_entry_27
  | 1, 1 => Cert.Paths0.path_entry_37 | 2, 1 => Cert.Paths0.path_entry_47

private theorem lbPath_ok : ∀ (k : Fin 3) (h : Fin 2), checkCodeTable kernel (lbPath k h)
  | 0, 0 => Cert.Paths0.path_entry_23_ok | 1, 0 => Cert.Paths0.path_entry_33_ok
  | 2, 0 => Cert.Paths0.path_entry_43_ok | 0, 1 => Cert.Paths0.path_entry_27_ok
  | 1, 1 => Cert.Paths0.path_entry_37_ok | 2, 1 => Cert.Paths0.path_entry_47_ok

/-- The site after block-table load `h`. -/
private def afterLb (k : Fin 3) (h : Fin 2) : Site := if h.val = 0 then .pb k 1 else .pb k 3

private theorem lbPath_walk : ∀ (k : Fin 3) (h : Fin 2),
    PWalk Q L g w (lbPath k h) (Site.pc (.lb k h) + 1) (.lb k h) (afterLb k h)
  | 0, 0 => pw23 | 1, 0 => pw33 | 2, 0 => pw43
  | 0, 1 => pw27 | 1, 1 => pw37 | 2, 1 => pw47

/-! ## The barriers -/

private theorem pb_fires {k : Fin 3} {j : Fin 5} {t u : TState} {e : Event}
    (hf : Fires (Site.pc (.pb k j)) (eventTmpl Assumptions.all L g t
      (.barSyncN (.imm 0) (.imm 128) true)) e (some u)) : u = PTX.next t := by
  have hc := pl_pb_code k j
  rw [show (Op.barSyncN (.imm 0) (.imm 128) true) =
    (⟨none, .barSyncN (.imm 0) (.imm 128) true⟩ : Instr).op from rfl,
    tmpl_bar_sync_n hc hc (readBits_imm (n := 0) (by decide)) (by decide)
      (readBits_imm (n := 128) (by decide)) (by decide)] at hf
  exact Option.some.inj hf.2

/-- **Barrier `j` of block `k`**: the arrive (or the first block-table load), the broadcast, or
the next election. -/
theorem step_pb (_hp : Pre Q L m) (k : Fin 3) (j : Fin 5) (a b c : Value) (e : Bool)
    (f : Value) : StepAtR Q L g w ⟨.pb k j, a, b, c, e, f⟩ := by
  refine stepAt_reach (pl_pb_code k j) rfl (fun _ => .inl rfl) ?_
  intro t ev u ha hi hf
  obtain rfl := pb_fires hf
  obtain ⟨R0, hpc, hsub, hacc, hfl, hR, hF, hr⟩ := ha
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain rfl : pc = Site.pc (.pb k j) := hpc
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  obtain rfl : fault = none := hfl
  have hp5 : Pre5 Q L g ⟨.pb k j, a, b, c, e, f⟩ ⟨Site.pc (.pb k j), regs, cf, 0, [], none⟩ := hr
  have h130 : 130 ≤ Site.pc (.pb k j) := by fin_cases k <;> fin_cases j <;> decide
  have hone : ∀ s : Site, (lowSet s = true → lowSet (.pb k j) = true) →
      Site.pc s = Site.pc (.pb k j) + 1 → Site.sub s = 0 →
      (∀ t, Pre5 Q L g ⟨s, a, b, c, e, f⟩ t → Regs Q L g w ⟨s, a, b, c, e, f⟩ t) →
      Inv (g % L.block) ⟨s, a, b, c, e, f⟩ →
      Reach L g (PTX.next ⟨Site.pc (.pb k j), regs, cf, 0, [], none⟩)
        (fun t' => AtD Q L g w ⟨s, a, b, c, e, f⟩ t' ∧ inv L g ⟨s, a, b, c, e, f⟩) :=
    fun s hl hs hs0 hreg hinv => reach_here ⟨⟨R0, hs.symm, hs0.symm, rfl, rfl, hR, hF,
      hreg _ (pre5_keep hp5 hl (by rw [hs]; fin_cases k <;> fin_cases j <;> decide +kernel)
        (.inl rfl) (fun _ _ => rfl))⟩, hinv, payload_keep hi.2 h130 rfl rfl⟩
  fin_cases j
  · by_cases h0 : g % L.block % 128 = 0
    · refine .inr (.inl ⟨⟨.arr k, a, b, c, e, f⟩, by simp [next, h0],
        hone _ ?_ ?_ rfl (fun _ h => h) h0⟩)
      · fin_cases k <;> decide
      · fin_cases k <;> rfl
    · refine .inr (.inl ⟨⟨.lb k 0, a, b, c, e, f⟩, by simp [next, h0], ?_⟩)
      have h177 : regs 177 = some (.pred false) := by
        have := (preload_iff.mp (pre5_regs hp5)).2.2.2
        simpa [h0] using this
      refine reach_mono (fun t' h' => ⟨h', trivial, payload_keep hi.2 h130 rfl rfl⟩)
        (walk_reach (path := (Site.pc (.arr k), plArrIns k) :: arrPath k)
          (Step.checkCodeTable_cons (pl_arr_code k) (arrPath_ok k)) ?_)
      refine walk_skip (by fin_cases k <;> rfl) rfl h177 rfl ?_
      simp only [PTX.skip, PTX.next]
      rw [regs_over' regs]
      fin_cases k <;> exact arrPath_walk _ hR hF (pre5_keep hp5 (by decide) (by decide +kernel)
        (.inl rfl) (fun _ _ => rfl))
  · exact .inr (.inl ⟨_, rfl, hone (.psh k) (by fin_cases k <;> decide)
      (by fin_cases k <;> rfl) rfl (fun _ h => h) trivial⟩)
  · exact .inr (.inl ⟨_, rfl, hone (.pel k 1) (by fin_cases k <;> decide)
      (by fin_cases k <;> rfl) rfl (fun _ h => h) trivial⟩)
  · exact .inr (.inl ⟨_, rfl, hone (.pel k 2) (by fin_cases k <;> decide)
      (by fin_cases k <;> rfl) rfl (fun _ h => h) trivial⟩)
  · exact .inr (.inl ⟨_, rfl, hone (.pel k 3) (by fin_cases k <;> decide)
      (by fin_cases k <;> rfl) rfl (fun _ h => h) trivial⟩)

/-! ## The arrive, the block-table loads and the broadcast -/

/-- **The `kv_ready` arrive of block `k`** (thread 0 of the data warps): the first block-table
load follows. -/
theorem step_arr (_hp : Pre Q L m) (k : Fin 3) (a b c : Value) (e : Bool) (f : Value) :
    StepAtR Q L g w ⟨.arr k, a, b, c, e, f⟩ := by
  refine stepAt_reach (pl_arr_code k) rfl (fun hi => .inr ⟨rfl, ?_, ?_⟩) ?_
  · show some (177, false) = some (guardAt (Site.pc (.arr k)), false)
    rw [guard_arr, rArrG]
  · simp only [guardVal, decide_eq_true_eq]
    exact hi.1
  intro t ev u ha hi hf
  have hf' : Fires (Site.pc (.arr k)) (eventTmpl Assumptions.all L g t
      (.mbarArrive (613 + 2 * k.val) 0 (.imm 65536) (.imm 1) false true .cta none)) ev
      (some u) := hf
  obtain rfl := arrive_fires hf'
  obtain ⟨R0, hpc, hsub, hacc, hfl, hR, hF, hr⟩ := ha
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain rfl : pc = Site.pc (.arr k) := hpc
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  obtain rfl : fault = none := hfl
  have h130 : 130 ≤ Site.pc (.arr k) := by fin_cases k <;> decide
  refine .inr (.inl ⟨⟨.lb k 0, a, b, c, e, f⟩, rfl, ?_⟩)
  refine reach_mono (fun t' h' => ⟨h', trivial, payload_keep hi.2 h130 rfl rfl⟩)
    (walk_reach (arrPath_ok k) ?_)
  simp only [PTX.next]
  rw [regs_over' regs]
  exact arrPath_walk k hR hF hr

/-- The destination of block-table load `h` of block `k`. -/
private def lbDst : Fin 3 → Fin 2 → Nat
  | 0, 0 => 681 | 0, 1 => 687 | 1, 0 => 701 | 1, 1 => 707 | 2, 0 => 723 | 2, 1 => 729

private theorem lb_shape (k : Fin 3) (h : Fin 2) :
    ∃ a base, plLbIns k h = ⟨none, .mem a⟩ ∧ a.rule = some .threadAccess ∧
      a.locSpace? = some .global ∧ a.addr.base = .reg base 64 ∧ a.kind = .load ∧
      a.sem = .weak ∧ a.nc = false ∧ a.regs = [lbDst k h] ∧ (Op.mem a).isLocal = false := by
  fin_cases k <;> fin_cases h <;> exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem lbDst_np (k : Fin 3) (h : Fin 2) : lbDst k h ∉ preRegs := by
  fin_cases k <;> fin_cases h <;> decide

private theorem lbDst_w (k : Fin 3) (h : Fin 2) : lbDst k h ∈ prologueWrites := by
  rw [writes_eq]; fin_cases k <;> fin_cases h <;> decide

/-- **Block-table load `h` of block `k`**: a barrier follows. -/
theorem step_lb (_hp : Pre Q L m) (k : Fin 3) (h : Fin 2) (a b c : Value) (e : Bool)
    (f : Value) : StepAtR Q L g w ⟨.lb k h, a, b, c, e, f⟩ := by
  obtain ⟨mm, base, hins, hr, hl, hb, hk, hs, hnc, hregs, hloc⟩ := lb_shape k h
  refine stepAt_reach (ins := ⟨none, .mem mm⟩) (hins ▸ pl_lb_code k h) hloc
    (fun _ => .inl rfl) ?_
  intro t ev u ha hi hf
  obtain ⟨acc, bs, rfl, rfl⟩ := load_fires hr hl hb hk hs hnc hf
  obtain ⟨R0, hpc, hsub, hacc, hfl, hR, hF, hr5⟩ := ha
  obtain ⟨pc, regs, cf, sub, acc', fault⟩ := t
  obtain rfl : pc = Site.pc (.lb k h) := hpc
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc' = [] := hacc
  obtain rfl : fault = none := hfl
  have h130 : 130 ≤ Site.pc (.lb k h) := by fin_cases k <;> fin_cases h <;> decide
  have hn : next Q L g ⟨.lb k h, a, b, c, e, f⟩ ⟨Site.pc (.lb k h), .rd acc bs⟩ =
      some (some ⟨afterLb k h, a, b, c, e, f⟩) := by fin_cases h <;> rfl
  rw [hregs]
  cases hv : rebuild 3 bs with
  | error f' => exact post_fault hn (afterLoad_fault hv)
  | ok v =>
    rw [afterLoad_over hv]
    refine post_walk hn (lbPath_ok k h) ?_
    rw [regs_over' (toRegsOver _ regs)]
    refine fun ht => reach_mono (fun t' h' => ⟨h', ?_, payload_keep hi.2 h130 rfl rfl⟩)
      (lbPath_walk k h (regs := toRegsOver [(lbDst k h, v)] regs) hR
        (frame_over hF (by simp [lbDst_w]))
        (pre5_keep hr5 (by fin_cases k <;> fin_cases h <;> decide)
          (by fin_cases k <;> fin_cases h <;> decide +kernel) (.inl rfl) fun r hr =>
          toRegsOver_of_fresh (by
            rw [freshFrom_iff]
            simp only [List.map_cons, List.map_nil, List.mem_singleton]
            rintro rfl
            exact lbDst_np k h hr)) ht)
    fin_cases h <;> trivial

private theorem psh_shape : ∀ k : Fin 3, plShflIns k = ⟨none, .warp ⟨.shfl .idx,
    some (.int .b 32), some (AKey.regN (.bc k)) :: ((none : Option Nat).map some).toList,
    [.reg 464, .imm 0, .imm 31], some (.imm (-1))⟩⟩ ∧ AKey.regN (.bc k) ∈ prologueWrites ∧
    AKey.regN (.bc k) ∉ preRegs.take 42 ++ keepRegs (Site.pc (.pel k 0)) [.bc k]
  | 0 => ⟨rfl, by rw [writes_eq]; decide, by decide +kernel⟩
  | 1 => ⟨rfl, by rw [writes_eq]; decide, by decide +kernel⟩
  | 2 => ⟨rfl, by rw [writes_eq]; decide, by decide +kernel⟩

/-- **The broadcast of block `k`**: the first election follows. -/
theorem step_psh (hp : Pre Q L m) (k : Fin 3) (a b c : Value) (e : Bool) (f : Value) :
    StepAtR Q L g w ⟨.psh k, a, b, c, e, f⟩ := by
  obtain ⟨hins, hdw, hdp⟩ := psh_shape k
  set dd := AKey.regN (.bc k) with hdd
  have hc : kernel.code[Site.pc (.psh k)]? = some ⟨none, .warp ⟨.shfl .idx,
      some (.int .b 32), some dd :: ((none : Option Nat).map some).toList,
      [.reg 464, .imm 0, .imm 31], some (.imm (-1))⟩⟩ := hins ▸ pl_psh_code k
  refine stepAt_reach hc rfl (fun _ => .inl rfl) ?_
  intro t ev u ha hi hf
  obtain ⟨R0, hpc, hsub, hacc, hfl, hR, hF, hr5⟩ := ha
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain rfl : pc = Site.pc (.psh k) := hpc
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  obtain rfl : fault = none := hfl
  replace hF : ∀ r, r ∉ prologueWrites → regs r = R0 r := hF
  obtain ⟨-, -, -, h464, -⟩ := entry_regs (regs := regs) hR hF
  have hm : readBits L g ⟨Site.pc (.psh k), regs, cf, 0, [], none⟩ 32 (.imm (-1)) =
      .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := by
    simp only [readBits, pure, Except.pure, Except.ok.injEq]
    decide
  have ha : readValue L g ⟨Site.pc (.psh k), regs, cf, 0, [], none⟩ 32 (.reg 464) =
      .ok (b32 (g % L.block / 32)) := by
    simp [readValue, readReg, h464, pure, Except.pure]
  obtain ⟨recv, ok, rfl, hu⟩ := site_shfl_idx (p := none) hc hc hm (by decide)
    (by rw [hp.block]) ha rfl (readBits_imm (n := 0) (by decide))
    (readBits_imm (n := 31) (by decide)) hf
  obtain rfl := Option.some.inj hu
  have h130 : 130 ≤ Site.pc (.psh k) := by fin_cases k <;> decide
  refine .inr (.inl ⟨⟨.pel k 0, a, b, c, e, recv⟩, rfl, reach_here ⟨⟨R0, ?_, rfl, rfl, rfl, hR,
    ?_, ?_⟩, trivial, payload_keep hi.2 h130 rfl rfl⟩⟩)
  · show Site.pc (.psh k) + 1 = _
    fin_cases k <;> rfl
  · intro r hrw
    show Function.update regs dd (some recv) r = R0 r
    rw [Function.update_of_ne (by rintro rfl; exact hrw hdw)]
    exact hF r hrw
  · show Pre5 Q L g ⟨.pel k 0, a, b, c, e, recv⟩ ⟨_, Function.update regs dd (some recv), _, _,
      _, _⟩
    have hk : ∀ r ∈ preRegs.take 42 ++ keepRegs (Site.pc (.pel k 0)) [.bc k],
        Function.update regs dd (some recv) r = regs r := fun r hr =>
      Function.update_of_ne (by rintro rfl; exact hdp hr) _ _
    refine pre5_upd hr5 (by fin_cases k <;> decide) [.bc k] (by fin_cases k <;> decide +kernel)
      (.inr (by fin_cases k <;> decide +kernel)) hk ?_
    intro k' hk'
    obtain rfl := List.mem_singleton.mp hk'
    show Function.update regs dd (some recv) dd = some recv
    simp

/-! ## Determined comparisons and minima -/

section Gate
variable {L : Launch} {g : Nat}

private theorem exec_min_rr {t : TState} {d a b w1 w2 : Nat} {x y : BitVec 64}
    (ha : t.regs a = some (.bits w1 x)) (hb : t.regs b = some (.bits w2 y)) :
    execLocal L g t (.int ⟨.min false, .int .s 32, false, [some d], [.reg a, .reg b]⟩) =
      .ok (PTX.next (setReg t d (.bits 32 (if PTX.compare .lt .s 32 (truncBits 32 x)
        (truncBits 32 y) then truncBits 32 x else truncBits 32 y)))) := by
  have hrule : (Op.int ⟨.min false, .int .s 32, false, [some d], [.reg a, .reg b]⟩).rule =
      some .threadInt := rfl
  have hne : (IntOp.min false == IntOp.max false) = false := by simp
  simp only [execLocal, hrule, execInt, readBits, readReg, ha, hb, bind, Except.bind, pure,
    Except.pure, DType.width, hne, Bool.false_eq_true, ↓reduceIte, DType.kind?, beq_self_eq_true]

private theorem exec_min_rr_eq {t : TState} {d a b w1 w2 : Nat} {x y v : BitVec 64}
    (ha : t.regs a = some (.bits w1 x)) (hb : t.regs b = some (.bits w2 y))
    (hv : (if PTX.compare .lt .s 32 (truncBits 32 x) (truncBits 32 y) then truncBits 32 x
      else truncBits 32 y) = v) :
    execLocal L g t (.int ⟨.min false, .int .s 32, false, [some d], [.reg a, .reg b]⟩) =
      .ok (PTX.next (setReg t d (.bits 32 v))) := by
  rw [exec_min_rr ha hb, hv]

private theorem exec_min_ri {t : TState} {d a w1 : Nat} {x : BitVec 64} {k : Int}
    (ha : t.regs a = some (.bits w1 x)) :
    execLocal L g t (.int ⟨.min false, .int .u 32, false, [some d], [.reg a, .imm k]⟩) =
      .ok (PTX.next (setReg t d (.bits 32 (if PTX.compare .lt .u 32 (truncBits 32 x) (i32 k)
        then truncBits 32 x else i32 k)))) := by
  have hrule : (Op.int ⟨.min false, .int .u 32, false, [some d], [.reg a, .imm k]⟩).rule =
      some .threadInt := rfl
  have hne : (IntOp.min false == IntOp.max false) = false := by simp
  simp only [execLocal, hrule, execInt, readBits, readReg, ha, bind, Except.bind, pure,
    Except.pure, DType.width, hne, Bool.false_eq_true, ↓reduceIte, DType.kind?]
  rfl

private theorem exec_setp_ne {t : TState} {d a w1 : Nat} {x : BitVec 64} {i : Int}
    (ha : t.regs a = some (.bits w1 x)) :
    execLocal L g t (.int ⟨.setp .ne none, .int .b 32, false, [some d], [.reg a, .imm i]⟩) =
      .ok (PTX.next (setReg t d (.pred (PTX.compare .ne .b 32 (truncBits 32 x) (i32 i))))) := by
  have hrule : (Op.int ⟨.setp .ne none, .int .b 32, false, [some d], [.reg a, .imm i]⟩).rule =
      some .threadInt := rfl
  simp only [execLocal, hrule, execInt, readBits, readReg, ha, bind, Except.bind, pure,
    Except.pure, DType.width, DType.kind?, Option.getD]

private theorem exec_setp_eq {t : TState} {d a w1 : Nat} {x : BitVec 64} {i : Int}
    (ha : t.regs a = some (.bits w1 x)) :
    execLocal L g t (.int ⟨.setp .eq none, .int .b 32, false, [some d], [.reg a, .imm i]⟩) =
      .ok (PTX.next (setReg t d (.pred (PTX.compare .eq .b 32 (truncBits 32 x) (i32 i))))) := by
  have hrule : (Op.int ⟨.setp .eq none, .int .b 32, false, [some d], [.reg a, .imm i]⟩).rule =
      some .threadInt := rfl
  simp only [execLocal, hrule, execInt, readBits, readReg, ha, bind, Except.bind, pure,
    Except.pure, DType.width, DType.kind?, Option.getD]

private theorem exec_shl7 {t : TState} {d a X : Nat} (ha : t.regs a = some (u32 X)) :
    execLocal L g t (.int ⟨.shl, .int .b 32, false, [some d], [.reg a, .imm 7]⟩) =
      .ok (PTX.next (setReg t d (u32 (X * 128)))) := by
  have hrule : (Op.int ⟨.shl, .int .b 32, false, [some d], [.reg a, .imm 7]⟩).rule =
      some .threadInt := rfl
  simp only [execLocal, hrule, execInt, readBits, readReg, ha, bind, Except.bind, pure,
    Except.pure, DType.width, u32, b32]
  rw [show (truncBits 32 (BitVec.ofInt 64 7)).toNat = 7 from rfl]
  simp only [show ¬ (7 ≥ 32) by decide, ↓reduceIte]
  congr 4
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

private theorem exec_setp_lt {t : TState} {d a w1 : Nat} {x : BitVec 64} {i : Int}
    (ha : t.regs a = some (.bits w1 x)) :
    execLocal L g t (.int ⟨.setp .lt none, .int .u 32, false, [some d], [.reg a, .imm i]⟩) =
      .ok (PTX.next (setReg t d (.pred (PTX.compare .lt .u 32 (truncBits 32 x) (i32 i))))) := by
  have hrule : (Op.int ⟨.setp .lt none, .int .u 32, false, [some d], [.reg a, .imm i]⟩).rule =
      some .threadInt := rfl
  simp only [execLocal, hrule, execInt, readBits, readReg, ha, bind, Except.bind, pure,
    Except.pure, DType.width, DType.kind?, Option.getD]

private theorem cmp_ne0 {n : Nat} (hn : n < 2 ^ 32) :
    PTX.compare .ne .b 32 (truncBits 32 (BitVec.ofNat 64 n)) (i32 0) = decide (n ≠ 0) := by
  simp only [PTX.compare, truncBits, i32, BitVec.toNat_ofNat, BitVec.toNat_ofInt,
    decide_eq_decide]
  omega

private theorem cmp_eq0 {n : Nat} (hn : n < 2 ^ 32) :
    PTX.compare .eq .b 32 (truncBits 32 (BitVec.ofNat 64 n)) (i32 0) = decide (n = 0) := by
  simp only [PTX.compare, truncBits, i32, BitVec.toNat_ofNat, BitVec.toNat_ofInt,
    decide_eq_decide]
  omega

private theorem cmp_eq1 {n : Nat} (hn : n < 2 ^ 32) :
    PTX.compare .eq .b 32 (truncBits 32 (BitVec.ofNat 64 n)) (i32 1) = decide (n = 1) := by
  simp only [PTX.compare, truncBits, i32, BitVec.toNat_ofNat, BitVec.toNat_ofInt,
    decide_eq_decide]
  omega

private theorem cmp_lt3 {n : Nat} (hn : n < 2 ^ 32) :
    PTX.compare .lt .u 32 (truncBits 32 (BitVec.ofNat 64 n)) (i32 3) = decide (n < 3) := by
  simp only [PTX.compare, truncBits, i32, BitVec.toNat_ofNat, BitVec.toNat_ofInt,
    decide_eq_decide]
  omega

private theorem cmp_lt64 {n : Nat} (hn : n < 2 ^ 32) :
    PTX.compare .lt .u 32 (truncBits 32 (BitVec.ofNat 64 n)) (i32 64) = decide (n < 64) := by
  simp only [PTX.compare, truncBits, i32, BitVec.toNat_ofNat, BitVec.toNat_ofInt,
    decide_eq_decide]
  omega

private theorem min3_eq {n : Nat} (hn : n < 2 ^ 32) :
    (if PTX.compare .lt .u 32 (truncBits 32 (BitVec.ofNat 64 n)) (i32 3) then
      truncBits 32 (BitVec.ofNat 64 n) else i32 3) = BitVec.ofNat 64 (min 3 n) := by
  have h3 : (i32 3 : BitVec 64) = BitVec.ofNat 64 3 := rfl
  have htn : truncBits 32 (BitVec.ofNat 64 n) = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    simp only [truncBits, BitVec.toNat_ofNat]
    omega
  rw [h3, htn]
  by_cases h : n < 3
  · have : PTX.compare .lt .u 32 (BitVec.ofNat 64 n) (BitVec.ofNat 64 3) = true := by
      simp only [PTX.compare, BitVec.toNat_ofNat, decide_eq_true_eq]; omega
    simp only [this, ↓reduceIte]
    rw [Nat.min_eq_right (by omega)]
  · have : PTX.compare .lt .u 32 (BitVec.ofNat 64 n) (BitVec.ofNat 64 3) = false := by
      simp only [PTX.compare, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
    simp only [this, Bool.false_eq_true, ↓reduceIte]
    rw [Nat.min_eq_left (by omega)]

/-- Two frames in a row. -/
private theorem frame2 {m : List (Nat × Value)} {r1 regs R0 : Nat → Option Value}
    {W1 W2 : List Nat} (hm : (m.map Prod.fst).all (fun k => decide (k ∈ W2)) = true)
    (f1 : ∀ r, r ∉ W1 → r1 r = regs r) (hF : ∀ r, r ∉ prologueWrites → regs r = R0 r)
    (hW : (W1 ++ W2).all (fun k => decide (k ∈ prologueWrites)) = true := by
      rw [writes_eq]; decide) :
    ∀ r, r ∉ prologueWrites → toRegsOver m r1 r = R0 r := by
  intro r hr
  have h : ∀ k ∈ W1 ++ W2, k ≠ r := fun k hk hkr => hr (by
    have := List.all_eq_true.mp hW k hk
    simp only [decide_eq_true_eq] at this
    exact hkr ▸ this)
  rw [over_frame hm r (fun h2 => h r (List.mem_append_right _ h2) rfl),
    f1 r (fun h1 => h r (List.mem_append_left _ h1) rfl)]
  exact hF r hr

/-- Registers kept through two frames. -/
private theorem keep2 {m : List (Nat × Value)} {r1 regs : Nat → Option Value}
    {W1 W2 : List Nat} (hm : (m.map Prod.fst).all (fun k => decide (k ∈ W2)) = true)
    (f1 : ∀ r, r ∉ W1 → r1 r = regs r) (l : List Nat)
    (hl : ∀ r ∈ l, r ∉ W1 ∧ r ∉ W2) : ∀ r ∈ l, toRegsOver m r1 r = regs r :=
  fun r hr => (over_frame hm r (hl r hr).2).trans (f1 r (hl r hr).1)

end Gate

/-! ## After a copy -/

private theorem afterCopy_congr {s s' : Site} {a b c : Value} {e e' : Bool} {f f' : Value}
    {tid n : Nat} {k : Fin 3} {j : Fin 4} :
    afterCopy ⟨s, a, b, c, e, f⟩ tid n k j = afterCopy ⟨s', a, b, c, e', f'⟩ tid n k j := rfl

private theorem preN_congr {s s' : Site} {a b c : Value} {e e' : Bool} {f f' : Value} :
    preN Q L g ⟨s, a, b, c, e, f⟩ = preN Q L g ⟨s', a, b, c, e', f'⟩ := rfl

/-- From the pc after copy `j` of block `k`, the site after the copy. -/
private def CopyCont (Q : Params) (L : Launch) (g : Nat) (w : Value) (k : Fin 3) (j : Fin 4) :
    Prop :=
  ∀ {R0 regs : Nat → Option Value} {cf : Option Bool} {s : Site} {a b c : Value} {e : Bool}
    {f : Value}, Entry Q L g w R0 → (∀ r, r ∉ prologueWrites → regs r = R0 r) →
    Pre5 Q L g ⟨s, a, b, c, e, f⟩ ⟨Site.pc (.ptc k j) + 1, regs, cf, 0, [], none⟩ →
    Site.pc s = Site.pc (.ptc k j) → lowSet s = true → Payload ⟨s, a, b, c, e, f⟩ →
    130 ≤ Site.pc s →
    Reach L g ⟨Site.pc (.ptc k j) + 1, regs, cf, 0, [], none⟩ (fun t' =>
      AtD Q L g w ⟨afterCopy ⟨s, a, b, c, e, f⟩ (g % L.block) (preN Q L g ⟨s, a, b, c, e, f⟩)
        k j, a, b, c, e, f⟩ t' ∧
      inv L g ⟨afterCopy ⟨s, a, b, c, e, f⟩ (g % L.block) (preN Q L g ⟨s, a, b, c, e, f⟩) k j,
        a, b, c, e, f⟩)

set_option hygiene false in
/-- The copies after which the next barrier directly follows. -/
local macro "cc_direct" : tactic => `(tactic| (
  intro R0 regs cf s a b c e f hR hF hp5 hs hl hpay h130
  exact reach_here ⟨⟨R0, rfl, rfl, rfl, rfl, hR, hF,
    pre5_keep hp5 (fun _ => hl) (by rw [hs]; rfl) (.inl rfl)
      (fun _ _ => rfl)⟩, trivial, payload_keep hpay h130 rfl rfl⟩))

private theorem cc_00 : CopyCont Q L g w 0 0 := by cc_direct
private theorem cc_10 : CopyCont Q L g w 1 0 := by cc_direct
private theorem cc_20 : CopyCont Q L g w 2 0 := by cc_direct
private theorem cc_02 : CopyCont Q L g w 0 2 := by cc_direct
private theorem cc_12 : CopyCont Q L g w 1 2 := by cc_direct
private theorem cc_22 : CopyCont Q L g w 2 2 := by cc_direct

set_option hygiene false in
/-- The copy after which the second block-table load follows. -/
local macro "cc_lb" pw:ident p:ident : tactic => `(tactic| (
  intro R0 regs cf s a b c e f hR hF hp5 hs hl hpay h130
  refine reach_mono (fun t' h' => ⟨h', trivial, payload_keep hpay h130 rfl rfl⟩)
    (walk_reach $p ?_)
  rw [regs_over' regs]
  exact $pw hR hF (pre5_keep hp5 (fun _ => hl) (by rw [hs]; decide +kernel) (.inl rfl)
    (fun _ _ => rfl))))

private theorem cc_01 : CopyCont Q L g w 0 1 := by
  cc_lb pw26 Cert.Paths0.path_entry_26_ok
private theorem cc_11 : CopyCont Q L g w 1 1 := by
  cc_lb pw36 Cert.Paths0.path_entry_36_ok
private theorem cc_21 : CopyCont Q L g w 2 1 := by
  cc_lb pw46 Cert.Paths0.path_entry_46_ok

/-- The end of the preload (pc 316), from a preload state. -/
private theorem to_query (hp : Pre Q L m) {R0 regs : Nat → Option Value} {cf : Option Bool}
    {d : D} (hR : Entry Q L g w R0) (hF : ∀ r, r ∉ prologueWrites → regs r = R0 r)
    (hp5 : Pre5 Q L g d ⟨316, regs, cf, 0, [], none⟩) (hpay : Payload d)
    (h130 : 130 ≤ d.site.pc) :
    Reach L g ⟨316, regs, cf, 0, [], none⟩ (fun t' =>
      AtD Q L g w {d with site := querySite (g % L.block) d 0} t' ∧
        inv L g {d with site := querySite (g % L.block) d 0}) :=
  reach_query hp ⟨rfl, rfl, rfl, rfl, hR, hF, hp5.1, hp5.2.1, hp5.2.2.1, hp5.2.2.2.1⟩ hpay h130

private theorem cc_23 (hp : Pre Q L m) : CopyCont Q L g w 2 3 := by
  intro R0 regs cf s a b c e f hR hF hp5 _ _ hpay h130
  exact to_query (d := ⟨s, a, b, c, e, f⟩) hp hR hF hp5 hpay h130

private theorem cc_03 (hp : Pre Q L m) : CopyCont Q L g w 0 3 := by
  intro R0 regs cf s a b c e f hR hF hp5 hs hl hpay h130
  have h492 : regs 492 = some (b32 (preN Q L g ⟨s, a, b, c, e, f⟩)) :=
    (preload_iff.mp hp5.2.2.2.1).1
  by_cases hn1 : preN Q L g ⟨s, a, b, c, e, f⟩ = 1
  · have hdec : decide (preN Q L g ⟨s, a, b, c, e, f⟩ = 1) = true := by simp [hn1]
    have hq : afterCopy ⟨s, a, b, c, e, f⟩ (g % L.block) (preN Q L g ⟨s, a, b, c, e, f⟩) 0 3 =
        querySite (g % L.block) ⟨s, a, b, c, e, f⟩ 0 := by simp [afterCopy, hn1]
    rw [hq]
    refine walk_reach Cert.Paths0.path_entry_30_ok (walk_then ?_)
    rw [regs_over' regs]
    dsimp only [Cert.Paths0.path_entry_30]
    refine walk_det (PTX.next (setReg _ 63 (.pred (decide (preN Q L g ⟨s, a, b, c, e, f⟩ = 1)))))
      rfl (by decide) rfl rfl (fun u1 hu => by
        rw [exec_setp_eq (by pread [h492, b32]; exact rfl), cmp_eq1 (preN_lt Q L g _)] at hu
        exact (Except.ok.inj hu).symm) ?_
    pnorm
    pwalk [hdec]
    apply walk_nil
    exact to_query (d := ⟨s, a, b, c, e, f⟩) hp hR (by pframe hF)
      (pre5_keep hp5 (fun _ => hl) (stepOk_refl _) (.inl rfl) (by pkeep)) hpay h130
  · have hdec : decide (preN Q L g ⟨s, a, b, c, e, f⟩ = 1) = false := by simp [hn1]
    have hq : afterCopy ⟨s, a, b, c, e, f⟩ (g % L.block) (preN Q L g ⟨s, a, b, c, e, f⟩) 0 3 =
        .pb 1 0 := by simp [afterCopy, hn1]
    rw [hq]
    refine reach_mono (fun t' h' => ⟨h', trivial, payload_keep hpay h130 rfl rfl⟩)
      (walk_reach (Step.checkCodeTable_append Cert.Paths0.path_entry_30_ok
        Cert.Paths0.path_entry_31_ok) ?_)
    rw [regs_over' regs]
    dsimp only [Cert.Paths0.path_entry_30, Cert.Paths0.path_entry_31, List.cons_append,
      List.nil_append]
    refine walk_det (PTX.next (setReg _ 63 (.pred (decide (preN Q L g ⟨s, a, b, c, e, f⟩ = 1)))))
      rfl (by decide) rfl rfl (fun u1 hu => by
        rw [exec_setp_eq (by pread [h492, b32]; exact rfl), cmp_eq1 (preN_lt Q L g _)] at hu
        exact (Except.ok.inj hu).symm) ?_
    pnorm
    have h532 := (entry_regs (regs := regs) hR hF).2.2.2.2.1
    have h478 : regs 478 = some (u32 (ctaX L g)) := (coords_iff.mp hp5.1).1
    pwalk [hdec, h532, h478]
    apply walk_nil
    refine ⟨R0, rfl, rfl, rfl, rfl, hR, by pframe hF, pre5_upd hp5 (fun _ => hl) [.off 1]
      (by rw [hs]; decide +kernel) (.inl rfl) (by pkeep) ?_⟩
    pnew32

private theorem cc_13 (hp : Pre Q L m) : CopyCont Q L g w 1 3 := by
  intro R0 regs cf s a b c e f hR hF hp5 hs hl hpay h130
  have h492 : regs 492 = some (b32 (preN Q L g ⟨s, a, b, c, e, f⟩)) :=
    (preload_iff.mp hp5.2.2.2.1).1
  by_cases hn3 : preN Q L g ⟨s, a, b, c, e, f⟩ < 3
  · have hdec : decide (preN Q L g ⟨s, a, b, c, e, f⟩ < 3) = true := by simp [hn3]
    have hq : afterCopy ⟨s, a, b, c, e, f⟩ (g % L.block) (preN Q L g ⟨s, a, b, c, e, f⟩) 1 3 =
        querySite (g % L.block) ⟨s, a, b, c, e, f⟩ 0 := by simp [afterCopy, hn3]
    rw [hq]
    refine walk_reach Cert.Paths0.path_entry_40_ok (walk_then ?_)
    rw [regs_over' regs]
    dsimp only [Cert.Paths0.path_entry_40]
    refine walk_det (PTX.next (setReg _ 72 (.pred (decide (preN Q L g ⟨s, a, b, c, e, f⟩ < 3)))))
      rfl (by decide) rfl rfl (fun u1 hu => by
        rw [exec_setp_lt (by pread [h492, b32]; exact rfl), cmp_lt3 (preN_lt Q L g _)] at hu
        exact (Except.ok.inj hu).symm) ?_
    pnorm
    pwalk [hdec]
    apply walk_nil
    exact to_query (d := ⟨s, a, b, c, e, f⟩) hp hR (by pframe hF)
      (pre5_keep hp5 (fun _ => hl) (stepOk_refl _) (.inl rfl) (by pkeep)) hpay h130
  · have hdec : decide (preN Q L g ⟨s, a, b, c, e, f⟩ < 3) = false := by simp [hn3]
    have hq : afterCopy ⟨s, a, b, c, e, f⟩ (g % L.block) (preN Q L g ⟨s, a, b, c, e, f⟩) 1 3 =
        .pb 2 0 := by simp [afterCopy, hn3]
    rw [hq]
    refine reach_mono (fun t' h' => ⟨h', trivial, payload_keep hpay h130 rfl rfl⟩)
      (walk_reach (Step.checkCodeTable_append Cert.Paths0.path_entry_40_ok
        Cert.Paths0.path_entry_41_ok) ?_)
    rw [regs_over' regs]
    dsimp only [Cert.Paths0.path_entry_40, Cert.Paths0.path_entry_41, List.cons_append,
      List.nil_append]
    refine walk_det (PTX.next (setReg _ 72 (.pred (decide (preN Q L g ⟨s, a, b, c, e, f⟩ < 3)))))
      rfl (by decide) rfl rfl (fun u1 hu => by
        rw [exec_setp_lt (by pread [h492, b32]; exact rfl), cmp_lt3 (preN_lt Q L g _)] at hu
        exact (Except.ok.inj hu).symm) ?_
    pnorm
    have h532 := (entry_regs (regs := regs) hR hF).2.2.2.2.1
    have h1912 : regs 1912 = some (u32 (ctaX L g * 128)) :=
      (preload_iff.mp hp5.2.2.2.1).2.2.1
    pwalk [hdec, h532, h1912]
    apply walk_nil
    refine ⟨R0, rfl, rfl, rfl, rfl, hR, by pframe hF, pre5_upd hp5 (fun _ => hl) [.off 2]
      (by rw [hs]; decide +kernel) (.inl rfl) (by pkeep) ?_⟩
    pnew32

private theorem copyCont (hp : Pre Q L m) : ∀ (k : Fin 3) (j : Fin 4), CopyCont Q L g w k j
  | 0, 0 => cc_00 | 1, 0 => cc_10 | 2, 0 => cc_20
  | 0, 1 => cc_01 | 1, 1 => cc_11 | 2, 1 => cc_21
  | 0, 2 => cc_02 | 1, 2 => cc_12 | 2, 2 => cc_22
  | 0, 3 => cc_03 hp
  | 1, 3 => cc_13 hp
  | 2, 3 => cc_23 hp

/-! ## The copies -/

/-- **Copy `j` of block `k`** (an elected lane of warps 0 and 1). -/
theorem step_ptc (hp : Pre Q L m) (k : Fin 3) (j : Fin 4) (a b c : Value) (e : Bool)
    (f : Value) : StepAtR Q L g w ⟨.ptc k j, a, b, c, e, f⟩ := by
  refine stepAt_reach (pl_ptc_code k j) (by fin_cases k <;> fin_cases j <;> rfl)
    (fun hi => .inr ⟨rfl, ?_, ?_⟩) ?_
  · show (plCpIns k j).guard = some (regCopyG k j, false)
    rw [rCopyG]
    fin_cases k <;> fin_cases j <;> rfl
  · obtain ⟨h1, h2⟩ := hi.1
    have h2' : e = true := h2
    subst h2'
    simpa [guardVal] using h1
  intro t ev u ha hi hf
  obtain rfl : u = PTX.next t := by
    fin_cases k <;> fin_cases j <;> exact copy_fires hf
  obtain ⟨R0, hpc, hsub, hacc, hfl, hR, hF, hr5, -⟩ := ha
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain rfl : pc = Site.pc (.ptc k j) := hpc
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  obtain rfl : fault = none := hfl
  exact .inr (.inl ⟨_, rfl, copyCont hp k j hR hF hr5 rfl rfl hi.2
    (by fin_cases k <;> fin_cases j <;> decide)⟩)

/-! ## The elections of the copies -/

private def pelLane : Fin 3 → Fin 4 → Nat
  | 0, 0 => 694 | 0, 1 => 698 | 0, 2 => 699 | 0, 3 => 700
  | 1, 0 => 715 | 1, 1 => 720 | 1, 2 => 721 | 1, 3 => 722
  | 2, 0 => 737 | 2, 1 => 742 | 2, 2 => 743 | 2, 3 => 744

private def pelPred : Fin 3 → Fin 4 → Nat
  | 0, 0 => 58 | 0, 1 => 60 | 0, 2 => 61 | 0, 3 => 62
  | 1, 0 => 68 | 1, 1 => 69 | 1, 2 => 70 | 1, 3 => 71
  | 2, 0 => 77 | 2, 1 => 78 | 2, 2 => 79 | 2, 3 => 80

private theorem pel_op (k : Fin 3) (j : Fin 4) :
    (plElIns k j).op = .warp ⟨.elect, none, [some (pelLane k j), some (pelPred k j)], [],
      some (.imm (-1))⟩ := by
  fin_cases k <;> fin_cases j <;> rfl

private theorem pel_guard (k : Fin 3) (j : Fin 4) : (plElIns k j).guard = none := by
  fin_cases k <;> fin_cases j <;> rfl

/-- The local instructions between election `j` of block `k` and its copy. -/
private def pelPath : Fin 3 → Fin 4 → List (Nat × Instr)
  | 0, 0 => Cert.Paths0.path_entry_24 | 0, 1 => Cert.Paths0.path_entry_25
  | 0, 2 => Cert.Paths0.path_entry_28 | 0, 3 => Cert.Paths0.path_entry_29
  | 1, 0 => Cert.Paths0.path_entry_34 | 1, 1 => Cert.Paths0.path_entry_35
  | 1, 2 => Cert.Paths0.path_entry_38 | 1, 3 => Cert.Paths0.path_entry_39
  | 2, 0 => Cert.Paths0.path_entry_44 | 2, 1 => Cert.Paths0.path_entry_45
  | 2, 2 => Cert.Paths0.path_entry_48 | 2, 3 => Cert.Paths0.path_entry_49

private theorem pelPath_ok : ∀ (k : Fin 3) (j : Fin 4), checkCodeTable kernel (pelPath k j)
  | 0, 0 => Cert.Paths0.path_entry_24_ok | 0, 1 => Cert.Paths0.path_entry_25_ok
  | 0, 2 => Cert.Paths0.path_entry_28_ok | 0, 3 => Cert.Paths0.path_entry_29_ok
  | 1, 0 => Cert.Paths0.path_entry_34_ok | 1, 1 => Cert.Paths0.path_entry_35_ok
  | 1, 2 => Cert.Paths0.path_entry_38_ok | 1, 3 => Cert.Paths0.path_entry_39_ok
  | 2, 0 => Cert.Paths0.path_entry_44_ok | 2, 1 => Cert.Paths0.path_entry_45_ok
  | 2, 2 => Cert.Paths0.path_entry_48_ok | 2, 3 => Cert.Paths0.path_entry_49_ok

/-- The walks after election `j` of block `k`: to the copy, or over the skipped copy. -/
private def PelWalk (Q : Params) (L : Launch) (g : Nat) (w : Value) (k : Fin 3) (j : Fin 4) :
    Prop :=
  ∀ {R0 regs : Nat → Option Value} {cf : Option Bool} {leader : Nat} {a b c : Value} {e : Bool}
    {f : Value}, Entry Q L g w R0 → (∀ r, r ∉ prologueWrites → regs r = R0 r) →
    Pre5 Q L g ⟨.pel k j, a, b, c, e, f⟩ ⟨Site.pc (.pel k j), regs, cf, 0, [], none⟩ →
    Payload ⟨.pel k j, a, b, c, e, f⟩ →
    ((decide (g % L.block % 128 < 64) && (laneOf L g == leader)) = true →
      Walk L g (pelPath k j) ⟨Site.pc (.pel k j) + 1, toRegsOver [(pelPred k j,
        .pred (laneOf L g == leader)), (pelLane k j, .bits 32 (BitVec.ofNat 64 leader))] regs,
        cf, 0, [], none⟩
        (fun t' => AtD Q L g w ⟨.ptc k j, a, b, c, laneOf L g == leader, f⟩ t' ∧
          inv L g ⟨.ptc k j, a, b, c, laneOf L g == leader, f⟩)) ∧
    ((decide (g % L.block % 128 < 64) && (laneOf L g == leader)) = false →
      Walk L g (pelPath k j ++ [(Site.pc (.ptc k j), plCpIns k j)]) ⟨Site.pc (.pel k j) + 1,
        toRegsOver [(pelPred k j, .pred (laneOf L g == leader)),
          (pelLane k j, .bits 32 (BitVec.ofNat 64 leader))] regs, cf, 0, [], none⟩
        (fun t' => Reach L g t' (fun t'' =>
          AtD Q L g w ⟨afterCopy ⟨.pel k j, a, b, c, e, f⟩ (g % L.block)
            (preN Q L g ⟨.pel k j, a, b, c, e, f⟩) k j, a, b, c, laneOf L g == leader, f⟩ t'' ∧
          inv L g ⟨afterCopy ⟨.pel k j, a, b, c, e, f⟩ (g % L.block)
            (preN Q L g ⟨.pel k j, a, b, c, e, f⟩) k j, a, b, c, laneOf L g == leader, f⟩)))

set_option hygiene false in
/-- An election walk after the first of its block: the copy's destination. -/
local macro "pel_walk" p:ident k:num j:num : tactic => `(tactic| (
  intro R0 regs cf leader a b c e f hR hF hp5 hpay
  have h59 : regs 59 = some (.pred (decide (g % L.block % 128 < 64))) :=
    low64_iff.mp (hp5.2.2.2.2.1 rfl)
  have hcb := pre5_key hp5 (.cb $k) (by decide)
  simp only [AKey.regN, AKey.val, List.getD_cons_succ, List.getD_cons_zero, Fin.isValue,
    Fin.val_zero, Fin.val_one, Fin.val_two] at hcb
  constructor
  · intro hw
    dsimp only [pelPath, $p:ident]
    pwalk [h59, hcb, u32]
    apply walk_nil
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
    refine ⟨⟨R0, rfl, rfl, rfl, rfl, hR, by pframe hF,
      pre5_keep hp5 (by decide) (by decide +kernel) (.inl rfl) (by pkeep), ?_, ?_⟩,
      ⟨hw.1, hw.2⟩, payload_keep hpay (by dsimp only [Site.pc]; decide) rfl rfl⟩
    · rw [rCopyG]
      pval [h59]
    · rw [rDst]
      simp only [List.getD_cons_succ, List.getD_cons_zero, Fin.isValue, Fin.val_zero,
        Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Nat.reduceMod]
      pval []
      p32
  · intro hw
    dsimp only [pelPath, $p:ident, List.cons_append, List.nil_append]
    pwalk [h59, hcb, u32]
    refine walk_skip rfl rfl (by pread [h59, hw]; exact rfl) rfl ?_
    simp only [PTX.skip]
    apply walk_nil
    rw [afterCopy_congr (s' := .ptc $k $j) (e' := laneOf L g == leader),
      preN_congr (s' := .ptc $k $j) (e' := laneOf L g == leader)]
    refine copyCont (s := .ptc $k $j) hp $k $j hR ?_ ?_ rfl rfl
      (payload_keep hpay (by dsimp only [Site.pc]; decide) rfl rfl) (by decide)
    · pframe hF
    · exact pre5_keep hp5 (by decide) (by decide +kernel) (.inl rfl) (by pkeep)))

set_option hygiene false in
/-- The first election walk of block `k > 0`: the copy base from the broadcast word. -/
local macro "pel_walk0" p:ident k:num : tactic => `(tactic| (
  intro R0 regs cf leader a b c e f hR hF hp5 hpay
  have h59 : regs 59 = some (.pred (decide (g % L.block % 128 < 64))) :=
    low64_iff.mp (hp5.2.2.2.2.1 rfl)
  have h666 : regs 666 = some (u32 L.sharedBase) := (mbars_iff.mp hp5.2.2.1).1
  have hbc := pre5_key hp5 (.bc $k) (by decide)
  simp only [AKey.regN, AKey.val, List.getD_cons_succ, List.getD_cons_zero, Fin.isValue,
    Fin.val_zero, Fin.val_one, Fin.val_two] at hbc
  constructor
  · intro hw
    dsimp only [pelPath, $p:ident]
    pwalk_step [h59]
    refine walk_local rfl (by decide) rfl rfl fun u1 hu => ?_
    obtain rfl := ex_and1 (by prd [hbc]) hu
    pnorm
    pwalk [h666, u32]
    apply walk_nil
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
    refine ⟨⟨R0, rfl, rfl, rfl, rfl, hR, by pframe hF,
      pre5_upd hp5 (by decide) [.cb $k] (by decide +kernel) (.inl rfl) (by pkeep) ?_,
      ?_, ?_⟩, ⟨hw.1, hw.2⟩, payload_keep hpay (by dsimp only [Site.pc]; decide) rfl rfl⟩
    · pnew32
    · rw [rCopyG]
      pval [h59]
    · rw [rDst]
      simp only [List.getD_cons_succ, List.getD_cons_zero, Fin.isValue, Fin.val_zero,
        Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Nat.reduceMod]
      pval []
      p32
  · intro hw
    dsimp only [pelPath, $p:ident, List.cons_append, List.nil_append]
    pwalk_step [h59]
    refine walk_local rfl (by decide) rfl rfl fun u1 hu => ?_
    obtain rfl := ex_and1 (by prd [hbc]) hu
    pnorm
    pwalk [h666, u32]
    refine walk_skip rfl rfl (by pread [h59, hw]; exact rfl) rfl ?_
    simp only [PTX.skip]
    apply walk_nil
    rw [afterCopy_congr (s' := .ptc $k 0) (e' := laneOf L g == leader),
      preN_congr (s' := .ptc $k 0) (e' := laneOf L g == leader)]
    refine copyCont (s := .ptc $k 0) hp $k 0 hR ?_ ?_ rfl rfl
      (payload_keep hpay (by dsimp only [Site.pc]; decide) rfl rfl) (by decide)
    · pframe hF
    · refine pre5_upd hp5 (by decide) [.cb $k] (by decide +kernel) (.inl rfl) (by pkeep) ?_
      pnew32))

private theorem pelW01 (hp : Pre Q L m) : PelWalk Q L g w 0 1 := by
  pel_walk Cert.Paths0.path_entry_25 0 1
private theorem pelW02 (hp : Pre Q L m) : PelWalk Q L g w 0 2 := by
  pel_walk Cert.Paths0.path_entry_28 0 2
private theorem pelW03 (hp : Pre Q L m) : PelWalk Q L g w 0 3 := by
  pel_walk Cert.Paths0.path_entry_29 0 3
private theorem pelW10 (hp : Pre Q L m) : PelWalk Q L g w 1 0 := by
  pel_walk0 Cert.Paths0.path_entry_34 1
private theorem pelW11 (hp : Pre Q L m) : PelWalk Q L g w 1 1 := by
  pel_walk Cert.Paths0.path_entry_35 1 1
private theorem pelW12 (hp : Pre Q L m) : PelWalk Q L g w 1 2 := by
  pel_walk Cert.Paths0.path_entry_38 1 2
private theorem pelW13 (hp : Pre Q L m) : PelWalk Q L g w 1 3 := by
  pel_walk Cert.Paths0.path_entry_39 1 3
private theorem pelW20 (hp : Pre Q L m) : PelWalk Q L g w 2 0 := by
  pel_walk0 Cert.Paths0.path_entry_44 2
private theorem pelW21 (hp : Pre Q L m) : PelWalk Q L g w 2 1 := by
  pel_walk Cert.Paths0.path_entry_45 2 1
private theorem pelW22 (hp : Pre Q L m) : PelWalk Q L g w 2 2 := by
  pel_walk Cert.Paths0.path_entry_48 2 2
private theorem pelW23 (hp : Pre Q L m) : PelWalk Q L g w 2 3 := by
  pel_walk Cert.Paths0.path_entry_49 2 3

private abbrev firstPreloadElectionReg : Nat := dstAt (Site.pc (.pel 0 0)) 1

private theorem firstPreloadElectionReg_eq : firstPreloadElectionReg = 58 := by kernel_rfl

/-- The first election of block 0 also computes `tid % 128 < 64` (pc 204). -/
private theorem pelW00 (hp : Pre Q L m) : PelWalk Q L g w 0 0 := by
  intro R0 regs cf leader a b c e f hR hF hp5 hpay
  have h488 : regs 488 = some (b32 (g % L.block % 128)) :=
    (request_iff.mp hp5.2.1).2.2.2.2.2.2.2.2.2.1
  have h666 : regs 666 = some (u32 L.sharedBase) := (mbars_iff.mp hp5.2.2.1).1
  have hbc := pre5_key hp5 (.bc 0) (by decide)
  simp only [AKey.regN, AKey.val, List.getD_cons_zero, Fin.isValue, Fin.val_zero] at hbc
  have s204 : ∀ {P : TState → Prop} (rest : List (Nat × Instr)),
      Walk L g rest ⟨205, toRegsOver [(regLow64, .pred (decide (g % L.block % 128 < 64))),
        (firstPreloadElectionReg, .pred (laneOf L g == leader)),
        (694, .bits 32 (BitVec.ofNat 64 leader))] regs, cf, 0, [], none⟩ P →
      Walk L g ((204, ⟨none, .int ⟨.setp .lt none, .int .u 32, false, [some 59],
        [.reg 488, .imm 64]⟩⟩) :: rest) ⟨204, toRegsOver
        [(firstPreloadElectionReg, .pred (laneOf L g == leader)),
          (694, .bits 32 (BitVec.ofNat 64 leader))] regs, cf, 0, [], none⟩ P := by
    intro P rest hw
    rw [firstPreloadElectionReg_eq, rLow64] at hw
    rw [firstPreloadElectionReg_eq]
    refine walk_det _ rfl (by decide) rfl rfl (fun u1 hu => by
      rw [exec_setp_lt (by pread [h488, b32]; exact rfl), cmp_lt64 (by omega)] at hu
      exact (Except.ok.inj hu).symm) ?_
    pnorm
    exact hw
  constructor
  · intro hw
    dsimp only [pelPath, Cert.Paths0.path_entry_24]
    refine s204 _ ?_
    rw [firstPreloadElectionReg_eq, rLow64]
    pwalk_step []
    refine walk_local rfl (by decide) rfl rfl fun u1 hu => ?_
    obtain rfl := ex_and1 (by prd [hbc]) hu
    pnorm
    pwalk [h666, u32]
    apply walk_nil
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
    refine ⟨⟨R0, rfl, rfl, rfl, rfl, hR, by pframe hF,
      pre5_low hp5 (low64_iff.mpr (by pval [])) [.cb 0] (by decide +kernel) (.inl rfl)
        (by pkeep) ?_, ?_, ?_⟩, ⟨hw.1, hw.2⟩,
      payload_keep hpay (by dsimp only [Site.pc]; decide) rfl rfl⟩
    · pnew32
    · rw [rCopyG]
      pval []
    · rw [rDst]
      simp only [List.getD_cons_zero, Fin.isValue, Fin.val_zero]
      pval []
      p32
  · intro hw
    dsimp only [pelPath, Cert.Paths0.path_entry_24, List.cons_append, List.nil_append]
    refine s204 _ ?_
    rw [firstPreloadElectionReg_eq, rLow64]
    pwalk_step []
    refine walk_local rfl (by decide) rfl rfl fun u1 hu => ?_
    obtain rfl := ex_and1 (by prd [hbc]) hu
    pnorm
    pwalk [h666, u32]
    refine walk_skip rfl rfl (by pread [hw]; exact rfl) rfl ?_
    simp only [PTX.skip]
    apply walk_nil
    rw [afterCopy_congr (s' := .ptc 0 0) (e' := laneOf L g == leader),
      preN_congr (s' := .ptc 0 0) (e' := laneOf L g == leader)]
    refine copyCont (s := .ptc 0 0) hp 0 0 hR ?_ ?_ rfl rfl
      (payload_keep hpay (by dsimp only [Site.pc]; decide) rfl rfl) (by decide)
    · pframe hF
    · refine pre5_low hp5 (low64_iff.mpr (by pval [])) [.cb 0] (by decide +kernel) (.inl rfl)
        (by pkeep) ?_
      pnew32

private theorem pelWalk (hp : Pre Q L m) : ∀ (k : Fin 3) (j : Fin 4), PelWalk Q L g w k j
  | 0, 0 => pelW00 hp | 0, 1 => pelW01 hp | 0, 2 => pelW02 hp | 0, 3 => pelW03 hp
  | 1, 0 => pelW10 hp | 1, 1 => pelW11 hp | 1, 2 => pelW12 hp | 1, 3 => pelW13 hp
  | 2, 0 => pelW20 hp | 2, 1 => pelW21 hp | 2, 2 => pelW22 hp | 2, 3 => pelW23 hp

/-- **Election `j` of block `k`**: the elected lane of warps 0 and 1 copies, the others skip. -/
theorem step_pel (hp : Pre Q L m) (k : Fin 3) (j : Fin 4) (a b c : Value) (e : Bool)
    (f : Value) : StepAtR Q L g w ⟨.pel k j, a, b, c, e, f⟩ := by
  refine stepAt_reach (pl_pel_code k j) (by rw [pel_op]; rfl)
    (fun _ => .inl (pel_guard k j)) ?_
  intro t ev u ha hi hf
  rw [pel_op] at hf
  obtain ⟨mask, inst, leader, rfl, rfl⟩ := elect_fires hf
  obtain ⟨R0, hpc, hsub, hacc, hfl, hR, hF, hr5⟩ := ha
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain rfl : pc = Site.pc (.pel k j) := hpc
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  obtain rfl : fault = none := hfl
  rw [next_setReg2_over]
  obtain ⟨hT, hFl⟩ := pelWalk hp k j (leader := leader) hR hF hr5 hi.2
  by_cases hw : (decide (g % L.block % 128 < 64) && (laneOf L g == leader)) = true
  · refine post_walk ?_ (pelPath_ok k j) (hT hw)
    simp [next, hw]
  · simp only [Bool.not_eq_true] at hw
    refine .inr (.inl ⟨_, ?_, walk_reach (Step.checkCodeTable_append (pelPath_ok k j)
      (Step.checkCodeTable_cons (pl_ptc_code k j) Step.checkCodeTable_nil)) (walk_then (hFl hw))⟩)
    simp [next, hw]

/-- **The gate barrier** (pc 180) and the preload count: the first preloaded block, or the
query loads when the CTA preloads no block. -/
theorem step_bar2 (hp : Pre Q L m) (a b c : Value) (e : Bool) (f : Value) :
    StepAtR Q L g w ⟨.bar2, a, b, c, e, f⟩ := by
  refine stepAt_reach (ins := Cert.Shard0.instr_bar_2) Cert.Shard0.code_bar_2 rfl
    (fun _ => .inl rfl) ?_
  intro t ev u ha hi hf
  rw [tmpl_bar_sync_n Cert.Shard0.code_bar_2 Cert.Shard0.code_bar_2
    (readBits_imm (n := 0) (by decide)) (by decide) (readBits_imm (n := 128) (by decide))
    (by decide)] at hf
  obtain rfl := Option.some.inj hf.2
  obtain ⟨R0, hpc, hsub, hacc, hfl, hR, hF, hco, hrq, hmb⟩ := ha
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain rfl : pc = 180 := hpc
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  obtain rfl : fault = none := hfl
  replace hF : ∀ r, r ∉ prologueWrites → regs r = R0 r := hF
  obtain ⟨-, -, -, -, h532, -⟩ := entry_regs (regs := regs) hR hF
  have h478 : regs 478 = some (u32 (ctaX L g)) := (coords_iff.mp hco).1
  obtain ⟨-, -, -, -, h484, -, h636, -, h487, h488, -⟩ := request_iff.mp hrq
  replace h484 : regs 484 = some (.bits 32 (div128 (word (priorV ⟨.bar2, a, b, c, e, f⟩)))) :=
    h484
  replace h636 : regs 636 = some (.bits 32 (shiftW Q L g)) := h636
  replace h487 : regs 487 = some (.bits 32 (positive (numW Q L g ⟨.bar2, a, b, c, e, f⟩))) :=
    h487
  replace h488 : regs 488 = some (b32 (g % L.block % 128)) := h488
  have hnl := preN_lt Q L g ⟨.bar2, a, b, c, e, f⟩
  have htl : g % L.block % 128 < 2 ^ 32 := by omega
  have h130 : 130 ≤ Site.pc .bar2 := by decide
  -- the shared prefix: pcs 181 to 188
  have pre : ∀ {P : TState → Prop}, (∀ regs' : Nat → Option Value,
      regs' 492 = some (b32 (preN Q L g ⟨.bar2, a, b, c, e, f⟩)) →
      regs' 493 = some (b32 (min 3 (preN Q L g ⟨.bar2, a, b, c, e, f⟩))) →
      regs' 53 = some (.pred (decide (preN Q L g ⟨.bar2, a, b, c, e, f⟩ ≠ 0))) →
      regs' 1912 = some (u32 (ctaX L g * 128)) →
      regs' 177 = some (.pred (decide (g % L.block % 128 = 0))) →
      (∀ r, r ∉ [678, 679, 680, 492, 493, 53, 1912, 177] → regs' r = regs r) →
      Walk L g (Cert.Paths0.path_entry_20.drop 8) ⟨189, regs', cf, 0, [], none⟩ P) →
      Walk L g Cert.Paths0.path_entry_20 ⟨181, toRegsOver [] regs, cf, 0, [], none⟩ P := by
    intro P k
    dsimp only [Cert.Paths0.path_entry_20, List.drop_succ_cons, List.drop_zero] at k ⊢
    pwalk_step [h636, h484]
    refine walk_det _ rfl (by decide) rfl rfl (fun u1 hu => exec_div (n := Q.splits)
      (by pread []; exact rfl) (by pread [h532]) hu) ?_
    pnorm
    refine walk_det _ rfl (by decide) rfl rfl (fun u1 hu => by
      rw [exec_max (by pread []; exact rfl)] at hu
      exact (Except.ok.inj hu).symm) ?_
    pnorm
    refine walk_det _ rfl (by decide) rfl rfl (fun u1 hu => by
        rw [exec_min_rr_eq (v := BitVec.ofNat 64 (preN Q L g ⟨.bar2, a, b, c, e, f⟩))
          (by pread []; exact rfl) (by pread [h487]; exact rfl) (by
            simp only [preN, preload, min32, positive, iters, scmpi, r32, i32, trunc0, add32,
              past, priorV, lenV, numW, seq127, shiftW, not32, BitVec.ofNat_toNat,
              BitVec.setWidth_eq, truncBits_idem])] at hu
        exact (Except.ok.inj hu).symm) ?_
    pnorm
    refine walk_det (PTX.next (setReg _ 493 (b32 (min 3 (preN Q L g ⟨.bar2, a, b, c, e, f⟩)))))
      rfl (by decide) rfl rfl (fun u1 hu => by
        rw [exec_min_ri (by pread []; exact rfl), min3_eq hnl] at hu
        exact (Except.ok.inj hu).symm) ?_
    pnorm
    refine walk_det (PTX.next (setReg _ 53
      (.pred (decide (preN Q L g ⟨.bar2, a, b, c, e, f⟩ ≠ 0))))) rfl (by decide) rfl rfl
      (fun u1 hu => by
        rw [exec_setp_ne (by pread []; exact rfl), cmp_ne0 hnl] at hu
        exact (Except.ok.inj hu).symm) ?_
    pnorm
    refine walk_det _ rfl (by decide) rfl rfl (fun u1 hu => by
      rw [exec_shl7 (by pread [h478]; exact rfl)] at hu
      exact (Except.ok.inj hu).symm) ?_
    pnorm
    refine walk_det (PTX.next (setReg _ 177 (.pred (decide (g % L.block % 128 = 0)))))
      rfl (by decide) rfl rfl (fun u1 hu => by
        rw [exec_setp_eq (by pread [h488, b32]; exact rfl), cmp_eq0 htl] at hu
        exact (Except.ok.inj hu).symm) ?_
    pnorm
    exact k _ (by pval []) (by pval []) (by pval []) (by pval []) (by pval [])
      fun r hr => (over_frame rfl r hr).trans rfl
  by_cases hn0 : preN Q L g ⟨.bar2, a, b, c, e, f⟩ = 0
  · have hdec : decide (preN Q L g ⟨.bar2, a, b, c, e, f⟩ ≠ 0) = false := by simp [hn0]
    refine .inr (.inl ⟨⟨querySite (g % L.block) ⟨.bar2, a, b, c, e, f⟩ 0, a, b, c, e, f⟩,
      by simp [next, hn0], ?_⟩)
    refine walk_reach Cert.Paths0.path_entry_20_ok (walk_then ?_)
    simp only [PTX.next]
    rw [regs_over' regs]
    refine pre fun r1 h492 h493 h53 h1912 h177 f1 => ?_
    dsimp only [Cert.Paths0.path_entry_20, List.drop_succ_cons, List.drop_zero]
    rw [regs_over' r1]
    pwalk [h53, hdec]
    apply walk_nil
    exact to_query (d := ⟨.bar2, a, b, c, e, f⟩) hp hR (frame2 (W2 := []) rfl f1 hF)
      ⟨coords_keep hco (keep2 (W2 := []) rfl f1 _ (by decide)),
        request_keep hrq (keep2 (W2 := []) rfl f1 _ (by decide)),
        mbars_keep hmb (keep2 (W2 := []) rfl f1 _ (by decide)),
        preload_iff.mpr ⟨h492, h493, h1912, h177⟩, fun h => absurd h (by simp [lowSet]),
        preAddr_early (by show 180 ≤ 187; decide)⟩
      (payload_keep hi.2 h130 rfl rfl) h130
  · have hdec : decide (preN Q L g ⟨.bar2, a, b, c, e, f⟩ ≠ 0) = true := by simp [hn0]
    refine .inr (.inl ⟨⟨.pb 0 0, a, b, c, e, f⟩, by simp [next, hn0], ?_⟩)
    refine reach_mono (fun t' h' => ⟨h', trivial, payload_keep hi.2 h130 rfl rfl⟩)
      (walk_reach (Step.checkCodeTable_append Cert.Paths0.path_entry_20_ok
        Cert.Paths0.path_entry_21_ok) ?_)
    simp only [PTX.next]
    rw [regs_over' regs]
    refine walk_append (pre fun r1 h492 h493 h53 h1912 h177 f1 => ?_)
    dsimp only [Cert.Paths0.path_entry_20, List.drop_succ_cons, List.drop_zero]
    rw [regs_over' r1]
    pwalk [h53, hdec]
    apply walk_nil
    dsimp only [Cert.Paths0.path_entry_21]
    have h528 : r1 528 = some (b32 Q.strideBt) :=
      (f1 528 (by decide)).trans (entry_regs (regs := regs) hR hF).2.2.2.2.2.2.2.2.1
    have h2020 : r1 2020 = some (b64 Q.btBase) :=
      (f1 2020 (by decide)).trans (entry_regs (regs := regs) hR hF).2.2.2.2.2.2.2.2.2.1
    have h480 : r1 480 = some (u32 (ctaZ L g)) := (f1 480 (by decide)).trans (coords_iff.mp hco).2.2
    pex_step (ex_mullo (by prd [h528, b32]) (by prd [h480, u32, b32]))
    pex_step (ex_madws (by prd [u32, b32]) (by prd [h2020, b64]) (by decide))
    apply walk_nil
    have hp5 : Pre5 Q L g ⟨.bar2, a, b, c, e, f⟩ ⟨180, r1, cf, 0, [], none⟩ :=
      ⟨coords_keep hco (fun r hr => f1 r (by revert r hr; decide)),
        request_keep hrq (fun r hr => f1 r (by revert r hr; decide)),
        mbars_keep hmb (fun r hr => f1 r (by revert r hr; decide)),
        preload_iff.mpr ⟨h492, h493, h1912, h177⟩, fun h => absurd h (by simp [lowSet]),
        preAddr_early (by show 180 ≤ 187; decide)⟩
    refine ⟨R0, rfl, rfl, rfl, rfl, hR, frame2 (W2 := [691, 1955]) rfl f1 hF,
      pre5_upd hp5 (fun h => absurd h (by simp [lowSet])) [.bt, .off 0] (by decide +kernel)
        (.inl rfl) (by pkeep) ?_⟩
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · simp only [AKey.regN, AKey.val]
      pread []
      simp only [BitVec.toNat_ofNat, sx_mod64, btRowN, reqOf]
    · simp only [AKey.regN, AKey.val, List.getD_cons_zero, Fin.isValue, Fin.val_zero]
      pread [h1912]
      rfl

end

end PTX.Kernels.InklingRelDecode.Proof.Ref.Prologue

end

end
