-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.Loader
import Kernels.TmlFa4Fwd.Assumptions.Transparency
import Kernels.TmlFa4Fwd.Proof.Cert.Shard0
import Kernels.TmlFa4Fwd.Proof.Cert.Paths0
import Kernels.TmlFa4Fwd.Proof.Cert.Shard1
import Kernels.TmlFa4Fwd.Proof.Cert.Paths1
import Kernels.TmlFa4Fwd.Proof.Cert.Paths3
import Kernels.TmlFa4Fwd.Proof.Cert.Paths5
import Kernels.TmlFa4Fwd.Proof.Cert.Shard6
import Kernels.TmlFa4Fwd.Proof.Cert.Regs
import Lemmas.V5.Cert.ShardLookup
import Lemmas.V5.Domain.LocalMem
import Lemmas.V5.SiteStep.Sync
import Lemmas.V5.SiteStep.Tma
import Lemmas.V5.SiteStep.Mem
import Lemmas.V5.Step.Combinators
import Tactics.PccClose
import Mathlib.Tactic.FinCases

public section

/-! # Pure-PCC v5.3 loader thread refinement (`Ref/LoaderV5.lean`)

Proves `shape` (`Ev` event shapes for all 539 Loader sites), `.local` spill framing via
`Lemmas.V5.Domain.LocalMem`, and `stepAt` (all Loader sites spanning `Cert.Shard0` pcs 179..191,
`Cert.Shard1` pcs 192..1906, and `Cert.Shard6` pc 9205), with zero `Lemmas/Flow` imports and
fully checked proofs. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Loader
open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain PTX.V5.Cert PTX.V5.Arith PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.Epilogue (Scan)
open Cert

noncomputable section
set_option maxRecDepth 4096

/-! ## 1. Assumption transparency and shard lookup -/

private theorem execLocalA_loader {L : Launch} {g : Nat} {t : TState} {op : Op}
    (hpc : t.pc < 1907) (hop : Assumptions.coreOp op = true) :
    execLocalA Assumptions.all L g t op = execLocal L g t op := by
  rw [Assumptions.execLocalA_all_eq_numeric, Assumptions.execLocalA_eq_nil _ hop]
  · rfl
  · intro hmem
    have hlt : ∀ pc ∈ Assumptions.swExp2Sites, 1907 ≤ pc := by decide
    exact Nat.not_lt.mpr (hlt t.pc hmem) hpc

private theorem execPath_core_eq {L : Launch} {g : Nat} {path : List (Nat × Instr)} {t : TState}
    (hall : path.all (fun p => decide (p.1 < 1907) && Assumptions.coreOp p.2.op) = true) :
    execPath Assumptions.all L g path t = execPath [] L g path t := by
  induction path generalizing t with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    simp only [execPath]
    by_cases hpc : t.pc = hd.1
    · rw [ite_eq_left hpc, ite_eq_left hpc]
      have hloc : execInstr Assumptions.all L g hd.2 t = execInstr [] L g hd.2 t := by
        unfold execInstr
        cases t.fault with
        | some _ => rfl
        | none =>
          cases guardHolds t hd.2.guard with
          | error _ => rfl
          | ok b =>
            cases b with
            | false => rfl
            | true =>
              simp only
              split
              · rw [execLocalA_loader (hpc ▸ hall.1.1) hall.1.2]; rfl
              · rfl
      rw [hloc]
      cases execInstr [] L g hd.2 t with
      | none => rfl
      | some u => exact ih hall.2
    · rw [ite_eq_right hpc, ite_eq_right hpc]

local macro "pcc_loader" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    try rw [execPath_core_eq (by decide +kernel)]
    pcc_unroll_run [w32, w64, decide_true, decide_false, $ts,*]))

/-- Instruction lookup in `Shard0` (0..191) or `Shard1` (192..1919). -/
private def s01Instr (pc : Nat) : Option Instr :=
  if pc < 192 then shardInstr Shard0.shardCode Shard0.basePc pc
  else shardInstr Shard1.shardCode Shard1.basePc pc

private theorem s01_code {pc : Nat} {ins : Instr} (h : s01Instr pc = some ins) :
    kernel.code[pc]? = some ins := by
  unfold s01Instr at h
  split at h
  · exact shard_code Shard0.shardCode_ok h
  · exact shard_code Shard1.shardCode_ok h

private def shard0Path (pcs : List Nat) : List (Nat × Instr) :=
  pcs.map fun pc => (pc, (shardInstr Shard0.shardCode Shard0.basePc pc).getD ⟨none, .ret⟩)

private def shard1Path (pcs : List Nat) : List (Nat × Instr) :=
  pcs.map fun pc => (pc, (shardInstr Shard1.shardCode Shard1.basePc pc).getD ⟨none, .ret⟩)

private theorem shard0_table {pcs : List Nat}
    (h : checkSliceAt Shard0.shardCode Shard0.basePc (shard0Path pcs)) :
    checkCodeTable kernel (shard0Path pcs) :=
  shard_table Shard0.shardCode_ok h

private theorem shard1_table {pcs : List Nat}
    (h : checkSliceAt Shard1.shardCode Shard1.basePc (shard1Path pcs)) :
    checkCodeTable kernel (shard1Path pcs) :=
  shard_table Shard1.shardCode_ok h

/-! ## 2. `.local` stack spill framing via `Lemmas.V5.Domain.LocalMem` -/

/-- Any write covering a loader thread's `.local` spill slot belongs to that thread. -/
theorem loader_local_write_owner {L : Launch} {mem0 : Mem0} {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X)
    {w : AsyncCopy.Ref} {a : Acc} {bs : List Byte} {g addr : Nat}
    (hw : X.MemWrites w a bs) (hc : a.Covers ⟨.local, g, addr⟩) :
    ∃ j, w = .thread (g, j) ∧ X.Access (g, j) a true :=
  local_write_owner hX hw rfl hc

/-- A `ptP` or `ptR` `.local` 32-bit sign-extending load (`ld.local.s32`) reads back the exact
sign-extended 64-bit word from the thread's own last `pgSt`/`rwSt` store. -/
theorem loader_local_pt_read {L : Launch} {mem0 : Mem0} {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X)
    {g base k0 k1 : Nat} {v : BitVec 64} {bs : List (Option Byte)} {dst a : Acc}
    (hwe : k0 < k1)
    (hdst : dst.loc = ⟨.local, g, base⟩ ∧ dst.size = 4)
    (ha : a.loc = ⟨.local, g, base⟩ ∧ a.size = 4)
    (hw : X.Writes (g, k0) dst (Value.bits 32 v).toBytes)
    (hr : X.Reads (g, k1) a bs)
    (hno : ∀ j d, k0 < j → j < k1 → X.Access (g, j) d true →
      ∀ k < 4, ¬ d.Covers ⟨.local, g, base + k⟩) :
    rebuild 3 bs = .ok (.bits 32 v) ∧
    (MemExt.sign 64).extendBits 32 (truncBits 32 v) = .bits 64 (sx32 (truncBits 32 v)) := by
  refine ⟨local_read_from_lastStore hX hwe hdst ha hw hr hno, ?_⟩
  simp [MemExt.extendBits, sx32]

/-- The two sub-steps of a `lw` `.local` two-word load (`ld.local.v2.u32`) read back the exact
low and high 32-bit halves of the 64-bit global row pointer stored by `ptS` (`st.local.b64`). -/
theorem loader_local_lw_read {L : Launch} {mem0 : Mem0} {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X)
    {g base k0 kLo kHi : Nat} {v : BitVec 64} {bsLo bsHi : List (Option Byte)}
    {dst aLo aHi : Acc}
    (hLo : k0 < kLo) (hHi : k0 < kHi)
    (hdst : dst.loc = ⟨.local, g, base⟩ ∧ dst.size = 8)
    (haLo : aLo.loc = ⟨.local, g, base⟩ ∧ aLo.size = 4)
    (haHi : aHi.loc = ⟨.local, g, base + 4⟩ ∧ aHi.size = 4)
    (hw : X.Writes (g, k0) dst (Value.bits 64 v).toBytes)
    (hrLo : X.Reads (g, kLo) aLo bsLo) (hrHi : X.Reads (g, kHi) aHi bsHi)
    (hnoLo : ∀ j d, k0 < j → j < kLo → X.Access (g, j) d true →
      ∀ k < 4, ¬ d.Covers ⟨.local, g, base + k⟩)
    (hnoHi : ∀ j d, k0 < j → j < kHi → X.Access (g, j) d true →
      ∀ k < 4, ¬ d.Covers ⟨.local, g, base + 4 + k⟩) :
    rebuild 3 bsLo = .ok (.bits 32 (truncBits 32 v)) ∧
    rebuild 3 bsHi = .ok (.bits 32 (BitVec.ofNat 64 (v.toNat / 2 ^ 32 % 2 ^ 32))) :=
  ⟨local_read_from_lastStore_b64_lo hX hLo hdst haLo hw hrLo hnoLo,
   local_read_from_lastStore_b64_hi hX hHi hdst haHi hw hrHi hnoHi⟩

/-! ## 3. Fast alignment & address helpers -/

private theorem mod32_mod8 (a : Nat) : a % 2 ^ 32 % 8 = a % 8 :=
  Nat.mod_mod_of_dvd _ (by decide)

private theorem mod64_mod8 (a : Nat) : a % 2 ^ 64 % 8 = a % 8 :=
  Nat.mod_mod_of_dvd _ (by decide)

private theorem wrapAddr32_mod8 {x : BitVec 64} {off : Int}
    (hx : x.toNat % 8 = 0) (ho : (BitVec.ofInt 64 off).toNat % 8 = 0) :
    wrapAddr 32 x off % 8 = 0 := by
  simp only [wrapAddr, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, mod64_mod8, mod32_mod8]
  omega

private theorem readBits_of_reg {L : Launch} {g w r : Nat} {t : TState} {x : BitVec 64}
    (hr : t.regs r = some (.bits w x)) :
    readBits L g t w (.reg r) = .ok (truncBits w x) := by
  simp [readBits, readReg, hr, bind, Except.bind, pure, Except.pure]

private theorem wrapAddr32_trunc (x : BitVec 64) (off : Int) :
    wrapAddr 32 (truncBits 32 x) off = wrapAddr 32 x off := by
  simp only [wrapAddr, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add]
  omega

private theorem mbarLoc_mod8 {L : Launch} {g r : Nat} {t : TState} {x : BitVec 64} {off : Int}
    (hr : t.regs r = some (.bits 32 x)) (hal : wrapAddr 32 x off % 8 = 0) :
    mbarLoc L g t r off = .ok (smLoc L g x off) := by
  have htr : (truncBits 32 (truncBits 32 x + BitVec.ofInt 64 off)).toNat = wrapAddr 32 x off :=
    wrapAddr32_trunc x off
  simp only [mbarLoc, sharedEffAddr, effAddr, readReg, hr, readBits_of_reg hr, htr, bind,
    Except.bind, pure, Except.pure, smLoc]
  rw [ite_eq_left hal]

private theorem sbW_mod8 {L : Launch} (h : L.sharedBase % 1024 = 0) : (sbW L).toNat % 8 = 0 := by
  simp only [sbW, BitVec.toNat_ofNat, mod64_mod8]; omega

private theorem addi_mod8 {x : BitVec 64} {c : Int}
    (hx : x.toNat % 8 = 0) (hc : (i32 c).toNat % 8 = 0) :
    (addi x c).toNat % 8 = 0 := by
  simp only [addi, r32, i32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, mod64_mod8,
    mod32_mod8] at hc ⊢
  omega

private theorem shl3_mod8 (s : BitVec 64) : (shl s 3).toNat % 8 = 0 := by
  have h3 : (i32 3).toNat = 3 := by decide
  show (if (i32 3).toNat ≥ 32 then (0 : BitVec 64)
    else truncBits 32 (r32 s <<< (i32 3).toNat)).toNat % 8 = 0
  rw [h3]
  simp only [show ¬ (3 ≥ 32) by decide, ↓reduceIte, truncBits, BitVec.toNat_ofNat,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, mod64_mod8, mod32_mod8]
  omega

private theorem add32_mod8 {x y : BitVec 64} (hx : x.toNat % 8 = 0) (hy : y.toNat % 8 = 0) :
    (add32 x y).toNat % 8 = 0 := by
  simp only [add32, r32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, mod64_mod8, mod32_mod8]
  omega

/-! ## 4. Generic event-site firing lemmas -/

private theorem fires_setMaxReg {L : Launch} {g pc n : Nat} {inc : Bool}
    {t : TState} {e : Event} {o : Option TState}
    (hv : SetMaxNReg.validCount n = true := by decide)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.setMaxReg inc n)) e o) :
    (∃ inst, e = ⟨pc, .setMaxReg inc n inst⟩) ∧ o = some (PTX.next t) := by
  rw [setMaxReg_tmpl hv] at hf
  obtain ⟨inst, he, ho⟩ := hf
  exact ⟨⟨inst, he⟩, ho⟩

private theorem fires_ld_global_or_ub {L : Launch} {g pc r d : Nat} {off : Int}
    {a : MemAccess} {t : TState} {e : Event} {o : Option TState} {x : BitVec 64}
    (hr : a.rule = some .threadAccess) (ha : a.kind = .load) (hsp : a.space = some .global)
    (hsem : a.sem = .weak) (hnc : a.nc = false) (hext : a.ext = .same) (hh : a.hints = {})
    (hregs : a.regs = [d]) (hw : a.elem.width = 32) (hbase : a.addr.base = .reg r 64)
    (hoff : a.addr.off = off) (hsub : t.sub = 0) (hreg : t.regs r = some (.bits 64 x))
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem a)) e o) :
    (∃ bs, e = ⟨pc, .rd (wordAcc (truncBits 64 x + BitVec.ofInt 64 off).toNat) bs⟩ ∧
      o = some (afterLoad t [d] bs)) ∨
    (∃ f, e = ⟨pc, .ub f⟩ ∧ o = none) := by
  have hlsp : a.locSpace? = some .global := by
    simp [MemAccess.locSpace?, ha, hext, hh, hsp, hbase]
  simp only [eventTmpl, memTmpl, hr, hlsp, hbase, ha, hsem, hnc, hoff, hregs, hw, loadTmpl,
    effAddr, readBits_of_reg hreg, bind, Except.bind, pure, Except.pure,
    List.length_cons, List.length_nil, Nat.zero_add, hsub] at hf
  cases hal : elemAcc ⟨.global, 0, (truncBits 64 x + BitVec.ofInt 64 off).toNat⟩ (32 / 8) 1 0 with
  | error f =>
    simp only [hal, Fires] at hf
    exact .inr ⟨f, hf.1, hf.2⟩
  | ok acc =>
    simp only [hal] at hf
    simp only [elemAcc] at hal
    split_ifs at hal with hok
    · simp only [pure, Except.pure, Except.ok.injEq] at hal
      subst hal
      simp only [Bool.false_eq_true, ↓reduceIte, Fires] at hf
      obtain ⟨bs, -, he, ho⟩ := hf
      exact .inl ⟨bs, by simpa [wordAcc, Loc.at] using he, ho⟩
    · simp only [pure, Except.pure, Except.ok.injEq] at hal
      subst hal
      simp only [Bool.false_eq_true, ↓reduceIte, Fires] at hf
      obtain ⟨bs, -, he, ho⟩ := hf
      exact .inl ⟨bs, by simpa [wordAcc, Loc.at] using he, ho⟩

private theorem fires_st_local_or_ub {L : Launch} {g pc r rs bw : Nat} {off : Int}
    {a : MemAccess} {t : TState} {e : Event} {o : Option TState} {x y : BitVec 64}
    (hr : a.rule = some .threadAccess) (ha : a.kind = .store) (hsp : a.space = some .local)
    (hsem : a.sem = .weak) (hnc : a.nc = false) (hh : a.hints = {}) (hvec : a.vec = 1)
    (hw : a.elem.width = bw) (hbw : bw = 32 ∨ bw = 64)
    (hbase : a.addr.base = .reg r 64) (hoff : a.addr.off = off)
    (hsrcs : a.srcs = [.reg rs]) (hsub : t.sub = 0)
    (hreg : t.regs r = some (.bits 64 x)) (hval : t.regs rs = some (.bits bw y))
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem a)) e o) :
    (∃ v', storeValue bw (.bits bw y) = .ok v' ∧
      e = ⟨pc, .wr (lacc g x off (bw / 8) 0) v'.toBytes⟩ ∧
      o = some (afterStore t a.srcs)) ∨
    (∃ f, e = ⟨pc, .ub f⟩ ∧ o = none) := by
  have hlsp : a.locSpace? = none := by simp [MemAccess.locSpace?, hsp]
  have htr : wrapAddr 64 (truncBits 64 x) off = wrapAddr 64 x off := by
    simp [wrapAddr, truncBits]
  have hloc : accessLoc L g t a = .ok ⟨.local, g, wrapAddr 64 x off⟩ := by
    simp [accessLoc, hsp, hbase, hoff, readBits_of_reg hreg, bind, Except.bind, pure,
      Except.pure, htr]
  have hrv : readValue L g t bw (.reg rs) = .ok (.bits bw y) := by
    rcases hbw with rfl | rfl <;> simp [readValue, readReg, hval, pure, Except.pure]
  have hstr : a.strongLocOk .local = true := by simp [MemAccess.strongLocOk, hsem]
  have hgo : a.hints.globalOnly = false := by rw [hh]; rfl
  simp only [eventTmpl, memTmpl, hr, hlsp, ha, hnc, hvec, hsrcs, hsub, accessTmpl,
    accessAcc, hloc, hw, bind, Except.bind, hgo, hstr,
    List.getElem?_cons_zero, Bool.false_or, Bool.false_and,
    show ((1 : Nat) == 8) = false by decide, show ((1 : Nat) == 4) = false by decide,
    ↓reduceIte, hrv] at hf
  cases hal : elemAcc ⟨.local, g, wrapAddr 64 x off⟩ (bw / 8) 1 0 with
  | error f => simp only [hal, Functor.map, Except.map, Fires] at hf; exact .inr ⟨f, hf.1, hf.2⟩
  | ok acc =>
    simp only [hal, Functor.map, Except.map] at hf
    simp only [elemAcc] at hal
    split_ifs at hal with hok
    simp only [pure, Except.pure, Except.ok.injEq] at hal
    subst hal
    cases hsv : storeValue bw (.bits bw y) with
    | error f => simp only [hsv, Fires] at hf; exact .inr ⟨f, hf.1, hf.2⟩
    | ok v' =>
      simp only [hsv, Fires] at hf
      exact .inl ⟨v', rfl, by simpa [lacc, MemAccess.semAcc, hsem] using hf.1, hsrcs ▸ hf.2⟩

private theorem fires_cpAsync_or_ub {L : Launch} {g pc db sb sz : Nat} {doff soff : Int}
    {srcSz : Opnd} {t : TState} {e : Event} {o : Option TState} {dw sw : BitVec 64}
    (hd : t.regs db = some (.bits 32 dw)) (hs : t.regs sb = some (.bits 64 sw))
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.cpAsync db doff sb soff sz (.size srcSz) none)) e o) :
    (∃ n, e = ⟨pc, .copy (AsyncCopy.Spec.mk
      { loc := ⟨.global, 0, (truncBits 64 sw + BitVec.ofInt 64 soff).toNat⟩, size := n }
      { loc := smLoc L g dw doff, size := sz }
      .asyncGroup .whole none true none)⟩ ∧ o = some (PTX.next t)) ∨
    (∃ f, e = ⟨pc, .ub f⟩ ∧ o = none) := by
  have htr32 : (truncBits 32 (truncBits 32 dw + BitVec.ofInt 64 doff)).toNat =
      wrapAddr 32 dw doff := wrapAddr32_trunc dw doff
  simp only [eventTmpl, cpAsyncTmpl, sharedEffAddr, effAddr, readReg, hd, readBits_of_reg hd,
    readBits_of_reg hs, htr32, bulkPolicy, bind, Except.bind, pure, Except.pure] at hf
  split_ifs at hf with hok
  · cases hss : cpAsyncSourceSize L g t sz (.size srcSz) with
    | error f => simp only [hss, ofExec, Fires] at hf; exact .inr ⟨f, hf.1, hf.2⟩
    | ok n =>
      simp only [hss, ofExec, Fires] at hf
      exact .inl ⟨n, by simpa [smLoc] using hf.1, hf.2⟩
  · simp only [throw, throwThe, MonadExceptOf.throw, ofExec, Fires] at hf
    exact .inr ⟨_, hf.1, hf.2⟩

private theorem fires_cpTensor_or_ub {L : Launch} {g pc dreg mbar : Nat}
    {doff moff : Int} {groupTwo : Bool} {mapOp : Opnd} {cs : List Opnd}
    {hint : Option Opnd} {mode : TensorMode}
    {t : TState} {e : Event} {o : Option TState} {mw : BitVec 64}
    (hmb : mbarLoc L g t mbar moff = .ok (smLoc L g mw moff))
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.cpTensor false groupTwo dreg doff mapOp cs mbar moff none mode hint)) e o) :
    (∃ a s, e = ⟨pc, .tensorIssue a s⟩ ∧ s.mbar = smLoc L g mw moff ∧
      o = some (PTX.next t)) ∨
    (∃ f, e = ⟨pc, .ub f⟩ ∧ o = none) := by
  simp only [eventTmpl, tensorTmpl, tensorLoadCopy, bind, Except.bind, pure, Except.pure] at hf
  cases hpol : cachePolicyRead L g t hint with
  | error f => simp only [hpol, ofExec, Fires] at hf; exact .inr ⟨f, hf.1, hf.2⟩
  | ok _ =>
    simp only [hpol] at hf
    cases htm : tensorMap L g t mapOp cs mode with
    | error f => simp only [htm, ofExec, Fires] at hf; exact .inr ⟨f, hf.1, hf.2⟩
    | ok p =>
      simp only [htm] at hf
      cases hdl : sharedEffAddr L g t false dreg doff with
      | error f => simp only [hdl, ofExec, Fires] at hf; exact .inr ⟨f, hf.1, hf.2⟩
      | ok dloc =>
        simp only [hdl] at hf
        by_cases hal : dloc.addr % 128 = 0
        · simp only [hal, ↓reduceIte, Bool.false_eq_true, hmb] at hf
          cases hcs : cs.mapM (readBits L g t 32) with
          | error f => simp only [hcs, ofExec, Fires] at hf; exact .inr ⟨f, hf.1, hf.2⟩
          | ok coords =>
            simp only [hcs] at hf
            cases hbox : requireBoxAligned (mode.transfer p.2.2)
                (fun axis => (BitVec.ofNat 32 (coords.getD axis.val 0).toNat).toInt) with
            | error f => simp only [hbox, ofExec, Fires] at hf; exact .inr ⟨f, hf.1, hf.2⟩
            | ok _ =>
              simp only [hbox] at hf
              cases groupTwo <;> simp only [↓reduceIte, Bool.false_eq_true] at hf <;>
                split_ifs at hf
              · simp only [ofExec, Fires] at hf; exact .inl ⟨p.1, _, hf.1, rfl, hf.2⟩
              · simp only [throw, throwThe, MonadExceptOf.throw, ofExec, Fires] at hf
                exact .inr ⟨_, hf.1, hf.2⟩
              · simp only [ofExec, Fires] at hf; exact .inl ⟨p.1, _, hf.1, rfl, hf.2⟩
              · simp only [throw, throwThe, MonadExceptOf.throw, ofExec, Fires] at hf
                exact .inr ⟨_, hf.1, hf.2⟩
        · simp only [hal, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, ofExec, Fires] at hf
          exact .inr ⟨_, hf.1, hf.2⟩

private theorem fires_elect_or_ub {L : Launch} {g pc p : Nat} {ty : Option DType}
    {d : Option Nat} {t : TState} {e : Event} {o : Option TState}
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.warp ⟨.elect, ty, [d, some p], [], some (.imm (-1))⟩)) e o) :
    (∃ inst ld, e = ⟨pc, .elect (2 ^ 32 - 1) inst ld⟩) ∨ (∃ f, e = ⟨pc, .ub f⟩ ∧ o = none) := by
  have hm : readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := by
    pcc_close [readBits, truncBits, pure, Except.pure]
  simp only [eventTmpl, warpTmpl, WarpInstr.rule, electTmpl] at hf
  rw [hm] at hf
  dsimp only at hf
  split_ifs at hf with hok
  · simp only [Fires] at hf
    obtain ⟨inst, ld, he, -⟩ := hf
    exact .inl ⟨inst, ld, by simpa using he⟩
  · simp only [Fires] at hf
    exact .inr ⟨_, hf.1, hf.2⟩

private theorem widenMbarScope_tml (pc : Nat) (m : Tmpl) :
    widenMbarScope Assumptions.all pc m = m := by
  have h : Assumptions.all.any (·.clusterScopeMbar pc) = false := rfl
  simp [widenMbarScope, h]

private theorem site_mbar_wait_cta {L : Launch} {g pc p base : Nat} {off : Int} {par : Opnd}
    {acq : Bool} {t : TState} {ins : Instr} {e : Event} {o : Option TState} {m : Loc}
    {pv : BitVec 64}
    (hc : kernel.code[pc]? = some ins)
    (hcode : kernel.code[pc]? = some ⟨none, .mbarWait p base off par acq .cta⟩)
    (hm : mbarLoc L g t base off = .ok m) (hp : readBits L g t 32 par = .ok pv)
    (hf : Fires pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    ∃ ok, e = ⟨pc, .wait m (pv.toNat % 2) ok acq .cta⟩ ∧
      o = some (PTX.next (setReg t p (.pred ok))) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  simp only [eventTmpl, tmaTmpl, widenMbarScope_tml, hm, hp, bind, Except.bind, pure, Except.pure,
    ofExec, Fires] at hf
  exact hf

private theorem site_mbar_arrive_cta {L : Launch} {g pc base : Nat} {off : Int}
    {tx count : Opnd} {rel : Bool} {st : Option Nat} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} {m : Loc} {bytes n : BitVec 64}
    (hc : kernel.code[pc]? = some ins)
    (hcode : kernel.code[pc]? = some ⟨none, .mbarArrive base off tx count false rel .cta st⟩)
    (hm : mbarLoc L g t base off = .ok m) (hbt : readBits L g t 32 tx = .ok bytes)
    (hbc : readBits L g t 32 count = .ok n)
    (hf : Fires pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    e = ⟨pc, .arrive m bytes.toNat n.toNat rel .cta⟩ ∧
      o = some (PTX.next (mbarStateDest t st)) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  simp only [eventTmpl, tmaTmpl, widenMbarScope_tml, hm, hbt, hbc, bind, Except.bind, pure,
    Except.pure, ofExec, Fires] at hf
  exact hf

/-! ## 5. Semantic register anchor equalities & O(1) framing helpers -/

private theorem rStart_eq :
    dstRegAt 26 = 1061 ∧ dstRegAt 35 = 1062 ∧ dstRegAt 174 = 1072 ∧ dstRegAt 4 = 1663 ∧
    dstRegAt 25 = 2535 ∧ dstRegAt 18 = 7289 ∧ dstRegAt 17 = 7290 ∧ dstRegAt 16 = 7291 ∧
    dstRegAt 20 = 7292 ∧ dstRegAt 21 = 7293 ∧ dstRegAt 22 = 7294 ∧ dstRegAt 23 = 7295 ∧
    dstRegAt 5 = 7492 ∧ dstRegAt 3 = 7493 ∧ dstRegAt 2 = 7494 ∧ dstRegAt 1 = 7495 ∧
    dstRegAt 9 = 7496 ∧ dstRegAt 8 = 7497 ∧ dstRegAt 7 = 7498 ∧ dstRegAt 6 = 7499 ∧
    dstRegAt 12 = 7502 ∧ dstRegAt 13 = 7503 ∧ dstRegAt 15 = 7504 ∧ dstRegAt 14 = 7505 ∧
    dstRegAt 19 = 7506 := by
  decide +kernel

private def startRegList : List Nat :=
  [1061, 1062, 1072, 1663, 2535, 7289, 7290, 7291, 7292, 7293, 7294, 7295, 7492, 7493, 7494,
   7495, 7496, 7497, 7498, 7499, 7502, 7503, 7504, 7505, 7506]

private theorem startRegs_frame {p : Params} {L : Launch} {g w : Nat} {t t' : TState}
    (h : StartRegs p L g w t) (heq : ∀ r ∈ startRegList, t'.regs r = t.regs r) :
    StartRegs p L g w t' := by
  have ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
        h19, h20, h21, h22, h23, h24⟩ := h
  simp only [StartRegs, rStart_eq] at *
  refine ⟨(heq _ (by simp [startRegList])).trans h0, (heq _ (by simp [startRegList])).trans h1,
    (heq _ (by simp [startRegList])).trans h2, (heq _ (by simp [startRegList])).trans h3,
    (heq _ (by simp [startRegList])).trans h4, (heq _ (by simp [startRegList])).trans h5,
    (heq _ (by simp [startRegList])).trans h6, (heq _ (by simp [startRegList])).trans h7,
    (heq _ (by simp [startRegList])).trans h8, (heq _ (by simp [startRegList])).trans h9,
    (heq _ (by simp [startRegList])).trans h10, (heq _ (by simp [startRegList])).trans h11,
    (heq _ (by simp [startRegList])).trans h12, (heq _ (by simp [startRegList])).trans h13,
    (heq _ (by simp [startRegList])).trans h14, (heq _ (by simp [startRegList])).trans h15,
    (heq _ (by simp [startRegList])).trans h16, (heq _ (by simp [startRegList])).trans h17,
    (heq _ (by simp [startRegList])).trans h18, (heq _ (by simp [startRegList])).trans h19,
    (heq _ (by simp [startRegList])).trans h20, (heq _ (by simp [startRegList])).trans h21,
    (heq _ (by simp [startRegList])).trans h22, (heq _ (by simp [startRegList])).trans h23,
    (heq _ (by simp [startRegList])).trans h24⟩

private theorem startRegs_over {p : Params} {L : Launch} {g w pc pc' sub : Nat}
    {regs : Nat → Option Value} {cf : Option Bool} {acc : List Value} {m : List (Nat × Value)}
    (h : StartRegs p L g w ⟨pc, regs, cf, sub, acc, none⟩)
    (hf : startRegList.all (freshFrom (m.map Prod.fst)) = true := by
      simp only [List.map_cons, List.map_nil]; decide +kernel) :
    StartRegs p L g w ⟨pc', toRegsOver m regs, cf, sub, acc, none⟩ :=
  startRegs_frame h fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp hf r hr)

private theorem rSetup_eq :
    dstRegAt 387 = 1087 ∧ dstRegAt 385 = 1086 ∧ dstRegAt 291 = 7169 ∧ dstRegAt 178 = 7170 ∧
    dstRegAt 355 = 7296 ∧ dstRegAt 425 = 7299 ∧ dstRegAt 435 = 7300 ∧ dstRegAt 438 = 7301 ∧
    dstRegAt 462 = 1088 ∧ dstRegAt 475 = 1089 ∧ dstRegAt 476 = 1090 ∧ dstRegAt 477 = 121 ∧
    dstRegAt 478 = 1091 ∧ dstRegAt 479 = 1092 ∧ dstRegAt 481 = 1093 ∧ dstRegAt 482 = 1094 ∧
    dstRegAt 484 = 1095 ∧ dstRegAt 485 = 7302 ∧ dstRegAt 357 = 1081 ∧ dstRegAt 359 = 1082 ∧
    dstRegAt 366 = 1083 ∧ dstRegAt 370 = 1084 ∧ dstRegAt 180 = 1073 ∧ dstRegAt 193 = 64 := by
  decide +kernel

private def setupRegList : List Nat :=
  [1087, 1086, 7169, 7170, 7296, 7299, 7300, 7301, 1088, 1089, 1090, 121, 1091, 1092, 1093,
   1094, 1095, 7302, 1081, 1082, 1083, 1084, 1073, 64]

private theorem setupRegs_frame {p : Params} {L : Launch} {g : Nat} {v : V} {t t' : TState}
    (h : SetupRegs p L g v t) (heq : ∀ r ∈ setupRegList, t'.regs r = t.regs r) :
    SetupRegs p L g v t' := by
  have ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
        h19, h20, h21, h22, h23⟩ := h
  simp only [SetupRegs, rSetup_eq] at *
  refine ⟨(heq _ (by simp [setupRegList])).trans h0, (heq _ (by simp [setupRegList])).trans h1,
    (heq _ (by simp [setupRegList])).trans h2, (heq _ (by simp [setupRegList])).trans h3,
    (heq _ (by simp [setupRegList])).trans h4, (heq _ (by simp [setupRegList])).trans h5,
    (heq _ (by simp [setupRegList])).trans h6, (heq _ (by simp [setupRegList])).trans h7,
    (heq _ (by simp [setupRegList])).trans h8, (heq _ (by simp [setupRegList])).trans h9,
    (heq _ (by simp [setupRegList])).trans h10, (heq _ (by simp [setupRegList])).trans h11,
    (heq _ (by simp [setupRegList])).trans h12, (heq _ (by simp [setupRegList])).trans h13,
    (heq _ (by simp [setupRegList])).trans h14, (heq _ (by simp [setupRegList])).trans h15,
    (heq _ (by simp [setupRegList])).trans h16, (heq _ (by simp [setupRegList])).trans h17,
    (heq _ (by simp [setupRegList])).trans h18, (heq _ (by simp [setupRegList])).trans h19,
    (heq _ (by simp [setupRegList])).trans h20, (heq _ (by simp [setupRegList])).trans h21,
    (heq _ (by simp [setupRegList])).trans h22, (heq _ (by simp [setupRegList])).trans h23⟩

private theorem setupRegs_over {p : Params} {L : Launch} {g pc pc' sub : Nat} {v : V}
    {regs : Nat → Option Value} {cf : Option Bool} {acc : List Value} {m : List (Nat × Value)}
    (h : SetupRegs p L g v ⟨pc, regs, cf, sub, acc, none⟩)
    (hf : setupRegList.all (freshFrom (m.map Prod.fst)) = true := by
      simp only [List.map_cons, List.map_nil]; decide +kernel) :
    SetupRegs p L g v ⟨pc', toRegsOver m regs, cf, sub, acc, none⟩ :=
  setupRegs_frame h fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp hf r hr)

private theorem szReady_frame {k lim : Nat} {len : BitVec 64} {t t' : TState}
    (h : SzReady k len lim t)
    (heq : ∀ j : Fin 16, j.val < lim →
      t'.regs (cpAsyncSzAt (cpPc k j)) = t.regs (cpAsyncSzAt (cpPc k j))) :
    SzReady k len lim t' :=
  fun j hj => (heq j hj).trans (h j hj)

private theorem szReady_extend {k : Nat} {len : BitVec 64} {i : Fin 16} {t t' : TState}
    (h : SzReady k len i.val t)
    (heq : ∀ j : Fin 16, j.val < i.val →
      t'.regs (cpAsyncSzAt (cpPc k j)) = t.regs (cpAsyncSzAt (cpPc k j)))
    (hi : t'.regs (cpAsyncSzAt (cpPc k i)) =
      some (w32 (sel (scmpi .gt .s len (8 * i.val)) (i32 16) (i32 0)))) :
    SzReady k len (i.val + 1) t' := by
  intro j hj
  by_cases hlt : j.val < i.val
  · exact (heq j hlt).trans (h j hlt)
  · have hjeq : j = i := Fin.ext (by omega)
    subst hjeq
    exact hi

/-! ## 6. Event shape theorem (`Ev`) for all 539 Loader sites -/

private def s01Get (pc : Nat) : Instr := (s01Instr pc).getD ⟨none, .ret⟩

private theorem s01_get_code {pc : Nat} (h : (s01Instr pc).isSome = true) :
    kernel.code[pc]? = some (s01Get pc) := by
  unfold s01Get
  cases hs : s01Instr pc with
  | none => simp [hs] at h
  | some ins => exact s01_code hs

private theorem fin2_all {N M : Nat} {f : Fin N → Fin M → Bool}
    (h : (List.finRange N).all (fun i => (List.finRange M).all (f i)) = true)
    (i : Fin N) (j : Fin M) : f i j = true :=
  List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_finRange i)) j (List.mem_finRange j)

private theorem fin3_all {N M K : Nat} {f : Fin N → Fin M → Fin K → Bool}
    (h : (List.finRange N).all (fun i => (List.finRange M).all
      (fun j => (List.finRange K).all (f i j))) = true)
    (i : Fin N) (j : Fin M) (k : Fin K) : f i j k = true :=
  List.all_eq_true.mp (fin2_all h i j) k (List.mem_finRange k)

private def pkFin (per : Per) (half : Bool) : Fin 6 :=
  ⟨pk per half, by cases per <;> cases half <;> decide⟩

private def scanFin : Scan → Fin 4
  | .first => 0 | .loop => 1 | .second => 2 | .loop2 => 3

private theorem localBase_mod4 {L : Launch} (h : L.localBase % 32 = 0) (c : Nat) :
    (L.localBase + c) % 2 ^ 64 % 4 = c % 4 := by omega

private theorem localBase_mod8 {L : Launch} (h : L.localBase % 32 = 0) (c : Nat) :
    (L.localBase + c) % 2 ^ 64 % 8 = c % 8 := by omega

private theorem add64_ofNat_w (a b : Nat) :
    add64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [add64, r64, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add]
  omega

private theorem shl64_2_fin2 (j : Fin 2) :
    shl64 (m64 (j.val : Int)) 2 = BitVec.ofNat 64 (4 * j.val) := by
  fin_cases j <;> decide

private theorem wrap64_zero_ofNat (n : Nat) :
    wrapAddr 64 (BitVec.ofNat 64 n) 0 = n % 2 ^ 64 := by
  simp [wrapAddr, truncBits]

private theorem wrap64_eight_ofNat (n : Nat) :
    wrapAddr 64 (BitVec.ofNat 64 n) 8 = (n + 8) % 2 ^ 64 := by
  simp only [wrapAddr, truncBits, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  omega

private theorem fires_ld_local_shape {L : Launch} {g pc r : Nat} {off : Int}
    {a : MemAccess} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    {x : BitVec 64} {sz : Nat}
    (hc : kernel.code[pc]? = some ins)
    (hcode : kernel.code[pc]? = some ⟨none, .mem a⟩)
    (hr : a.rule = some .threadAccess) (ha : a.kind = .load) (hsp : a.space = some .local)
    (hsem : a.sem = .weak) (hnc : a.nc = false) (hh : a.hints = {})
    (hvec : a.vec = 1 ∨ a.vec = 2) (hw : a.elem.width = 32)
    (hbase : a.addr.base = .reg r 64) (hoff : a.addr.off = off)
    (hreg : t.regs r = some (.bits 64 x))
    (hal : wrapAddr 64 x off % (4 * a.vec) = 0)
    (hsz : sz = 4) (hf : Fires pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    ∃ bs, e.kind = .rd (lacc g x off sz t.sub) bs := by
  have htr : wrapAddr 64 (truncBits 64 x) off = wrapAddr 64 x off := by
    simp [wrapAddr, truncBits]
  have hloc : accessLoc L g t a = .ok ⟨.local, g, wrapAddr 64 x off⟩ := by
    simp [accessLoc, hsp, hbase, hoff, readBits_of_reg hreg, bind, Except.bind, pure,
      Except.pure, htr]
  have hgo : a.hints.globalOnly = false := by rw [hh]; rfl
  have hleg : (a.hints.globalOnly || a.vec == 8 || (a.vec == 4 && a.elem.width == 64)) = false := by
    rw [hgo]; rcases hvec with hv | hv <;> simp [hv]
  have htmpl := tmpl_load_local_ext (A := Assumptions.all) hc hcode hsp hr ha hsem hnc hloc hleg
    (by simp [hw]) (by simpa [hw] using hal)
  rw [htmpl] at hf
  obtain ⟨bs, -, he, -⟩ := hf
  refine ⟨bs, ?_⟩
  rw [he]; simp [lacc, Loc.at, hw, hsz]

private theorem xl_xh_chk : (List.finRange 6).all (fun pkf => (List.finRange 16).all (fun i' =>
    let h' : Fin 2 := ⟨i'.val / 8, by omega⟩
    let lpc := lwPc pkf.val h'
    let xpc := xlPc pkf.val i'
    match s01Instr lpc, s01Instr xpc, s01Instr (xpc + 1) with
    | some ⟨none, .mem m⟩,
      some ⟨none, .warp ⟨.shfl .idx, some (.int .b 32), [some _],
        [.reg s0, .imm lane0, .imm 6175], some (.imm (-1))⟩⟩,
      some ⟨none, .warp ⟨.shfl .idx, some (.int .b 32), [some _],
        [.reg s1, .imm lane1, .imm 6175], some (.imm (-1))⟩⟩ =>
      (m.dsts == [some s0, some s1]) && (lane0 == (i'.val % 8 : Int)) &&
        (lane1 == (i'.val % 8 : Int))
    | _, _, _ => false)) = true := by decide +kernel

private theorem shape_xl_xh {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {per : Per} {half : Bool} {i : Fin 16} {v : V} {k : Fin 2} {t : TState} {ins : Instr}
    {e : Event} {o : Option TState} {isHi : Bool}
    (hat : AtD p L g w ⟨if isHi then .xh per half i else .xl per half i, v, k⟩ t)
    (hc : kernel.code[(if isHi then Site.xh per half i else .xl per half i).pc]? = some ins)
    (hf : Fires (if isHi then Site.xh per half i else .xl per half i).pc
      (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev p L g w ⟨if isHi then .xh per half i else .xl per half i, v, k⟩ e := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hm : readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := by
    pcc_close [readBits, truncBits, pure, Except.pure]
  have hok := fin2_all xl_xh_chk (pkFin per half) i
  dsimp only [pkFin] at hok
  split at hok
  · rename_i m0 d0 s0 lane0 d1 s1 lane1 hlw hxl hxh
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨hmd, hl0⟩, hl1⟩ := hok
    have hlw_k := s01_code hlw
    have hr0 : dstRegAt (lwPc (pk per half) ⟨i.val / 8, by omega⟩) = s0 := by
      simp [dstRegAt, hlw_k, hmd]
    have hr1 : dst1RegAt (lwPc (pk per half) ⟨i.val / 8, by omega⟩) = s1 := by
      simp [dst1RegAt, hlw_k, hmd]
    cases isHi with
    | false =>
      have hreg : t.regs s0 = some (w32 v.l0) := by
        have h := hat.2.2.2.2.2.2.1; rwa [hr0] at h
      have hva : readValue L g t 32 (.reg s0) = .ok (w32 v.l0) := by
        simp [readValue, readReg, hreg, pure, Except.pure]
      have hcode := s01_code hxl
      rw [hl0] at hcode
      simp only [Bool.false_eq_true, ↓reduceIte, Site.pc] at hc hf
      obtain ⟨recv, ok, he, -⟩ := site_shfl_idx (p := none) hc hcode hm (by decide) hb32 hva rfl
        (readBits_imm (n := i.val % 8) (by omega)) (readBits_imm (n := 6175) (by decide)) hf
      have hi8 : (BitVec.ofNat 64 (i.val % 8)).toNat = i.val % 8 := by
        simp only [BitVec.toNat_ofNat]; omega
      exact ⟨recv, ok, by rw [he]; simp only [hi8]; rfl⟩
    | true =>
      have hreg : t.regs s1 = some (w32 v.l1) := by
        have h := hat.2.2.2.2.2.2.2.1; rwa [hr1] at h
      have hva : readValue L g t 32 (.reg s1) = .ok (w32 v.l1) := by
        simp [readValue, readReg, hreg, pure, Except.pure]
      have hcode := s01_code hxh
      rw [hl1] at hcode
      simp only [↓reduceIte, Site.pc] at hc hf
      obtain ⟨recv, ok, he, -⟩ := site_shfl_idx (p := none) hc hcode hm (by decide) hb32 hva rfl
        (readBits_imm (n := i.val % 8) (by omega)) (readBits_imm (n := 6175) (by decide)) hf
      have hi8 : (BitVec.ofNat 64 (i.val % 8)).toNat = i.val % 8 := by
        simp only [BitVec.toNat_ofNat]; omega
      exact ⟨recv, ok, by rw [he]; simp only [hi8]; rfl⟩
  · contradiction

private theorem cp_chk : (List.finRange 6).all (fun pkf => (List.finRange 16).all (fun i' =>
    (List.finRange 2).all (fun c' =>
      let cpc := cpPc pkf.val i'
      let cpc0 := cpPc pkf.val 0
      let cpc1 := cpPc pkf.val 1
      match s01Instr cpc0, s01Instr cpc1, s01Instr cpc, s01Instr (cpc + c'.val) with
      | some ⟨none, .cpAsync d0 _ _ _ _ _ _⟩,
        some ⟨none, .cpAsync d1 _ _ _ _ _ _⟩,
        some ⟨none, .cpAsync _ _ s0 _ _ _ _⟩,
        some ⟨none, .cpAsync db doff sb soff 16 (.size (.reg _)) none⟩ =>
        (db == if i'.val % 2 == 0 then d0 else d1) && (sb == s0) &&
        (doff == ((2048 * (i'.val / 2) + 16384 * c'.val +
          if pkf.val == 1 then 32768 else 0 : Nat) : Int)) &&
        (soff == if c'.val == 0 then 0 else 128)
      | _, _, _, _ => false))) = true := by decide +kernel

private theorem shape_cp {p : Params} {L : Launch} {g w : Nat}
    {per : Per} {half : Bool} {i : Fin 16} {c : Fin 2} {v : V} {k : Fin 2} {t : TState}
    {ins : Instr} {e : Event} {o : Option TState}
    (hat : AtD p L g w ⟨.cp per half i c, v, k⟩ t)
    (hc : kernel.code[(Site.cp per half i c).pc]? = some ins)
    (hf : Fires (Site.cp per half i c).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev p L g w ⟨.cp per half i c, v, k⟩ e := by
  have hok := fin3_all cp_chk (pkFin per half) i c
  dsimp only [pkFin] at hok
  split at hok
  · rename_i d0 _ _ _ _ _ _ d1 _ _ _ _ _ _ _ _ s0 _ _ _ _ db doff sb soff szr hc0 hc1 hci hcic
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨hdb, hsb⟩, hdoff⟩, hsoff⟩ := hok
    have hci_k := s01_code hci
    have hc0_k := s01_code hc0
    have hc1_k := s01_code hc1
    have hcic_k := s01_code hcic
    obtain rfl := Option.some.inj (hc.symm.trans hcic_k)
    have hsrc : t.regs sb = some (w64 (add64 (v.x0 ||| v.x1 <<< 32)
        (if per = .warm ∧ half then and64 (zext (shl (tidW L g) 4)) 112
         else wideU2 (andi (shl (tidW L g) 3) 56)))) := by
      have h := hat.2.2.2.2.2.2.2.2.2.2.2.2.2.2 rfl
      have hsr : cpAsyncSrcAt (cpPc (pk per half) i) = sb := by
        rw [hsb]; unfold cpAsyncSrcAt; rw [hci_k]
      rwa [hsr] at h
    have hdst : t.regs db = some (w32 (if i.val % 2 = 0 then cpDstWord L g v per half
        else cpDstWordOdd L g v per half)) := by
      have hd0 : cpAsyncDstAt (cpPc (pk per half) 0) = d0 := by
        unfold cpAsyncDstAt; rw [hc0_k]
      have hd1 : cpAsyncDstAt (cpPc (pk per half) 1) = d1 := by
        unfold cpAsyncDstAt; rw [hc1_k]
      by_cases hev : i.val % 2 = 0
      · have hdb' : db = d0 := by simpa [hev] using hdb
        have h := hat.2.2.2.2.2.2.2.2.2.1 (.inr rfl)
        rw [hd0, ← hdb'] at h
        simpa [hev, cpDstWord] using h
      · have hdb' : db = d1 := by simpa [hev] using hdb
        have h := hat.2.2.2.2.2.2.2.2.2.2.1 (by
          by_cases hi1 : i.val = 1
          · exact .inr ⟨hi1, rfl⟩
          · exact .inl (by omega))
        rw [hd1, ← hdb'] at h
        simpa [hev, cpDstWordOdd] using h
    have hdoff' : doff = cpDstOff per half i c := by
      rw [hdoff]; unfold cpDstOff; cases per <;> cases half <;> rfl
    have hsoff' : soff = cpOff c := by
      rw [hsoff]; unfold cpOff; fin_cases c <;> rfl
    rcases fires_cpAsync_or_ub hdst hsrc hf with ⟨n, he, -⟩ | ⟨f, he, -⟩
    · refine .inl ⟨n, ?_⟩
      have htr : ∀ x : BitVec 64, truncBits 64 x = x := fun x => by
        apply BitVec.eq_of_toNat_eq; simp [truncBits, x.isLt]
      rw [he, hdoff', hsoff', htr]
    · exact .inr ⟨f, by rw [he]⟩
  · contradiction

private theorem commit_chk : (List.finRange 6).all (fun pkf =>
    match s01Instr (commitPc pkf.val) with
    | some ⟨none, .cpAsyncCommit⟩ => true
    | _ => false) = true := by decide +kernel

private theorem shape_commit {p : Params} {L : Launch} {g w : Nat}
    {per : Per} {half : Bool} {v : V} {k : Fin 2} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState}
    (hc : kernel.code[(Site.commit per half).pc]? = some ins)
    (hf : Fires (Site.commit per half).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev p L g w ⟨.commit per half, v, k⟩ e := by
  have hok := List.all_eq_true.mp commit_chk (pkFin per half) (List.mem_finRange _)
  dsimp only [pkFin] at hok
  split at hok
  · rename_i hcode
    obtain ⟨he, -⟩ := site_async_commit hc (s01_code hcode) hf
    simp [Ev, he]
  · contradiction

private theorem shape_arrive {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {per : Per} {half : Bool} {v : V} {k : Fin 2} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState}
    (hat : AtD p L g w ⟨.arrive per half, v, k⟩ t)
    (hc : kernel.code[(Site.arrive per half).pc]? = some ins)
    (hf : Fires (Site.arrive per half).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev p L g w ⟨.arrive per half, v, k⟩ e := by
  have hsb := sbW_mod8 hp.shared.1
  cases per <;> cases half
  · have hreg : t.regs 2535 = some (w32 (sbW L)) := by
      have h := hat.2.2.2.2.1.2.2.2.2.1; simp only [rStart_eq] at h; simpa [b32, w32, sbW] using h
    have hmb := mbarLoc_mod8 (L := L) (g := g) (off := 32) hreg
      (wrapAddr32_mod8 hsb (by decide))
    obtain ⟨he, -⟩ := site_async_arrive hc (s01_code (by kernel_rfl :
      s01Instr (arrivePc 0) = some ⟨none, .cpAsyncArrive true 2535 32 false⟩))
      (by simpa using hmb) (by intro h; cases h) hf
    simp [Ev, he]
  · have hreg : t.regs 2535 = some (w32 (sbW L)) := by
      have h := hat.2.2.2.2.1.2.2.2.2.1; simp only [rStart_eq] at h; simpa [b32, w32, sbW] using h
    have hmb := mbarLoc_mod8 (L := L) (g := g) (off := 40) hreg
      (wrapAddr32_mod8 hsb (by decide))
    obtain ⟨he, -⟩ := site_async_arrive hc (s01_code (by kernel_rfl :
      s01Instr (arrivePc 1) = some ⟨none, .cpAsyncArrive true 2535 40 false⟩))
      (by simpa using hmb) (by intro h; cases h) hf
    simp [Ev, he]
  · have hreg : t.regs 1122 = some (w32 (add32 (sbW L) (shl v.slot 3))) := by
      have h := hat.2.2.2.2.2.2.2.2.1
      rwa [show dstRegAt 958 = 1122 by decide +kernel] at h
    have hmb := mbarLoc_mod8 (L := L) (g := g) (off := 32) hreg
      (wrapAddr32_mod8 (add32_mod8 hsb (shl3_mod8 _)) (by decide))
    obtain ⟨he, -⟩ := site_async_arrive hc (s01_code (by kernel_rfl :
      s01Instr (arrivePc 2) = some ⟨none, .cpAsyncArrive true 1122 32 false⟩))
      (by simpa using hmb) (by intro h; cases h) hf
    simp [Ev, he]
  · have hreg : t.regs 1141 = some (w32 (add32 (sbW L) (shl (nslot v.slot) 3))) := by
      have h := hat.2.2.2.2.2.2.2.2.2.1
      rwa [show dstRegAt 1204 = 1141 by decide +kernel] at h
    have hmb := mbarLoc_mod8 (L := L) (g := g) (off := 32) hreg
      (wrapAddr32_mod8 (add32_mod8 hsb (shl3_mod8 _)) (by decide))
    obtain ⟨he, -⟩ := site_async_arrive hc (s01_code (by kernel_rfl :
      s01Instr (arrivePc 3) = some ⟨none, .cpAsyncArrive true 1141 32 false⟩))
      (by simpa using hmb) (by intro h; cases h) hf
    simp [Ev, he]
  · have hreg : t.regs 1151 = some (w32 (add32 (sbW L) (shl v.slot 3))) := by
      have h := hat.2.2.2.2.2.2.2.2.1
      rwa [show dstRegAt 1428 = 1151 by decide +kernel] at h
    have hmb := mbarLoc_mod8 (L := L) (g := g) (off := 32) hreg
      (wrapAddr32_mod8 (add32_mod8 hsb (shl3_mod8 _)) (by decide))
    obtain ⟨he, -⟩ := site_async_arrive hc (s01_code (by kernel_rfl :
      s01Instr (arrivePc 4) = some ⟨none, .cpAsyncArrive true 1151 32 false⟩))
      (by simpa using hmb) (by intro h; cases h) hf
    simp [Ev, he]
  · have hreg : t.regs 1171 = some (w32 (add32 (sbW L) (shl (nslot v.slot) 3))) := by
      have h := hat.2.2.2.2.2.2.2.2.2.1
      rwa [show dstRegAt 1609 = 1171 by decide +kernel] at h
    have hmb := mbarLoc_mod8 (L := L) (g := g) (off := 32) hreg
      (wrapAddr32_mod8 (add32_mod8 hsb (shl3_mod8 _)) (by decide))
    obtain ⟨he, -⟩ := site_async_arrive hc (s01_code (by kernel_rfl :
      s01Instr (arrivePc 5) = some ⟨none, .cpAsyncArrive true 1171 32 false⟩))
      (by simpa using hmb) (by intro h; cases h) hf
    simp [Ev, he]

private theorem lw_chk : (List.finRange 6).all (fun pkf => (List.finRange 2).all (fun h =>
    let baseReg := if pkf.val == 2 || pkf.val == 4 then 7293 else 7292
    let off : Int := if h.val == 0 then 0 else 8
    match s01Instr (lwPc pkf.val h) with
    | some ⟨none, .mem a⟩ =>
      (a.rule == some .threadAccess) && (a.kind == .load) && (a.space == some .local) &&
      (a.sem == .weak) && (!a.nc) && (a.hints == {}) && (a.vec == 2) && (a.elem.width == 32) &&
      (a.addr.base == .reg baseReg 64) && (a.addr.off == off)
    | _ => false)) = true := by decide +kernel

private theorem shape_lw {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {per : Per} {half : Bool} {h : Fin 2} {v : V} {k : Fin 2} {t : TState} {ins : Instr}
    {e : Event} {o : Option TState}
    (hat : AtD p L g w ⟨.lw per half h, v, k⟩ t)
    (hc : kernel.code[(Site.lw per half h).pc]? = some ins)
    (hf : Fires (Site.lw per half h).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev p L g w ⟨.lw per half h, v, k⟩ e := by
  have hok := fin2_all lw_chk (pkFin per half) h
  dsimp only [pkFin] at hok
  split at hok
  · rename_i a hcode
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hr, ha⟩, hsp⟩, hsem⟩, hnc⟩, hh⟩, hvec⟩, hw⟩, hbase⟩, hoff⟩ := hok
    have hlb := hp.localMemory.1
    have hsub : t.sub = k.val := hat.2.2.1
    have hreg : t.regs (if pk per half = 2 ∨ pk per half = 4 then 7293 else 7292) =
        some (w64 (if pk per half = 2 ∨ pk per half = 4 then lb L 32 else lb L 0)) := by
      split_ifs with hp24
      · have hr' := hat.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1
        simp only [rStart_eq] at hr'; simpa [b64, w64, lb] using hr'
      · have hr' := hat.2.2.2.2.1.2.2.2.2.2.2.2.2.1
        simp only [rStart_eq] at hr'; simpa [b64, w64, lb] using hr'
    have hbase' : a.addr.base =
        .reg (if pk per half = 2 ∨ pk per half = 4 then 7293 else 7292) 64 := by
      simpa using hbase
    have hoff' : a.addr.off = (if h.val = 0 then 0 else 8 : Int) := by simpa using hoff
    have hal : wrapAddr 64 (if pk per half = 2 ∨ pk per half = 4 then lb L 32 else lb L 0)
        (if h.val = 0 then 0 else 8 : Int) % (4 * a.vec) = 0 := by
      rw [hvec]; fin_cases h <;> split_ifs <;>
        simp [lb, wrap64_zero_ofNat, wrap64_eight_ofNat] <;> omega
    have hres := fires_ld_local_shape hc (s01_code hcode) hr ha hsp hsem hnc hh (.inr hvec) hw
      hbase' hoff' hreg hal rfl hf
    simpa [Ev, hsub] using hres
  · contradiction

private theorem pt_chk : (List.finRange 6).all (fun pkf =>
    let b := ptPPc pkf.val
    match s01Instr (b - 1), s01Instr b, s01Instr (b + 1), s01Instr (b + 2),
          s01Instr (b + 6), s01Instr (b + 8), s01Instr (b + 9) with
    | some ⟨none, .int iB⟩, some ⟨none, .mem aP⟩, some ⟨none, .int iC⟩, some ⟨none, .mem aR⟩,
      some ⟨none, .int iAd⟩, some ⟨none, .int iU⟩, some ⟨none, .mem aS⟩ =>
      match iB.dsts, iC.dsts, iAd.dsts, iU.dsts with
      | [some rB], [some rC], [some rAd], [some rU] =>
        (aP.rule == some .threadAccess) && (aP.kind == .load) && (aP.space == some .local) &&
        (aP.sem == .weak) && (!aP.nc) && (aP.hints == {}) && (aP.vec == 1) &&
        (aP.elem.width == 32) && (aP.addr.base == .reg rB 64) && (aP.addr.off == 0) &&
        (aR.rule == some .threadAccess) && (aR.kind == .load) && (aR.space == some .local) &&
        (aR.sem == .weak) && (!aR.nc) && (aR.hints == {}) && (aR.vec == 1) &&
        (aR.elem.width == 32) && (aR.addr.base == .reg rC 64) && (aR.addr.off == 0) &&
        (aS.rule == some .threadAccess) && (aS.kind == .store) && (aS.space == some .local) &&
        (aS.sem == .weak) && (!aS.nc) && (aS.hints == {}) && (aS.vec == 1) &&
        (aS.elem.width == 64) && (aS.addr.base == .reg rU 64) && (aS.addr.off == 0) &&
        (aS.srcs == [.reg rAd])
      | _, _, _, _ => false
    | _, _, _, _, _, _, _ => false) = true := by decide +kernel

private theorem shape_ptP {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {per : Per} {half : Bool} {it : Fin 2} {v : V} {k : Fin 2} {t : TState} {ins : Instr}
    {e : Event} {o : Option TState} (hk : k = 0)
    (hat : AtD p L g w ⟨.ptP per half it, v, k⟩ t)
    (hc : kernel.code[(Site.ptP per half it).pc]? = some ins)
    (hf : Fires (Site.ptP per half it).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev p L g w ⟨.ptP per half it, v, k⟩ e := by
  subst hk
  have hok := List.all_eq_true.mp pt_chk (pkFin per half) (List.mem_finRange _)
  dsimp only [pkFin] at hok
  split at hok
  · rename_i iB aP iC aR iAd iU aS hiB haP _ _ _ _ _
    split at hok
    · rename_i rB rC rAd rU hdB _ _ _
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hok
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hr, ha⟩, hsp⟩, hsem⟩, hnc⟩, hh⟩, hvec⟩, hw⟩, hbase⟩,
        hoff⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩,
        _⟩ := hok
      have hreg : t.regs rB = some (w64 (add64 (lb L 96) (shl64 (m64 it.val) 2))) := by
        have h := hat.2.2.2.2.2.2.1.2.2.2.1
        have hd : dstRegAt (ptPPc (pk per half) - 1) = rB := by
          unfold dstRegAt; rw [s01_code hiB]; simp [hdB]
        rwa [hd] at h
      have hlb := hp.localMemory.1
      have hal : wrapAddr 64 (add64 (lb L 96) (shl64 (m64 it.val) 2)) 0 % (4 * aP.vec) = 0 := by
        rw [hvec, shl64_2_fin2, lb, add64_ofNat_w, wrap64_zero_ofNat]; omega
      have hres := fires_ld_local_shape hc (s01_code haP) hr ha hsp hsem hnc hh (.inl hvec) hw
        hbase hoff hreg hal rfl hf
      simpa [Ev, hat.2.2.1] using hres
    · contradiction
  · contradiction

private theorem shape_ptR {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {per : Per} {half : Bool} {it : Fin 2} {v : V} {k : Fin 2} {t : TState} {ins : Instr}
    {e : Event} {o : Option TState} (hk : k = 0)
    (hat : AtD p L g w ⟨.ptR per half it, v, k⟩ t)
    (hc : kernel.code[(Site.ptR per half it).pc]? = some ins)
    (hf : Fires (Site.ptR per half it).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev p L g w ⟨.ptR per half it, v, k⟩ e := by
  subst hk
  have hok := List.all_eq_true.mp pt_chk (pkFin per half) (List.mem_finRange _)
  dsimp only [pkFin] at hok
  split at hok
  · rename_i iB aP iC aR iAd iU aS _ _ hiC haR _ _ _
    split at hok
    · rename_i rB rC rAd rU _ hdC _ _
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hok
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hr⟩, ha⟩, hsp⟩, hsem⟩, hnc⟩, hh⟩, hvec⟩, hw⟩, hbase⟩, hoff⟩,
        _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hok
      have hreg : t.regs rC = some (w64 (add64 (lb L 64) (shl64 (m64 it.val) 2))) := by
        have h := (hat.2.2.2.2.2.2.1.2.2.2.2.1 (by decide)).2
        have hd : dstRegAt (ptPPc (pk per half) + 1) = rC := by
          unfold dstRegAt; rw [s01_code hiC]; simp [hdC]
        rwa [hd] at h
      have hlb := hp.localMemory.1
      have hal : wrapAddr 64 (add64 (lb L 64) (shl64 (m64 it.val) 2)) 0 % (4 * aR.vec) = 0 := by
        rw [hvec, shl64_2_fin2, lb, add64_ofNat_w, wrap64_zero_ofNat]; omega
      have hres := fires_ld_local_shape hc (s01_code haR) hr ha hsp hsem hnc hh (.inl hvec) hw
        hbase hoff hreg hal rfl hf
      simpa [Ev, hat.2.2.1] using hres
    · contradiction
  · contradiction

private theorem shape_ptS {p : Params} {L : Launch} {g w : Nat}
    {per : Per} {half : Bool} {it : Fin 2} {v : V} {k : Fin 2} {t : TState} {ins : Instr}
    {e : Event} {o : Option TState} (hk : k = 0)
    (hat : AtD p L g w ⟨.ptS per half it, v, k⟩ t)
    (hc : kernel.code[(Site.ptS per half it).pc]? = some ins)
    (hf : Fires (Site.ptS per half it).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev p L g w ⟨.ptS per half it, v, k⟩ e := by
  subst hk
  have hok := List.all_eq_true.mp pt_chk (pkFin per half) (List.mem_finRange _)
  dsimp only [pkFin] at hok
  split at hok
  · rename_i iB aP iC aR iAd iU aS _ _ _ _ hiAd hiU haS
    split at hok
    · rename_i rB rC rAd rU _ _ hdAd hdU
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hok
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hr⟩, ha⟩, hsp⟩, hsem⟩, hnc⟩, hh⟩, hvec⟩, hw⟩, hbase⟩, hoff⟩,
          hsrcs⟩ := hok
      obtain rfl := Option.some.inj (hc.symm.trans (s01_code haS))
      have hreg : t.regs rU =
          some (w64 (add64 (if pk per half = 2 ∨ pk per half = 4 then lb L 32 else lb L 0)
            (shl64 (m64 it.val) 3))) := by
        have h := (hat.2.2.2.2.2.2.1.2.2.2.2.2 (by decide)).2.2
        have hd : dstRegAt (ptPPc (pk per half) + 8) = rU := by
          unfold dstRegAt; rw [s01_code hiU]; simp [hdU]
        rwa [hd] at h
      have hval : t.regs rAd =
          some (w64 (add64 (if pk per half % 2 = 0 then v.su.rd12 else v.su.rd13)
            (shl64 (mad64 (BitVec.ofNat 64
              (if pk per half % 2 = 0 then p.kLayout else p.vLayout).rowStride) (sx32 v.lr)
              (mul64 (BitVec.ofNat 64
                (if pk per half % 2 = 0 then p.kLayout else p.vLayout).pageStride)
                (sx32 v.lp))) 1))) := by
        have h := (hat.2.2.2.2.2.2.1.2.2.2.2.2 (by decide)).2.1
        have hd : dstRegAt (ptPPc (pk per half) + 6) = rAd := by
          unfold dstRegAt; rw [s01_code hiAd]; simp [hdAd]
        rwa [hd] at h
      rcases fires_st_local_or_ub hr ha hsp hsem hnc hh hvec hw (.inr rfl) hbase hoff hsrcs
          hat.2.2.1 hreg hval hf with ⟨v', hsv, he, -⟩ | ⟨f, he, -⟩
      · exact .inl ⟨v', hsv, by rw [he]⟩
      · exact .inr ⟨f, by rw [he]⟩
    · contradiction
  · contradiction

private theorem tma_te_chk : (List.finRange 7).all (fun tg => (List.finRange 3).all (fun e =>
    match s01Instr (tePc tg e) with
    | some ⟨none, .warp ⟨.elect, none, [_, some _], [], some (.imm (-1))⟩⟩ => true
    | _ => false)) = true := by decide +kernel

private theorem shape_te {p : Params} {L : Launch} {g w : Nat}
    {tg : Fin 7} {ei : Fin 3} {v : V} {k : Fin 2} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState}
    (hc : kernel.code[(Site.te tg ei).pc]? = some ins)
    (hf : Fires (Site.te tg ei).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev p L g w ⟨.te tg ei, v, k⟩ e := by
  have hok := fin2_all tma_te_chk tg ei
  split at hok
  · rename_i d pr hcode
    obtain rfl := Option.some.inj (hc.symm.trans (s01_code hcode))
    rcases fires_elect_or_ub hf with ⟨inst, ld, he⟩ | ⟨f, he, -⟩
    · exact .inl ⟨inst, ld, by rw [he], by rw [he]⟩
    · exact .inr ⟨f, by rw [he]⟩
  · contradiction

private def tmaBarOff (tg : Fin 7) : Int :=
  match tg.val with | 0 | 1 | 4 | 6 => 0 | 2 => 8 | _ => 328

private def tmaUsesSb (tg : Fin 7) : Bool :=
  match tg.val with | 0 | 2 | 3 | 5 => true | _ => false

private theorem tma_tc_chk : (List.finRange 7).all (fun tg => (List.finRange 2).all (fun c =>
    match s01Instr (tcPc tg 0), s01Instr (tcPc tg c) with
    | some ⟨none, .cpTensor false _ _ _ _ _ mb0 _ none _ _⟩,
      some ⟨none, .cpTensor false _ _ _ _ _ mb moff none _ _⟩ =>
      (mb == mb0) && (moff == tmaBarOff tg) && (if tmaUsesSb tg then mb == 2535 else true)
    | _, _ => false)) = true := by decide +kernel

private theorem shape_tc {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {tg : Fin 7} {c : Fin 2} {v : V} {k : Fin 2} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState}
    (hat : AtD p L g w ⟨.tc tg c, v, k⟩ t)
    (hc : kernel.code[(Site.tc tg c).pc]? = some ins)
    (hf : Fires (Site.tc tg c).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev p L g w ⟨.tc tg c, v, k⟩ e := by
  have hsb := sbW_mod8 hp.shared.1
  have hok := fin2_all tma_tc_chk tg c
  split at hok
  · rename_i _ _ _ _ _ mb0 _ _ _ _ _ _ _ _ mb moff _ _ h0 hc'
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨hmb_eq, hmoff⟩, hsb_r⟩ := hok
    have h0_k := s01_code h0
    obtain rfl := Option.some.inj (hc.symm.trans (s01_code hc'))
    have hmoff' : moff = (tmaBarSpec L tg).2 := by
      fin_cases tg <;> simpa [tmaBarSpec, tmaBarOff] using hmoff
    have hbar : mbarLoc L g t mb moff =
        .ok (smLoc L g (tmaBarSpec L tg).1 (tmaBarSpec L tg).2) := by
      have hreg2535 : t.regs 2535 = some (w32 (sbW L)) := by
        have h := hat.2.2.2.2.1.2.2.2.2.1
        simp only [rStart_eq] at h; simpa [b32, w32, sbW] using h
      have hbarReg : cpTensorBarAt (tcPc tg 0) = mb := by
        rw [hmb_eq]; unfold cpTensorBarAt; rw [h0_k]
      fin_cases tg <;> dsimp only at *
      · simp only [tmaUsesSb, ↓reduceIte, beq_iff_eq] at hsb_r
        rw [hsb_r, hmoff]; exact mbarLoc_mod8 hreg2535 (wrapAddr32_mod8 hsb (by decide))
      · have hr : t.regs (cpTensorBarAt (tcPc ⟨1, by decide⟩ 0)) = some (w32 (addi (sbW L) 320)) :=
          hat.2.2.2.2.2.1.2.2.1
        rw [hbarReg] at hr
        rw [hmoff]; exact mbarLoc_mod8 hr (wrapAddr32_mod8 (addi_mod8 hsb (by decide)) (by decide))
      · simp only [tmaUsesSb, ↓reduceIte, beq_iff_eq] at hsb_r
        rw [hsb_r, hmoff]; exact mbarLoc_mod8 hreg2535 (wrapAddr32_mod8 hsb (by decide))
      · simp only [tmaUsesSb, ↓reduceIte, beq_iff_eq] at hsb_r
        rw [hsb_r, hmoff]; exact mbarLoc_mod8 hreg2535 (wrapAddr32_mod8 hsb (by decide))
      · have hr : t.regs (cpTensorBarAt (tcPc ⟨4, by decide⟩ 0)) = some (w32 (addi (sbW L) 320)) :=
          hat.2.2.2.2.2.1.2.2.1
        rw [hbarReg] at hr
        rw [hmoff]; exact mbarLoc_mod8 hr (wrapAddr32_mod8 (addi_mod8 hsb (by decide)) (by decide))
      · simp only [tmaUsesSb, ↓reduceIte, beq_iff_eq] at hsb_r
        rw [hsb_r, hmoff]; exact mbarLoc_mod8 hreg2535 (wrapAddr32_mod8 hsb (by decide))
      · have hr : t.regs (cpTensorBarAt (tcPc ⟨6, by decide⟩ 0)) = some (w32 (addi (sbW L) 320)) :=
          hat.2.2.2.2.2.1.2.2.1
        rw [hbarReg] at hr
        rw [hmoff]; exact mbarLoc_mod8 hr (wrapAddr32_mod8 (addi_mod8 hsb (by decide)) (by decide))
    rw [← hmoff'] at hbar
    rcases fires_cpTensor_or_ub hbar hf with ⟨a, s, he, hsm, -⟩ | ⟨f, he, -⟩
    · exact .inl ⟨a, s, by rw [he], by rw [hsm, hmoff']⟩
    · exact .inr ⟨f, by rw [he]⟩
  · contradiction

private theorem tma_ta_chk : (List.finRange 7).all (fun tg =>
    match s01Instr (tcPc tg 0), s01Instr (taPc tg) with
    | some ⟨none, .cpTensor false _ _ _ _ _ mb0 _ none _ _⟩,
      some ⟨none, .mbarArrive mb moff (.reg _tx) (.imm 1) false true .cta _⟩ =>
      (mb == mb0) && (moff == tmaBarOff tg) && (if tmaUsesSb tg then mb == 2535 else true)
    | _, _ => false) = true := by decide +kernel

private theorem shape_ta {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {tg : Fin 7} {v : V} {k : Fin 2} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : AtD p L g w ⟨.ta tg, v, k⟩ t)
    (hc : kernel.code[(Site.ta tg).pc]? = some ins)
    (hf : Fires (Site.ta tg).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev p L g w ⟨.ta tg, v, k⟩ e := by
  have hsb := sbW_mod8 hp.shared.1
  have hok := List.all_eq_true.mp tma_ta_chk tg (List.mem_finRange _)
  split at hok
  · rename_i _ _ _ _ _ mb0 _ _ _ mb moff tx st h0 hta
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨hmb_eq, hmoff⟩, hsb_r⟩ := hok
    have h0_k := s01_code h0
    have hta_k := s01_code hta
    have htx : readBits L g t 32 (.reg tx) = .ok (i32 32768) := by
      have h := hat.2.2.2.2.2.2
      have htxr : mbarTxAt (taPc tg) = tx := by unfold mbarTxAt; rw [hta_k]
      rw [htxr] at h
      have htr : truncBits 32 (i32 32768) = i32 32768 := by decide
      simpa [htr] using readBits_of_reg h
    have hbar : mbarLoc L g t mb moff =
        .ok (smLoc L g (tmaBarSpec L tg).1 (tmaBarSpec L tg).2) := by
      have hreg2535 : t.regs 2535 = some (w32 (sbW L)) := by
        have h := hat.2.2.2.2.1.2.2.2.2.1
        simp only [rStart_eq] at h; simpa [b32, w32, sbW] using h
      have hbarReg : cpTensorBarAt (tcPc tg 0) = mb := by
        rw [hmb_eq]; unfold cpTensorBarAt; rw [h0_k]
      fin_cases tg <;> dsimp only at *
      · simp only [tmaUsesSb, ↓reduceIte, beq_iff_eq] at hsb_r
        rw [hsb_r, hmoff]; exact mbarLoc_mod8 hreg2535 (wrapAddr32_mod8 hsb (by decide))
      · have hr : t.regs (cpTensorBarAt (tcPc ⟨1, by decide⟩ 0)) = some (w32 (addi (sbW L) 320)) :=
          hat.2.2.2.2.2.1.2.2.1
        rw [hbarReg] at hr
        rw [hmoff]; exact mbarLoc_mod8 hr (wrapAddr32_mod8 (addi_mod8 hsb (by decide)) (by decide))
      · simp only [tmaUsesSb, ↓reduceIte, beq_iff_eq] at hsb_r
        rw [hsb_r, hmoff]; exact mbarLoc_mod8 hreg2535 (wrapAddr32_mod8 hsb (by decide))
      · simp only [tmaUsesSb, ↓reduceIte, beq_iff_eq] at hsb_r
        rw [hsb_r, hmoff]; exact mbarLoc_mod8 hreg2535 (wrapAddr32_mod8 hsb (by decide))
      · have hr : t.regs (cpTensorBarAt (tcPc ⟨4, by decide⟩ 0)) = some (w32 (addi (sbW L) 320)) :=
          hat.2.2.2.2.2.1.2.2.1
        rw [hbarReg] at hr
        rw [hmoff]; exact mbarLoc_mod8 hr (wrapAddr32_mod8 (addi_mod8 hsb (by decide)) (by decide))
      · simp only [tmaUsesSb, ↓reduceIte, beq_iff_eq] at hsb_r
        rw [hsb_r, hmoff]; exact mbarLoc_mod8 hreg2535 (wrapAddr32_mod8 hsb (by decide))
      · have hr : t.regs (cpTensorBarAt (tcPc ⟨6, by decide⟩ 0)) = some (w32 (addi (sbW L) 320)) :=
          hat.2.2.2.2.2.1.2.2.1
        rw [hbarReg] at hr
        rw [hmoff]; exact mbarLoc_mod8 hr (wrapAddr32_mod8 (addi_mod8 hsb (by decide)) (by decide))
    obtain ⟨he, -⟩ := site_mbar_arrive_cta hc hta_k hbar htx (readBits_imm (n := 1) (by decide)) hf
    rw [he]; simp [Ev]; rfl
  · contradiction

private theorem fires_shfl_gen {L : Launch} {g pc d s : Nat} {mode : ShflMode}
    {b c : Opnd} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    {sv bv cv : BitVec 64}
    (hb32 : L.block % 32 = 0)
    (hc : kernel.code[pc]? = some ins)
    (hcode : kernel.code[pc]? = some ⟨none,
      .warp ⟨.shfl mode, some (.int .b 32), [some d], [.reg s, b, c], some (.imm (-1))⟩⟩)
    (hs : t.regs s = some (w32 sv)) (hb : readBits L g t 32 b = .ok bv)
    (hcv : readBits L g t 32 c = .ok cv)
    (hf : Fires pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    ∃ recv ok, e = ⟨pc, .shfl mode (w32 sv) bv.toNat cv.toNat recv ok⟩ := by
  have hm : readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := by
    pcc_close [readBits, truncBits, pure, Except.pure]
  have ha : readValue L g t 32 (.reg s) = .ok (w32 sv) := by
    simp [readValue, readReg, hs, pure, Except.pure]
  obtain ⟨recv, ok, he, -⟩ :=
    site_shfl (p := none) hc hcode hm (by decide) hb32 ha rfl hb hcv hf
  exact ⟨recv, ok, he⟩

private theorem fires_vote_ballot {L : Launch} {g pc d pr : Nat} {t : TState} {ins : Instr}
    {e : Event} {o : Option TState} {pv : Bool}
    (hb32 : L.block % 32 = 0)
    (hc : kernel.code[pc]? = some ins)
    (hcode : kernel.code[pc]? = some ⟨none,
      .warp ⟨.vote .ballot false, some (.int .b 32), [some d], [.reg pr], some (.imm (-1))⟩⟩)
    (hp : t.regs pr = some (.pred pv))
    (hf : Fires pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    ∃ b, e = ⟨pc, .vote (2 ^ 32 - 1) pv b⟩ := by
  have hm : readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := by
    pcc_close [readBits, truncBits, pure, Except.pure]
  obtain ⟨b, he, -⟩ := site_vote hc hcode hm (by decide) hb32 hp hf
  exact ⟨b, by simpa using he⟩

private def pgPcs : Fin 3 → Nat × Nat × Nat
  | 0 => (503, 506, 511)
  | 1 => (946, 949, 953)
  | 2 => (1416, 1419, 1423)

private def pgRegPcs : Fin 3 → Nat × Nat × Nat × Nat × Nat
  | 0 => (502, 499, 505, 507, 510)
  | 1 => (945, 938, 948, 950, 952)
  | 2 => (1415, 1412, 1418, 1420, 1422)

private theorem pg_chk : (List.finRange 3).all (fun p =>
    match s01Instr (pgPcs p).1, s01Instr (pgPcs p).2.1, s01Instr (pgPcs p).2.2 with
    | some ⟨none, .mem aL⟩, some ⟨none, .mem aS⟩, some ⟨none, .mem aR⟩ =>
      (aL.rule == some .threadAccess) && (aL.kind == .load) && (aL.space == some .global) &&
      (aL.sem == .weak) && (aL.nc == false) && (aL.ext == .same) && (aL.hints == {}) &&
      (aL.regs == [dstRegAt (pgPcs p).1]) && (aL.elem.width == 32) && (aL.addr.off == 0) &&
      (aL.addr.base == .reg (dstRegAt (pgRegPcs p).1) 64) &&
      (aS.rule == some .threadAccess) && (aS.kind == .store) && (aS.space == some .local) &&
      (aS.sem == .weak) && (aS.nc == false) && (aS.hints == {}) && (aS.vec == 1) &&
      (aS.elem.width == 32) && (aS.addr.off == 0) &&
      (aS.addr.base == .reg (dstRegAt (pgRegPcs p).2.2.1) 64) &&
      (aS.srcs == [.reg (dstRegAt (pgRegPcs p).2.1)]) &&
      (aR.rule == some .threadAccess) && (aR.kind == .store) && (aR.space == some .local) &&
      (aR.sem == .weak) && (aR.nc == false) && (aR.hints == {}) && (aR.vec == 1) &&
      (aR.elem.width == 32) && (aR.addr.off == 0) &&
      (aR.addr.base == .reg (dstRegAt (pgRegPcs p).2.2.2.1) 64) &&
      (aR.srcs == [.reg (dstRegAt (pgRegPcs p).2.2.2.2)])
    | _, _, _ => false) = true := by decide +kernel

private theorem shape_pgLd {p : Params} {L : Launch} {g w : Nat}
    {per : Per} {it : Fin 2} {v : V} {k : Fin 2} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState}
    (hinv : (code p L g w).inv ⟨.pgLd per it, v, k⟩)
    (hat : AtD p L g w ⟨.pgLd per it, v, k⟩ t)
    (hc : kernel.code[(Site.pgLd per it).pc]? = some ins)
    (hf : Fires (Site.pgLd per it).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev p L g w ⟨.pgLd per it, v, k⟩ e := by
  have hk0 : k = 0 := by rcases hinv with h | h; exact h; simp [Site.midOk] at h
  have hsub : t.sub = 0 := by rw [hat.2.2.1, hk0]; rfl
  let pf : Fin 3 := match per with | .prime => 0 | .warm => 1 | .steady => 2
  have hok := List.all_eq_true.mp pg_chk pf (List.mem_finRange _)
  split at hok
  · rename_i aL aS aR hL hS hR
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    have hLk := s01_code hL
    have hins : ins = ⟨none, .mem aL⟩ := by
      cases per <;> exact Option.some.inj (hc.symm.trans hLk)
    subst hins
    have hreg : t.regs (dstRegAt (pgRegPcs pf).1) =
        some (w64 (add64 (if per = .prime then v.su.rd11 else ptRow p v)
          (wide4 (pgIdx (row0 p L g v per it))))) := by
      cases per
      · exact hat.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
      · exact hat.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
      · exact hat.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
    have hL' := hok.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    rcases fires_ld_global_or_ub hL'.1.1.1.1.1.1.1.1.1.1 hL'.1.1.1.1.1.1.1.1.1.2
        hL'.1.1.1.1.1.1.1.1.2 hL'.1.1.1.1.1.1.1.2 hL'.1.1.1.1.1.1.2 hL'.1.1.1.1.1.2
        hL'.1.1.1.1.2 hL'.1.1.1.2 hL'.1.1.2 hL'.2 hL'.1.2 hsub hreg hf with
      ⟨bs, he, -⟩ | ⟨f, he, -⟩
    · left; refine ⟨bs, ?_⟩; rw [he]; simp [truncBits]
    · exact .inr ⟨f, by rw [he]⟩
  · contradiction

private theorem shape_pgSt {p : Params} {L : Launch} {g w : Nat}
    {per : Per} {it : Fin 2} {v : V} {k : Fin 2} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState}
    (hinv : (code p L g w).inv ⟨.pgSt per it, v, k⟩)
    (hat : AtD p L g w ⟨.pgSt per it, v, k⟩ t)
    (hc : kernel.code[(Site.pgSt per it).pc]? = some ins)
    (hf : Fires (Site.pgSt per it).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev p L g w ⟨.pgSt per it, v, k⟩ e := by
  have hk0 : k = 0 := by rcases hinv with h | h; exact h; simp [Site.midOk] at h
  have hsub : t.sub = 0 := by rw [hat.2.2.1, hk0]; rfl
  let pf : Fin 3 := match per with | .prime => 0 | .warm => 1 | .steady => 2
  have hok := List.all_eq_true.mp pg_chk pf (List.mem_finRange _)
  split at hok
  · rename_i aL aS aR hL hS hR
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    have hSk := s01_code hS
    have hins : ins = ⟨none, .mem aS⟩ := by
      cases per <;> exact Option.some.inj (hc.symm.trans hSk)
    subst hins
    have h1 : t.regs (dstRegAt (pgRegPcs pf).2.1) = some (w32 v.pw) ∧
        t.regs (dstRegAt (pgRegPcs pf).2.2.1) =
          some (w64 (add64 (lb L 96) (wideU4 (i32 it.val)))) := by
      cases per
      · have h := hat.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
        exact ⟨h.1, h.2.2⟩
      · have h := hat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
        exact ⟨h.1, h.2.2⟩
      · have h := hat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
        exact ⟨h.1, h.2.2⟩
    rcases fires_st_local_or_ub
        hok.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
        hok.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
        hok.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
        hok.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
        hok.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
        hok.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
        hok.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
        hok.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 (.inl rfl)
        hok.1.1.1.1.1.1.1.1.1.1.1.1.2
        hok.1.1.1.1.1.1.1.1.1.1.1.1.1.2
        hok.1.1.1.1.1.1.1.1.1.1.1.2 hsub h1.2 h1.1 hf with
      ⟨v', hv', he, -⟩ | ⟨f, he, -⟩
    · exact .inl ⟨v', hv', by rw [he]⟩
    · exact .inr ⟨f, by rw [he]⟩
  · contradiction

private theorem shape_rwSt {p : Params} {L : Launch} {g w : Nat}
    {per : Per} {it : Fin 2} {v : V} {k : Fin 2} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState}
    (hinv : (code p L g w).inv ⟨.rwSt per it, v, k⟩)
    (hat : AtD p L g w ⟨.rwSt per it, v, k⟩ t)
    (hc : kernel.code[(Site.rwSt per it).pc]? = some ins)
    (hf : Fires (Site.rwSt per it).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev p L g w ⟨.rwSt per it, v, k⟩ e := by
  have hk0 : k = 0 := by rcases hinv with h | h; exact h; simp [Site.midOk] at h
  have hsub : t.sub = 0 := by rw [hat.2.2.1, hk0]; rfl
  let pf : Fin 3 := match per with | .prime => 0 | .warm => 1 | .steady => 2
  have hok := List.all_eq_true.mp pg_chk pf (List.mem_finRange _)
  split at hok
  · rename_i aL aS aR hL hS hR
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    have hRk := s01_code hR
    have hins : ins = ⟨none, .mem aR⟩ := by
      cases per <;> exact Option.some.inj (hc.symm.trans hRk)
    subst hins
    have h2 : t.regs (dstRegAt (pgRegPcs pf).2.2.2.1) =
          some (w64 (add64 (lb L 64) (wideU4 (i32 it.val)))) ∧
        t.regs (dstRegAt (pgRegPcs pf).2.2.2.2) =
          some (w32 (sub32 (row0 p L g v per it)
            (mul32 (pgIdx (row0 p L g v per it)) (i32 16)))) := by
      cases per
      · exact hat.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide)
      · exact hat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide)
      · exact hat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide)
    rcases fires_st_local_or_ub
        hok.1.1.1.1.1.1.1.1.1.1.2
        hok.1.1.1.1.1.1.1.1.1.2
        hok.1.1.1.1.1.1.1.1.2
        hok.1.1.1.1.1.1.1.2
        hok.1.1.1.1.1.1.2
        hok.1.1.1.1.1.2
        hok.1.1.1.1.2
        hok.1.1.1.2 (.inl rfl)
        hok.1.2
        hok.1.1.2
        hok.2 hsub h2.1 h2.2 hf with
      ⟨v', hv', he, -⟩ | ⟨f, he, -⟩
    · exact .inl ⟨v', hv', by rw [he]⟩
    · exact .inr ⟨f, by rw [he]⟩
  · contradiction

private def waitSitePc (i : Fin 17) : Nat :=
  match i.val with
  | 0 => slotPc 0 | 1 => slotPc 1 | 2 => slotPc 2 | 3 => slotPc 3 | 4 => slotPc 4 | 5 => slotPc 5
  | 6 => twPc 0 | 7 => twPc 1 | 8 => twPc 2 | 9 => twPc 3 | 10 => twPc 4 | 11 => twPc 5
  | 12 => twPc 6 | 13 => 1866 | 14 => 1877 | 15 => 1888 | _ => 1893

private theorem wait_chk : (List.finRange 17).all (fun i =>
    match s01Instr (waitSitePc i) with
    | some ⟨none, .mbarWait _ _ 0 (.reg _) true .cta⟩ => true
    | _ => false) = true := by decide +kernel

private theorem wait_par_reg_eq :
    mbarParAt (slotPc 2) = dstRegAt 374 ∧ mbarParAt (slotPc 4) = dstRegAt 374 ∧
    mbarParAt (twPc 4) = dstRegAt 675 ∧ mbarParAt (twPc 5) = dstRegAt 916 ∧
    mbarParAt (twPc 6) = dstRegAt 675 ∧ mbarParAt 1866 = dstRegAt 374 ∧
    mbarParAt 1893 = dstRegAt 372 := by decide +kernel

private theorem shape_wait_of {L : Launch} {g pc : Nat} {t : TState} {ins : Instr}
    {e : Event} {o : Option TState} {bw pw : BitVec 64} {idx : Fin 17}
    (hpc : pc = waitSitePc idx)
    (hba : t.regs (mbarAddrAt pc) = some (w32 bw))
    (hpa : t.regs (mbarParAt pc) = some (w32 pw))
    (hmod : bw.toNat % 8 = 0)
    (hc : kernel.code[pc]? = some ins)
    (hf : Fires pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    ∃ ok, e.kind = .wait (smLoc L g bw 0) ((truncBits 32 pw).toNat % 2) ok true .cta := by
  subst hpc
  have hok := List.all_eq_true.mp wait_chk idx (List.mem_finRange _)
  split at hok
  · rename_i p base pr hcode
    have hck := s01_code hcode
    have hbr : mbarAddrAt (waitSitePc idx) = base := by unfold mbarAddrAt; rw [hck]
    have hpr : mbarParAt (waitSitePc idx) = pr := by unfold mbarParAt; rw [hck]
    rw [hbr] at hba; rw [hpr] at hpa
    have hml := mbarLoc_mod8 (L := L) (g := g) hba
      (wrapAddr32_mod8 hmod (by decide : (BitVec.ofInt 64 0).toNat % 8 = 0))
    have hrb := readBits_of_reg (L := L) (g := g) hpa
    obtain ⟨ok, he, -⟩ := site_mbar_wait_cta hc hck hml hrb hf
    exact ⟨ok, by rw [he]⟩
  · contradiction

private theorem shape_slot {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {per : Per} {half : Bool} {v : V} {k : Fin 2} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState}
    (hat : AtD p L g w ⟨.slot per half, v, k⟩ t)
    (hc : kernel.code[(Site.slot per half).pc]? = some ins)
    (hf : Fires (Site.slot per half).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev p L g w ⟨.slot per half, v, k⟩ e := by
  have hsb := sbW_mod8 hp.shared.1
  cases per <;> cases half
  · exact shape_wait_of (idx := 0) rfl hat.2.2.2.2.2.2.1 hat.2.2.2.2.2.2.2
      (addi_mod8 hsb (by decide)) hc hf
  · exact shape_wait_of (idx := 1) rfl hat.2.2.2.2.2.2.2.2.2.1 hat.2.2.2.2.2.2.2.2.2.2
      (addi_mod8 hsb (by decide)) hc hf
  · exact shape_wait_of (idx := 2) rfl hat.2.2.2.2.2.2.2.2
      (by change t.regs (mbarParAt (slotPc 2)) = _; rw [wait_par_reg_eq.1]
          exact hat.2.2.2.2.2.2.1.2.2.2.1.2)
      (addi_mod8 (add32_mod8 hsb (shl3_mod8 _)) (by decide)) hc hf
  · exact shape_wait_of (idx := 3) rfl hat.2.2.2.2.2.2.2.2.2.2.1 hat.2.2.2.2.2.2.2.2.2.2.2
      (addi_mod8 (add32_mod8 hsb (shl3_mod8 _)) (by decide)) hc hf
  · exact shape_wait_of (idx := 4) rfl hat.2.2.2.2.2.2.2.2
      (by change t.regs (mbarParAt (slotPc 4)) = _; rw [wait_par_reg_eq.2.1]
          exact hat.2.2.2.2.2.2.1.2.1.2)
      (addi_mod8 (add32_mod8 hsb (shl3_mod8 _)) (by decide)) hc hf
  · exact shape_wait_of (idx := 5) rfl hat.2.2.2.2.2.2.2.2.2.2.2.1 hat.2.2.2.2.2.2.2.2.2.2.2.2
      (addi_mod8 (add32_mod8 hsb (shl3_mod8 _)) (by decide)) hc hf

private theorem shape_tw {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {tg : Fin 7} {v : V} {k : Fin 2} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : AtD p L g w ⟨.tw tg, v, k⟩ t)
    (hc : kernel.code[(Site.tw tg).pc]? = some ins)
    (hf : Fires (Site.tw tg).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev p L g w ⟨.tw tg, v, k⟩ e := by
  have hsb := sbW_mod8 hp.shared.1
  fin_cases tg <;> dsimp only at *
  · exact shape_wait_of (idx := 6) rfl hat.2.2.2.2.2.2.2.1 hat.2.2.2.2.2.2.2.2
      (addi_mod8 hsb (by decide)) hc hf
  · exact shape_wait_of (idx := 7) rfl hat.2.2.2.2.2.2.2.2.1 hat.2.2.2.2.2.2.2.2.2
      (addi_mod8 hsb (by decide)) hc hf
  · exact shape_wait_of (idx := 8) rfl hat.2.2.2.2.2.2.2.1 hat.2.2.2.2.2.2.2.2
      (addi_mod8 hsb (by decide)) hc hf
  · exact shape_wait_of (idx := 9) rfl hat.2.2.2.2.2.2.2.1 hat.2.2.2.2.2.2.2.2
      (addi_mod8 hsb (by decide)) hc hf
  · exact shape_wait_of (idx := 10) rfl hat.2.2.2.2.2.2.2.2
      (by change t.regs (mbarParAt (twPc 4)) = _; rw [wait_par_reg_eq.2.2.1]
          exact hat.2.2.2.2.2.2.1.1.2.1)
      (addi_mod8 hsb (by decide)) hc hf
  · exact shape_wait_of (idx := 11) rfl hat.2.2.2.2.2.2.2
      (by change t.regs (mbarParAt (twPc 5)) = _; rw [wait_par_reg_eq.2.2.2.1]
          exact hat.2.2.2.2.2.2.1.1.2.2.1)
      (addi_mod8 hsb (by decide)) hc hf
  · exact shape_wait_of (idx := 12) rfl hat.2.2.2.2.2.2.2.2
      (by change t.regs (mbarParAt (twPc 6)) = _; rw [wait_par_reg_eq.2.2.2.2.1]
          exact hat.2.2.2.2.2.2.1.2.1)
      (addi_mod8 hsb (by decide)) hc hf

private theorem shape_dw {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {j : Fin 3} {v : V} {k : Fin 2} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : AtD p L g w ⟨.dw j, v, k⟩ t)
    (hc : kernel.code[(Site.dw j).pc]? = some ins)
    (hf : Fires (Site.dw j).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev p L g w ⟨.dw j, v, k⟩ e := by
  have hsb := sbW_mod8 hp.shared.1
  fin_cases j <;> dsimp only at *
  · exact shape_wait_of (idx := 13) rfl hat.2.2.2.2.2.2.2.1
      (by change t.regs (mbarParAt 1866) = _; rw [wait_par_reg_eq.2.2.2.2.2.1]
          exact hat.2.2.2.2.2.2.2.2.2)
      (addi_mod8 (add32_mod8 hsb (shl3_mod8 _)) (by decide)) hc hf
  · exact shape_wait_of (idx := 14) rfl hat.2.2.2.2.2.2.2.1 hat.2.2.2.2.2.2.2.2.1
      (addi_mod8 (add32_mod8 hsb (shl3_mod8 _)) (by decide)) hc hf
  · exact shape_wait_of (idx := 15) rfl hat.2.2.2.2.2.2.2.1 hat.2.2.2.2.2.2.2.2
      (addi_mod8 (add32_mod8 hsb (shl3_mod8 _)) (by decide)) hc hf

private theorem shape_dq {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : AtD p L g w ⟨.dq, v, k⟩ t)
    (hc : kernel.code[(Site.dq).pc]? = some ins)
    (hf : Fires (Site.dq).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev p L g w ⟨.dq, v, k⟩ e :=
  shape_wait_of (idx := 16) rfl hat.2.2.2.2.2.1
    (by change t.regs (mbarParAt 1893) = _; rw [wait_par_reg_eq.2.2.2.2.2.2]; exact hat.2.2.2.2.2.2)
    (addi_mod8 (sbW_mod8 hp.shared.1) (by decide)) hc hf

private theorem drain_chk :
    (match s01Instr 1896, s01Instr 1900 with
    | some ⟨none, .warp ⟨.elect, _, [_, some _], [], some (.imm (-1))⟩⟩,
      some ⟨none, .mbarArrive 2535 8 (.reg _) (.imm 1) false true .cta _⟩ => true
    | _, _ => false) = true := by decide +kernel

private theorem shape_de {p : Params} {L : Launch} {g w : Nat}
    {v : V} {k : Fin 2} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hc : kernel.code[(Site.de).pc]? = some ins)
    (hf : Fires (Site.de).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev p L g w ⟨.de, v, k⟩ e := by
  have hok := drain_chk
  split at hok
  · rename_i hde _
    obtain rfl := Option.some.inj (hc.symm.trans (s01_code hde))
    rcases fires_elect_or_ub hf with ⟨inst, ld, he⟩ | ⟨f, he, -⟩
    · exact .inl ⟨inst, ld, by rw [he], by rw [he]⟩
    · exact .inr ⟨f, by rw [he]⟩
  · contradiction

private theorem shape_da {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : AtD p L g w ⟨.da, v, k⟩ t)
    (hc : kernel.code[(Site.da).pc]? = some ins)
    (hf : Fires (Site.da).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev p L g w ⟨.da, v, k⟩ e := by
  have hok := drain_chk
  split at hok
  · rename_i tx st _ hda
    have hdak := s01_code hda
    have hreg2535 : t.regs 2535 = some (w32 (sbW L)) := by
      have h := hat.2.2.2.2.1.2.2.2.2.1
      simp only [rStart_eq] at h; simpa [b32, w32, sbW] using h
    have hbar := mbarLoc_mod8 (L := L) (g := g) hreg2535
      (wrapAddr32_mod8 (sbW_mod8 hp.shared.1) (by decide : (BitVec.ofInt 64 8).toNat % 8 = 0))
    have htx : readBits L g t 32 (.reg tx) = .ok (i32 32768) := by
      have h : t.regs (mbarTxAt 1900) = some (w32 (i32 32768)) := hat.2.2.2.2.2
      have htxr : mbarTxAt 1900 = tx := by unfold mbarTxAt; rw [hdak]
      rw [htxr] at h
      have htr : truncBits 32 (i32 32768) = i32 32768 := by decide
      simpa [htr] using readBits_of_reg h
    obtain ⟨he, -⟩ := site_mbar_arrive_cta hc hdak hbar htx (readBits_imm (n := 1) (by decide)) hf
    rw [he]; rfl
  · contradiction

private theorem shape_exit {p : Params} {L : Launch} {g w : Nat}
    {v : V} {k : Fin 2} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hc : kernel.code[(Site.exit).pc]? = some ins)
    (hf : Fires (Site.exit).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev p L g w ⟨.exit, v, k⟩ e := by
  have hex : kernel.code[9205]? = some ⟨none, .ret⟩ := by
    simpa [Cert.Shard6.pc_exit_0, Cert.Shard6.instr_exit_0] using Cert.Shard6.code_exit_0
  obtain ⟨he, -⟩ := site_ret hc hex hf
  rw [he]; rfl

private def ldGlobalSpec : Fin 7 → Nat × Nat × Int
  | 0 => (186, 185, 0) | 1 => (245, 244, 0) | 2 => (1750, 1749, 0) | 3 => (1805, 1804, 0)
  | 4 => (381, 380, 0) | 5 => (382, 380, 4) | 6 => (385, 384, 0)

private theorem ld_global_chk : (List.finRange 7).all (fun i =>
    match s01Instr (ldGlobalSpec i).1 with
    | some ⟨none, .mem a⟩ =>
      (a.rule == some .threadAccess) && (a.kind == .load) && (a.space == some .global) &&
      (a.sem == .weak) && (a.nc == false) && (a.ext == .same) && (a.hints == {}) &&
      (a.regs == [dstRegAt (ldGlobalSpec i).1]) && (a.elem.width == 32) &&
      (a.addr.base == .reg (dstRegAt (ldGlobalSpec i).2.1) 64) &&
      (a.addr.off == (ldGlobalSpec i).2.2)
    | _ => false) = true := by decide +kernel

private theorem shape_ld_global_of {L : Launch} {g pc : Nat} {t : TState} {ins : Instr}
    {e : Event} {o : Option TState} {x : BitVec 64} {idx : Fin 7}
    (hpc : pc = (ldGlobalSpec idx).1) (hsub : t.sub = 0)
    (hreg : t.regs (dstRegAt (ldGlobalSpec idx).2.1) = some (.bits 64 x))
    (hc : kernel.code[pc]? = some ins)
    (hf : Fires pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    (∃ bs, e.kind = .rd (wordAcc (truncBits 64 x +
      BitVec.ofInt 64 (ldGlobalSpec idx).2.2).toNat) bs) ∨ ∃ f, e.kind = .ub f := by
  subst hpc
  have hok := List.all_eq_true.mp ld_global_chk idx (List.mem_finRange _)
  split at hok
  · rename_i a hcode
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain rfl := Option.some.inj (hc.symm.trans (s01_code hcode))
    rcases fires_ld_global_or_ub hok.1.1.1.1.1.1.1.1.1.1 hok.1.1.1.1.1.1.1.1.1.2
        hok.1.1.1.1.1.1.1.1.2 hok.1.1.1.1.1.1.1.2 hok.1.1.1.1.1.1.2 hok.1.1.1.1.1.2
        hok.1.1.1.1.2 hok.1.1.1.2 hok.1.1.2 hok.1.2 hok.2 hsub hreg hf with
      ⟨bs, he, -⟩ | ⟨f, he, -⟩
    · exact .inl ⟨bs, by rw [he]⟩
    · exact .inr ⟨f, by rw [he]⟩
  · contradiction

private theorem setmax_chk :
    (match s01Instr 179 with
    | some ⟨none, .setMaxReg _ n⟩ => SetMaxNReg.validCount n
    | _ => false) = true := by decide +kernel

private def downSpec : Fin 4 → Nat × Nat
  | 0 => (187, 182) | 1 => (247, 241) | 2 => (1751, 1746) | 3 => (1807, 1801)

private theorem down_chk : (List.finRange 4).all (fun i =>
    match s01Instr (downSpec i).1 with
    | some ⟨none, .warp ⟨.shfl .down, some (.int .b 32), [some _],
        [.reg s, .imm 1, .imm 31], some (.imm (-1))⟩⟩ => s == dstRegAt (downSpec i).2
    | _ => false) = true := by decide +kernel

private def upSpec (k : Fin 4) (j : Fin 6) : Nat × Nat :=
  match k.val, j.val with
  | 0, 0 => (206, 192) | 0, 1 => (210, 209) | 0, 2 => (214, 213)
  | 0, 3 => (218, 217) | 0, 4 => (222, 221) | 0, _ => (226, 225)
  | 1, 0 => (268, 192) | 1, 1 => (271, 270) | 1, 2 => (274, 273)
  | 1, 3 => (277, 276) | 1, 4 => (280, 279) | 1, _ => (283, 225)
  | 2, 0 => (1771, 1753) | 2, 1 => (1774, 1773) | 2, 2 => (1777, 1776)
  | 2, 3 => (1780, 1779) | 2, 4 => (1783, 1782) | 2, _ => (1786, 1785)
  | _, 0 => (1828, 1753) | _, 1 => (1831, 1830) | _, 2 => (1834, 1833)
  | _, 3 => (1837, 1836) | _, 4 => (1840, 1839) | _, _ => (1843, 1785)

private theorem up_total_chk : (List.finRange 4).all (fun k => (List.finRange 6).all (fun j =>
    match s01Instr (upSpec k j).1 with
    | some ⟨none, .warp ⟨.shfl mode, some (.int .b 32), [some _],
        [.reg s, .imm b, .imm c], some (.imm (-1))⟩⟩ =>
      (s == dstRegAt (upSpec k j).2) &&
      if j.val < 5 then (mode == .up) && (b == (2 ^ j.val : Int)) && (c == 0)
      else (mode == .idx) && (b == 31) && (c == 31)
    | _ => false)) = true := by decide +kernel

private theorem vote_pre_tiles_chk :
    (match s01Instr 297, s01Instr 1855, s01Instr 304, s01Instr 1860,
           s01Instr 308, s01Instr 1861 with
    | some ⟨none, .warp ⟨.vote .ballot false, some (.int .b 32), [some _], [.reg p0],
        some (.imm (-1))⟩⟩,
      some ⟨none, .warp ⟨.vote .ballot false, some (.int .b 32), [some _], [.reg p1],
        some (.imm (-1))⟩⟩,
      some ⟨none, .warp ⟨.shfl .idx, some (.int .b 32), [some _], [.reg s0, .reg b0, .imm 31],
        some (.imm (-1))⟩⟩,
      some ⟨none, .warp ⟨.shfl .idx, some (.int .b 32), [some _], [.reg s1, .reg b1, .imm 31],
        some (.imm (-1))⟩⟩,
      some ⟨none, .warp ⟨.shfl .idx, some (.int .b 32), [some _], [.reg t0, .reg c0, .imm 31],
        some (.imm (-1))⟩⟩,
      some ⟨none, .warp ⟨.shfl .idx, some (.int .b 32), [some _], [.reg t1, .reg c1, .imm 31],
        some (.imm (-1))⟩⟩ =>
      (p0 == dstRegAt 296) && (p1 == dstRegAt 1854) &&
      (s0 == dstRegAt 225) && (b0 == dstRegAt 303) &&
      (s1 == dstRegAt 1785) && (b1 == dstRegAt 1859) &&
      (t0 == dstRegAt 192) && (c0 == dstRegAt 298) &&
      (t1 == dstRegAt 1753) && (c1 == dstRegAt 1856)
    | _, _, _, _, _, _ => false) = true := by decide +kernel

private theorem shape_down {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {sc : Scan} {v : V} {k : Fin 2} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : AtD p L g w ⟨.down sc, v, k⟩ t)
    (hc : kernel.code[(Site.down sc).pc]? = some ins)
    (hf : Fires (Site.down sc).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev p L g w ⟨.down sc, v, k⟩ e := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hok := List.all_eq_true.mp down_chk (scanFin sc) (List.mem_finRange _)
  split at hok
  · rename_i d s hcode
    simp only [beq_iff_eq] at hok
    have hck : kernel.code[(Site.down sc).pc]? = some ⟨none, .warp ⟨.shfl .down,
        some (.int .b 32), [some d], [.reg s, .imm 1, .imm 31], some (.imm (-1))⟩⟩ := by
      cases sc <;> exact s01_code hcode
    have hr : t.regs s = some (w32 v.sc.w) := by
      rw [hok]; cases sc
      · exact hat.2.2.2.2.2.2.2
      · exact hat.2.2.2.2.2.2.2.1
      · exact hat.2.2.2.2.2.2.2
      · exact hat.2.2.2.2.2.2.2.1
    obtain ⟨recv, ok, he⟩ := fires_shfl_gen hb32 hc hck hr
      (readBits_imm (n := 1) (by decide)) (readBits_imm (n := 31) (by decide)) hf
    exact ⟨recv, ok, by rw [he]; rfl⟩
  · contradiction

private theorem shape_up_total {L : Launch} {m : Mem0} {p : Params} {g : Nat} (hp : Pre p L m)
    {sc : Scan} {j : Fin 6} {v : V} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hr : t.regs (dstRegAt (upSpec (scanFin sc) j).2) = some (w32 (partialAt L g v.sc j.val)))
    (hc : kernel.code[(upSpec (scanFin sc) j).1]? = some ins)
    (hf : Fires (upSpec (scanFin sc) j).1 (eventTmpl Assumptions.all L g t ins.op) e o) :
    if j.val < 5 then
      ∃ recv ok, e.kind = .shfl .up (w32 (partialAt L g v.sc j.val)) (2 ^ j.val) 0 recv ok
    else
      ∃ recv ok, e.kind = .shfl .idx (w32 (partialAt L g v.sc 5)) 31 31 recv ok := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hok := fin2_all up_total_chk (scanFin sc) j
  split at hok
  · rename_i mode d s b c hcode
    have hck := s01_code hcode
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨hs, hrest⟩ := hok
    rw [← hs] at hr
    split_ifs at hrest ⊢ with hlt
    · simp only [Bool.and_eq_true, beq_iff_eq] at hrest
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hrest
      have hb : readBits L g t 32 (.imm (2 ^ j.val : Int)) =
          .ok (BitVec.ofNat 64 (2 ^ j.val)) := by
        fin_cases j <;> simp_all <;> pcc_close [readBits, truncBits, pure, Except.pure]
      obtain ⟨recv, ok, he⟩ := fires_shfl_gen hb32 hc hck hr hb
        (readBits_imm (n := 0) (by decide)) hf
      have hlt64 : 2 ^ j.val < 2 ^ 64 := by fin_cases j <;> decide
      exact ⟨recv, ok, by rw [he]; simp; omega⟩
    · simp only [Bool.and_eq_true, beq_iff_eq] at hrest
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hrest
      have hj5 : j.val = 5 := by omega
      rw [hj5] at hr
      obtain ⟨recv, ok, he⟩ := fires_shfl_gen hb32 hc hck hr
        (readBits_imm (n := 31) (by decide)) (readBits_imm (n := 31) (by decide)) hf
      exact ⟨recv, ok, by rw [he]; rfl⟩
  · contradiction

private theorem shape_up {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {sc : Scan} {j : Fin 5} {v : V} {k : Fin 2} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState}
    (hat : AtD p L g w ⟨.up sc j, v, k⟩ t)
    (hc : kernel.code[(Site.up sc j).pc]? = some ins)
    (hf : Fires (Site.up sc j).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev p L g w ⟨.up sc j, v, k⟩ e := by
  have hpc : (Site.up sc j).pc = (upSpec (scanFin sc) ⟨j.val, by omega⟩).1 := by
    cases sc <;> fin_cases j <;> rfl
  have hr : t.regs (dstRegAt (upSpec (scanFin sc) ⟨j.val, by omega⟩).2) =
      some (w32 (partialAt L g v.sc j.val)) := by
    cases sc <;> fin_cases j
    all_goals dsimp only [upSpec, scanFin, partialAt]
    · exact hat.2.2.2.2.2.2.2.2.1
    · exact hat.2.2.2.2.2.2.2.2.1
    · exact hat.2.2.2.2.2.2.2.2.1
    · exact hat.2.2.2.2.2.2.2.2.1
    · exact hat.2.2.2.2.2.2.2.2.1
    · exact hat.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hat.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hat.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hat.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hat.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hat.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hat.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hat.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hat.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hat.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hat.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hat.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hat.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hat.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hat.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [hpc] at hc hf
  have h := shape_up_total hp (j := ⟨j.val, by omega⟩) hr hc hf
  simp only [j.isLt, ↓reduceIte] at h
  exact h

private theorem shape_total {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {sc : Scan} {v : V} {k : Fin 2} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : AtD p L g w ⟨.total sc, v, k⟩ t)
    (hc : kernel.code[(Site.total sc).pc]? = some ins)
    (hf : Fires (Site.total sc).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev p L g w ⟨.total sc, v, k⟩ e := by
  have hpc : (Site.total sc).pc = (upSpec (scanFin sc) 5).1 := by cases sc <;> rfl
  have hr : t.regs (dstRegAt (upSpec (scanFin sc) 5).2) =
      some (w32 (partialAt L g v.sc 5)) := by
    cases sc
    · exact hat.2.2.2.2.2.2.2.2.1
    · exact hat.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hat.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hat.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [hpc] at hc hf
  have h := shape_up_total hp (j := 5) hr hc hf
  simp only [show ¬ ((5 : Fin 6).val < 5) by decide, ↓reduceIte] at h
  exact h

private theorem shape_vote {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {second : Bool} {v : V} {k : Fin 2} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState}
    (hat : AtD p L g w ⟨.vote second, v, k⟩ t)
    (hc : kernel.code[(Site.vote second).pc]? = some ins)
    (hf : Fires (Site.vote second).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev p L g w ⟨.vote second, v, k⟩ e := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hok := vote_pre_tiles_chk
  split at hok
  · rename_i _ p0 _ p1 _ _ _ _ _ _ _ _ _ _ h0 h1 _ _ _ _
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    cases second
    · have hpr := hat.2.2.2.2.2.2.2.1
      rw [← hok.1.1.1.1.1.1.1.1.1] at hpr
      obtain ⟨b, he⟩ := fires_vote_ballot hb32 hc (s01_code h0) hpr hf
      exact ⟨b, by rw [he]; rfl⟩
    · have hpr := hat.2.2.2.2.2.2.2.1
      rw [← hok.1.1.1.1.1.1.1.1.2] at hpr
      obtain ⟨b, he⟩ := fires_vote_ballot hb32 hc (s01_code h1) hpr hf
      exact ⟨b, by rw [he]; rfl⟩
  · contradiction

private theorem truncBits_addi (x : BitVec 64) (n : Int) :
    truncBits 32 (addi x n) = addi x n := by simp [addi, r32, truncBits]

private theorem partialAt_five (L : Launch) (g : Nat) (c : SchedD) :
    partialAt L g c 5 = prefixD L g c := rfl

private theorem shape_pre {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {second : Bool} {v : V} {k : Fin 2} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState}
    (hat : AtD p L g w ⟨.pre second, v, k⟩ t)
    (hc : kernel.code[(Site.pre second).pc]? = some ins)
    (hf : Fires (Site.pre second).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev p L g w ⟨.pre second, v, k⟩ e := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hok := vote_pre_tiles_chk
  split at hok
  · rename_i _ _ _ _ _ s0 b0 _ s1 b1 _ _ _ _ _ _ h0 h1 _ _
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    have htr := truncBits_addi (popc v.sc.bal) (-1)
    cases second
    · have hs := hat.2.2.2.2.2.2.2.2.2.1
      have hb := hat.2.2.2.2.2.2.2.2.2.2.2.1
      rw [← hok.1.1.1.1.1.1.1.2] at hs; rw [← hok.1.1.1.1.1.1.2] at hb
      obtain ⟨recv, ok, he⟩ := fires_shfl_gen hb32 hc (s01_code h0) hs
        (by have h := readBits_of_reg (L := L) (g := g) hb; rw [htr] at h; exact h)
        (readBits_imm (n := 31) (by decide)) hf
      exact ⟨recv, ok, by rw [he, ← partialAt_five]; rfl⟩
    · have hs := hat.2.2.2.2.2.2.2.2.1
      have hb := hat.2.2.2.2.2.2.2.2.2.2
      rw [← hok.1.1.1.1.1.2] at hs; rw [← hok.1.1.1.1.2] at hb
      obtain ⟨recv, ok, he⟩ := fires_shfl_gen hb32 hc (s01_code h1) hs
        (by have h := readBits_of_reg (L := L) (g := g) hb; rw [htr] at h; exact h)
        (readBits_imm (n := 31) (by decide)) hf
      exact ⟨recv, ok, by rw [he, ← partialAt_five]; rfl⟩
  · contradiction

private theorem shape_tiles {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {second : Bool} {v : V} {k : Fin 2} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState}
    (hat : AtD p L g w ⟨.tiles second, v, k⟩ t)
    (hc : kernel.code[(Site.tiles second).pc]? = some ins)
    (hf : Fires (Site.tiles second).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev p L g w ⟨.tiles second, v, k⟩ e := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hok := vote_pre_tiles_chk
  split at hok
  · rename_i _ _ _ _ _ _ _ _ _ _ _ t0 c0 _ t1 c1 _ _ _ _ h0 h1
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    have htr : truncBits 32 (popc v.sc.bal) = popc v.sc.bal := by
      apply BitVec.eq_of_toNat_eq
      simp only [truncBits, popc, BitVec.toNat_ofNat]
      have hle : (List.filter (v.sc.bal.toNat % 2 ^ 32 % 2 ^ 64).testBit
          (List.range 32)).length ≤ 32 := by
        calc _ ≤ (List.range 32).length := List.length_filter_le _ _
          _ = 32 := List.length_range
      omega
    cases second
    · have hs := hat.2.2.2.2.2.2.2.2.1
      have hb := hat.2.2.2.2.2.2.2.2.2.1
      rw [← hok.1.1.1.2] at hs; rw [← hok.1.1.2] at hb
      obtain ⟨recv, ok, he⟩ := fires_shfl_gen hb32 hc (s01_code h0) hs
        (by simpa [htr] using readBits_of_reg hb) (readBits_imm (n := 31) (by decide)) hf
      exact ⟨recv, ok, by rw [he]; rfl⟩
    · have hs := hat.2.2.2.2.2.2.2.1
      have hb := hat.2.2.2.2.2.2.2.2
      rw [← hok.1.2] at hs; rw [← hok.2] at hb
      obtain ⟨recv, ok, he⟩ := fires_shfl_gen hb32 hc (s01_code h1) hs
        (by simpa [htr] using readBits_of_reg hb) (readBits_imm (n := 31) (by decide)) hf
      exact ⟨recv, ok, by rw [he]; rfl⟩
  · contradiction

/-- **Event-shape theorem for all 539 Loader sites.** -/
public theorem shape {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m) :
    ∀ {d : D} {t : TState} {ins : Instr} {e : Event} {o : Option TState},
      (code p L g w).inv d → AtD p L g w d t →
      kernel.code[d.site.pc]? = some ins →
      Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o →
      Ev p L g w d e := by
  intro d t ins e o hinv hat hc hf
  rcases d with ⟨s, v, k⟩
  cases s with
  | setmax =>
    have hok := setmax_chk
    split at hok
    · rename_i inc n hcode
      obtain rfl := Option.some.inj (hc.symm.trans (s01_code hcode))
      obtain ⟨⟨inst, he⟩, -⟩ := fires_setMaxReg hok hf
      exact ⟨inc, n, inst, by rw [he]⟩
    · contradiction
  | word sc =>
    have hk0 : k = 0 := by rcases hinv with h | h; exact h; simp [Site.midOk] at h
    have hsub : t.sub = 0 := by rw [hat.2.2.1, hk0]; rfl
    cases sc
    · simpa [Ev, ldGlobalSpec, addrU] using
        shape_ld_global_of (idx := 0) rfl hsub hat.2.2.2.2.2.2.2 hc hf
    · simpa [Ev, ldGlobalSpec, addrS] using
        shape_ld_global_of (idx := 1) rfl hsub hat.2.2.2.2.2.2.2 hc hf
    · simpa [Ev, ldGlobalSpec, addrU] using
        shape_ld_global_of (idx := 2) rfl hsub hat.2.2.2.2.2.2.2 hc hf
    · simpa [Ev, ldGlobalSpec, addrS] using
        shape_ld_global_of (idx := 3) rfl hsub hat.2.2.2.2.2.2.2 hc hf
  | down sc => exact shape_down hp hat hc hf
  | up sc j => exact shape_up hp hat hc hf
  | total sc => exact shape_total hp hat hc hf
  | vote second => exact shape_vote hp hat hc hf
  | pre second => exact shape_pre hp hat hc hf
  | tiles second => exact shape_tiles hp hat hc hf
  | q0 =>
    have hk0 : k = 0 := by rcases hinv with h | h; exact h; simp [Site.midOk] at h
    have hsub : t.sub = 0 := by rw [hat.2.2.1, hk0]; rfl
    simpa [Ev, ldGlobalSpec, addrS, truncBits] using shape_ld_global_of (idx := 4) rfl hsub
      hat.2.2.2.2.2.2.2.2.2.1 hc hf
  | q1 =>
    have hk0 : k = 0 := by rcases hinv with h | h; exact h; simp [Site.midOk] at h
    have hsub : t.sub = 0 := by rw [hat.2.2.1, hk0]; rfl
    simpa [Ev, ldGlobalSpec, addrS, truncBits] using shape_ld_global_of (idx := 5) rfl hsub
      hat.2.2.2.2.2.2.2.2.2.1 hc hf
  | uk =>
    have hk0 : k = 0 := by rcases hinv with h | h; exact h; simp [Site.midOk] at h
    have hsub : t.sub = 0 := by rw [hat.2.2.1, hk0]; rfl
    simpa [Ev, ldGlobalSpec, addrS, truncBits] using shape_ld_global_of (idx := 6) rfl hsub
      hat.2.2.2.2.2.2.2.2.1 hc hf
  | pgLd per it => exact shape_pgLd hinv hat hc hf
  | pgSt per it => exact shape_pgSt hinv hat hc hf
  | rwSt per it => exact shape_rwSt hinv hat hc hf
  | slot per half => exact shape_slot hp hat hc hf
  | ptP per half it =>
    exact shape_ptP hp (by rcases hinv with h | h; exact h; simp [Site.midOk] at h) hat hc hf
  | ptR per half it =>
    exact shape_ptR hp (by rcases hinv with h | h; exact h; simp [Site.midOk] at h) hat hc hf
  | ptS per half it =>
    exact shape_ptS (by rcases hinv with h | h; exact h; simp [Site.midOk] at h) hat hc hf
  | lw per half h => exact shape_lw hp hat hc hf
  | xl per half i => exact shape_xl_xh (isHi := false) hp hat hc hf
  | xh per half i => exact shape_xl_xh (isHi := true) hp hat hc hf
  | cp per half i c => exact shape_cp hat hc hf
  | commit per half => exact shape_commit hc hf
  | arrive per half => exact shape_arrive hp hat hc hf
  | tw tg => exact shape_tw hp hat hc hf
  | te tg j => exact shape_te hc hf
  | ta tg => exact shape_ta hp hat hc hf
  | tc tg c => exact shape_tc hp hat hc hf
  | dw j => exact shape_dw hp hat hc hf
  | dq => exact shape_dq hp hat hc hf
  | de => exact shape_de hc hf
  | da => exact shape_da hp hat hc hf
  | exit => exact shape_exit hc hf

/-! ## 7. `stepAt` for all 539 Loader sites -/

/-! ### 7.0 Framing & local-step helpers -/

private theorem inv_k0 {p : Params} {L : Launch} {g w : Nat} {s : Site} {v : V} {k : Fin 2}
    (hinv : (code p L g w).inv ⟨s, v, k⟩) (hnot : ¬ s.midOk k) : k = 0 := by
  rcases hinv with h | h
  · exact h
  · exact (hnot h).elim

private theorem setReg_regs_ne {t : TState} {d r : Nat} {val : Value} (hne : r ≠ d) :
    (setReg t d val).regs r = t.regs r := by
  simp [setReg, hne]

private theorem setReg_regs_eq {t : TState} {d : Nat} {val : Value} :
    (setReg t d val).regs d = some val := by
  simp [setReg]

private theorem next_regs (t : TState) : (PTX.next t).regs = t.regs := rfl

private theorem startRegs_of_ne {p : Params} {L : Launch} {g w : Nat} {t t' : TState}
    (h : StartRegs p L g w t) (heq : ∀ r ∈ startRegList, t'.regs r = t.regs r) :
    StartRegs p L g w t' := startRegs_frame h heq

private theorem setupRegs_of_ne {p : Params} {L : Launch} {g : Nat} {v : V} {t t' : TState}
    (h : SetupRegs p L g v t) (heq : ∀ r ∈ setupRegList, t'.regs r = t.regs r) :
    SetupRegs p L g v t' := setupRegs_frame h heq

private def packetFixedRegs : List Nat :=
  startRegList ++ setupRegList ++
  ([371, 374, 538, 541, 675, 803, 906, 907, 912, 913, 916, 926, 958, 991, 995, 1001,
    1140, 1204, 1227, 1233, 1237, 1354, 1428, 1467, 1605, 1609, 1387, 1389, 1390,
    1394, 1395, 1396, 1397, 1459, 1463, 1142, 1607].map dstRegAt)

private theorem ringRegs_frame {v : V} {t t' : TState} (h : RingRegs v t)
    (heq : ∀ r ∈ packetFixedRegs, t'.regs r = t.regs r) : RingRegs v t' :=
  ⟨(heq _ (by simp [packetFixedRegs])).trans h.1, (heq _ (by simp [packetFixedRegs])).trans h.2⟩

private theorem warmRegs_frame {L : Launch} {g w : Nat} {v : V} {t t' : TState}
    (h : WarmRegs L g w v t)
    (heq : ∀ r ∈ packetFixedRegs, t'.regs r = t.regs r) : WarmRegs L g w v t' := by
  obtain ⟨h1, h2, h3, hr, h4, h5, h6, h7, h8⟩ := h
  exact ⟨(heq _ (by simp [packetFixedRegs])).trans h1, (heq _ (by simp [packetFixedRegs])).trans h2,
    (heq _ (by simp [packetFixedRegs])).trans h3, ringRegs_frame hr heq,
    (heq _ (by simp [packetFixedRegs])).trans h4, (heq _ (by simp [packetFixedRegs])).trans h5,
    (heq _ (by simp [packetFixedRegs])).trans h6, (heq _ (by simp [packetFixedRegs])).trans h7,
    (heq _ (by simp [packetFixedRegs])).trans h8⟩

private theorem steadyRegs_frame {p : Params} {L : Launch} {g : Nat} {v : V} {t t' : TState}
    (h : SteadyRegs p L g v t)
    (heq : ∀ r ∈ packetFixedRegs, t'.regs r = t.regs r) : SteadyRegs p L g v t' := by
  obtain ⟨h1, hr, h2, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨(heq _ (by simp [packetFixedRegs])).trans h1, ringRegs_frame hr heq,
    (heq _ (by simp [packetFixedRegs])).trans h2,
    (heq _ (by simp [packetFixedRegs])).trans h4, (heq _ (by simp [packetFixedRegs])).trans h5,
    (heq _ (by simp [packetFixedRegs])).trans h6, (heq _ (by simp [packetFixedRegs])).trans h7,
    (heq _ (by simp [packetFixedRegs])).trans h8, (heq _ (by simp [packetFixedRegs])).trans h9,
    (heq _ (by simp [packetFixedRegs])).trans h10⟩

private theorem steadyRowRegs_frame {L : Launch} {g : Nat} {t t' : TState}
    (h : SteadyRowRegs L g t)
    (heq : ∀ r ∈ packetFixedRegs, t'.regs r = t.regs r) : SteadyRowRegs L g t' :=
  ⟨(heq _ (by simp [packetFixedRegs])).trans h.1, (heq _ (by simp [packetFixedRegs])).trans h.2⟩

private theorem packetRegs_frame {p : Params} {L : Launch} {g w : Nat} {v : V}
    {per : Per} {half : Bool} {szLim : Nat} {t t' : TState}
    (h : PacketRegs p L g w v per half szLim t)
    (hfix : ∀ r ∈ packetFixedRegs, t'.regs r = t.regs r)
    (hsz : ∀ j : Fin 16, j.val < (if half then 16 else szLim) →
      t'.regs (cpAsyncSzAt (cpPc (if half then pk per half - 1 else pk per half) j)) =
      t.regs (cpAsyncSzAt (cpPc (if half then pk per half - 1 else pk per half) j))) :
    PacketRegs p L g w v per half szLim t' := by
  have hmem : ∀ r ∈ setupRegList, r ∈ packetFixedRegs := fun r hr => by
    simp [packetFixedRegs, hr]
  obtain ⟨hsu, hszr, hrest⟩ := h
  refine ⟨setupRegs_frame hsu (fun r hr => hfix r (hmem r hr)),
    szReady_frame hszr (fun j hj => hsz j hj), ?_⟩
  cases per <;> cases half
  · exact ⟨(hfix _ (by simp [packetFixedRegs])).trans hrest.1,
      (hfix _ (by simp [packetFixedRegs])).trans hrest.2⟩
  · exact ⟨(hfix _ (by simp [packetFixedRegs])).trans hrest.1,
      (hfix _ (by simp [packetFixedRegs])).trans hrest.2.1,
      (hfix _ (by simp [packetFixedRegs])).trans hrest.2.2⟩
  · exact ⟨warmRegs_frame hrest.1 hfix,
      (hfix _ (by simp [packetFixedRegs])).trans hrest.2.1,
      (hfix _ (by simp [packetFixedRegs])).trans hrest.2.2.1,
      (hfix _ (by simp [packetFixedRegs])).trans hrest.2.2.2.1,
      (hfix _ (by simp [packetFixedRegs])).trans hrest.2.2.2.2⟩
  · exact ⟨warmRegs_frame hrest.1 hfix,
      (hfix _ (by simp [packetFixedRegs])).trans hrest.2.1,
      (hfix _ (by simp [packetFixedRegs])).trans hrest.2.2.1,
      (hfix _ (by simp [packetFixedRegs])).trans hrest.2.2.2.1,
      (hfix _ (by simp [packetFixedRegs])).trans hrest.2.2.2.2.1,
      (hfix _ (by simp [packetFixedRegs])).trans hrest.2.2.2.2.2.1,
      (hfix _ (by simp [packetFixedRegs])).trans hrest.2.2.2.2.2.2⟩
  · exact ⟨steadyRegs_frame hrest.1 hfix,
      (hfix _ (by simp [packetFixedRegs])).trans hrest.2.1,
      (hfix _ (by simp [packetFixedRegs])).trans hrest.2.2.1,
      steadyRowRegs_frame hrest.2.2.2 hfix⟩
  · exact ⟨steadyRegs_frame hrest.1 hfix,
      (hfix _ (by simp [packetFixedRegs])).trans hrest.2.1,
      (hfix _ (by simp [packetFixedRegs])).trans hrest.2.2.1,
      (hfix _ (by simp [packetFixedRegs])).trans hrest.2.2.2.1,
      steadyRowRegs_frame hrest.2.2.2.2 hfix⟩

private theorem execPath_one_local {L : Launch} {g pc : Nat} {op : Op} {t t' : TState}
    (hpc : t.pc = pc) (hfl : t.fault = none) (hloc : op.isLocal = true)
    (hcore : Assumptions.coreOp op = true) (hlt : pc < 1907)
    (heval : execLocal L g t op = .ok t') :
    execPath Assumptions.all L g [(pc, ⟨none, op⟩)] t = some t' := by
  have hstep : execInstr Assumptions.all L g ⟨none, op⟩ t = some t' := by
    simp only [execInstr, hfl, hloc, ↓reduceIte, guardHolds, pure, Except.pure,
      execLocalA_loader (hpc ▸ hlt) hcore, heval]
  simp only [execPath, hpc, ↓reduceIte, hstep, Option.bind_some]

private theorem execPath_cons_local {L : Launch} {g pc : Nat} {op : Op} {rest : List (Nat × Instr)}
    {t t1 t2 : TState}
    (hpc : t.pc = pc) (hfl : t.fault = none) (hloc : op.isLocal = true)
    (hcore : Assumptions.coreOp op = true) (hlt : pc < 1907)
    (heval : execLocal L g t op = .ok t1)
    (hrest : execPath Assumptions.all L g rest t1 = some t2) :
    execPath Assumptions.all L g ((pc, ⟨none, op⟩) :: rest) t = some t2 := by
  have hstep : execInstr Assumptions.all L g ⟨none, op⟩ t = some t1 := by
    simp only [execInstr, hfl, hloc, ↓reduceIte, guardHolds, pure, Except.pure,
      execLocalA_loader (hpc ▸ hlt) hcore, heval]
  simp only [execPath, hpc, ↓reduceIte, hstep, Option.bind_some, hrest]

/-! ### 7.0 Strict step obligations (`SAt`, `PostS`)

`SAt C d` is `C.StepAt d` with the successor reached at a concrete state (`AtD ∧ inv`) rather than
at `C.Good`; it gives both the `.deferred` `StepAt` and the strict `StepFor`. `PostS` is
`Step.Post` with the same strengthening. -/

private structure SAt {L : Launch} {g : Nat} (C : SiteMachine .deferred kernel Assumptions.all L g)
    (d : C.D) : Prop where
  site : C.inv d → ∃ ins, kernel.code[C.pc d]? = some ins ∧ ins.op.isLocal = false ∧
    C.guardOk d ins.guard
  step : ∀ {t e u} ins, C.AtD d t → C.inv d → kernel.code[C.pc d]? = some ins →
    Fires (C.pc d) (eventTmpl Assumptions.all L g t ins.op) e (some u) →
    (C.next d e = some none ∨
      ∃ d' t', C.next d e = some (some d') ∧
        Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' ∧ C.AtD d' t' ∧ C.inv d') ∨
    (C.next d e = none ∧ UbEnd kernel Assumptions.all L g u)

private theorem SAt.stepAt {L : Launch} {g : Nat}
    {C : SiteMachine .deferred kernel Assumptions.all L g} {d : C.D} (h : SAt C d) :
    C.StepAt d where
  site := h.site
  step := fun ins ha hi hc hf => by
    rcases h.step ins ha hi hc hf with (hn | ⟨d', t', hn, hl, ha', hi'⟩) | hd
    · exact .inl (.inl hn)
    · exact .inl (.inr ⟨d', t', hn, hl, .inl ⟨ha', hi'⟩⟩)
    · exact .inr hd

private theorem SAt.stepFor {L : Launch} {g : Nat}
    {C : SiteMachine .deferred kernel Assumptions.all L g} {d : C.D} (h : SAt C d) (e : Event) :
    C.StepFor d e :=
  fun ins ha hi hc hf => h.step ins ha hi hc hf

section PostS
variable {L : Launch} {g : Nat} {C : SiteMachine .deferred kernel Assumptions.all L g}
  {d d' : C.D} {e : Event} {u : TState} {ins : Instr} {path : List (Nat × Instr)}

private def PostS (C : SiteMachine .deferred kernel Assumptions.all L g) (d : C.D) (e : Event)
    (u : TState) : Prop :=
  C.next d e = some none ∨
  (∃ d' path t', C.next d e = some (some d') ∧ checkCodeTable kernel path ∧
    execPath Assumptions.all L g path u = some t' ∧ C.AtD d' t' ∧ C.inv d') ∨
  (C.next d e = none ∧ UbEnd kernel Assumptions.all L g u)

private theorem PostS.stop (h : C.next d e = some none) : PostS C d e u := .inl h

private theorem PostS.lands (hn : C.next d e = some (some d')) (ht : checkCodeTable kernel path)
    (hl : Step.Lands C path d' u) : PostS C d e u := by
  obtain ⟨t', hx, ha, hi⟩ := hl
  exact .inr (.inl ⟨d', path, t', hn, ht, hx, ha, hi⟩)

private theorem PostS.here (hn : C.next d e = some (some d')) (ha : C.AtD d' u) (hi : C.inv d') :
    PostS C d e u :=
  .lands (path := []) hn checkCodeTable_nil ⟨u, rfl, ha, hi⟩

private theorem PostS.dead (hn : C.next d e = none) (hd : UbEnd kernel Assumptions.all L g u) :
    PostS C d e u :=
  .inr (.inr ⟨hn, hd⟩)

private theorem PostS.fault {f : Fault} (hn : C.next d e = none) (hf : u.fault = some f) :
    PostS C d e u :=
  .dead hn ⟨u, f, .refl, Step.out_fault hf⟩

private theorem sAt_of_post (hcode : kernel.code[C.pc d]? = some ins)
    (hloc : ins.op.isLocal = false) (hguard : C.guardOk d ins.guard)
    (hpost : ∀ {t e u}, C.AtD d t → C.inv d →
      Fires (C.pc d) (eventTmpl Assumptions.all L g t ins.op) e (some u) → PostS C d e u) :
    SAt C d where
  site := fun _ => ⟨ins, hcode, hloc, hguard⟩
  step := by
    intro t e u ins' ha hi hc hf
    obtain rfl : ins' = ins := Option.some.inj (hc.symm.trans hcode)
    rcases hpost ha hi hf with hn | ⟨d', path, t', hn, ht, hx, ha', hi'⟩ | hd
    · exact .inl (.inl hn)
    · exact .inl (.inr ⟨d', t', hn, run_rtg (runPath_generic ht hx), ha', hi'⟩)
    · exact .inr hd

end PostS

/-! ### 7.1 Zero-instruction & uniform packet sites (`commit`, `xl`, `lw`, `cp`, `xh`) -/

private theorem commit_next_pc_chk : (List.finRange 6).all (fun k =>
    commitPc k.val + 1 == arrivePc k.val) = true := by decide +kernel

private theorem stepAt_commit {p : Params} {L : Launch} {g w : Nat}
    {per : Per} {half : Bool} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.commit per half, v, k⟩ := by
  have hok := List.all_eq_true.mp commit_chk (pkFin per half) (List.mem_finRange _)
  have hpc1 := List.all_eq_true.mp commit_next_pc_chk (pkFin per half) (List.mem_finRange _)
  simp only [beq_iff_eq] at hpc1
  split at hok
  · rename_i hcm
    have hck : kernel.code[(Site.commit per half).pc]? = some ⟨none, .cpAsyncCommit⟩ :=
      s01_code hcm
    refine sAt_of_post (hcode := hck) rfl rfl fun {t e u} hat hinv hf => ?_
    have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
    simp only [eventTmpl, cpAsyncTmpl, Fires] at hf
    obtain ⟨he, hu⟩ := hf
    obtain rfl := Option.some.inj hu
    refine PostS.here (d' := D.mk' (.arrive per half) v) ?_ ?_ (.inl rfl)
    · simp [code, succ]
    · exact ⟨by simpa [PTX.next, hat.1, Site.pc, pkFin] using hpc1, hat.2.1,
        by rw [PTX.next]; simp [hat.2.2.1, hk0], by rw [PTX.next]; simpa [hk0] using hat.2.2.2.1,
        hat.2.2.2.2.1, hat.2.2.2.2.2⟩
  · contradiction

private theorem xl_fresh_chk : (List.finRange 6).all (fun pkf => (List.finRange 16).all (fun i =>
    let k := pkf.val
    let h : Fin 2 := ⟨i.val / 8, by omega⟩
    let d := dstRegAt (xlPc k i)
    let szK := if k % 2 = 1 then k - 1 else k
    (!packetFixedRegs.contains d) &&
    (d != dstRegAt (lwPc k h)) && (d != dst1RegAt (lwPc k h)) &&
    (d != srcRegAt (xlPc k 1 + 3) 1) &&
    (d != cpAsyncDstAt (cpPc k 0)) && (d != cpAsyncDstAt (cpPc k 1)) &&
    (if k ≥ 2 ∧ i.val = 1 then d != srcRegAt (xlPc k 1 + 4) 1 else true) &&
    (if k % 2 = 0 then d != srcRegAt (cpPc k i - 1) 2 else true) &&
    ((List.finRange 16).all (fun j => d != cpAsyncSzAt (cpPc szK j))))) = true := by decide +kernel

private theorem not_mem_of_contains_false {l : List Nat} {x : Nat} (h : l.contains x = false) :
    x ∉ l := by
  intro hm
  have : l.contains x = true := List.contains_iff_mem.mpr hm
  rw [this] at h
  cases h

private theorem stepAt_xl {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {per : Per} {half : Bool} {i : Fin 16} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.xl per half i, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hok := fin2_all xl_xh_chk (pkFin per half) i
  have hfr := fin2_all xl_fresh_chk (pkFin per half) i
  dsimp only at hok
  split at hok
  · rename_i _ _ _ _ d0 s0 lane0 _ _ _ hl hx0 _
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨hm, hl0⟩, -⟩ := hok
    have hck : kernel.code[(Site.xl per half i).pc]? = some ⟨none, .warp ⟨.shfl .idx,
        some (.int .b 32), [some d0], [.reg s0, .imm lane0, .imm 6175], some (.imm (-1))⟩⟩ :=
      s01_code hx0
    have hd0 : dstRegAt (xlPc (pk per half) i) = d0 := by
      unfold dstRegAt; rw [show kernel.code[xlPc (pk per half) i]? = _ from hck]
    have hs0 : dstRegAt (lwPc (pk per half) ⟨i.val / 8, by omega⟩) = s0 := by
      unfold dstRegAt
      rw [show kernel.code[lwPc (pk per half) ⟨i.val / 8, by omega⟩]? = _ from s01_code hl]
      simp [hm]
    refine sAt_of_post (hcode := hck) rfl rfl fun {t e u} hat hinv hf => ?_
    have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
    have hr0 : t.regs s0 = some (w32 v.l0) := by
      rw [← hs0]; exact hat.2.2.2.2.2.2.1
    have hlane : readBits L g t 32 (.imm lane0) = .ok (BitVec.ofNat 64 (i.val % 8)) := by
      have hl0' : lane0 = ((i.val % 8 : Nat) : Int) := by omega
      rw [hl0']
      have h8 : i.val % 8 = 0 ∨ i.val % 8 = 1 ∨ i.val % 8 = 2 ∨ i.val % 8 = 3 ∨
          i.val % 8 = 4 ∨ i.val % 8 = 5 ∨ i.val % 8 = 6 ∨ i.val % 8 = 7 := by omega
      rcases h8 with h | h | h | h | h | h | h | h <;> rw [h] <;>
        pcc_close [readBits, truncBits, pure, Except.pure]
    have ha : readValue L g t 32 (.reg s0) = .ok (w32 v.l0) := by
      simp [readValue, readReg, hr0, pure, Except.pure]
    have hmask : readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := by
      pcc_close [readBits, truncBits, pure, Except.pure]
    obtain ⟨recv, ok, he, hu⟩ :=
      site_shfl_idx (p := none) hck hck hmask (by decide) hb32 ha rfl hlane
        (readBits_imm (n := 6175) (by decide)) hf
    obtain rfl := Option.some.inj hu
    cases recv with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, pkFin, hd0] at hfr
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨hfix, hlw0⟩, hlw1⟩, hoff⟩, hdst0⟩, hdst1⟩, hroff⟩, hpr⟩, hszf⟩ := hfr
        have hfix' : d0 ∉ packetFixedRegs := not_mem_of_contains_false hfix
        have hne_fix : ∀ r ∈ packetFixedRegs, (PTX.next (setReg t d0 (.bits 32 x))).regs r =
            t.regs r := fun r hr => setReg_regs_ne (fun heq => hfix' (heq ▸ hr))
        have hne_sz : ∀ j : Fin 16, j.val < (if half then 16 else i.val) →
            (PTX.next (setReg t d0 (.bits 32 x))).regs
              (cpAsyncSzAt (cpPc (if half then pk per half - 1 else pk per half) j)) =
            t.regs (cpAsyncSzAt (cpPc (if half then pk per half - 1 else pk per half) j)) := by
          intro j _
          have h := List.all_eq_true.mp hszf j (List.mem_finRange _)
          simp only [bne_iff_ne] at h
          cases per <;> cases half <;> exact setReg_regs_ne h.symm
        refine PostS.here (d' := D.mk' (.xh per half i) { v with x0 := x })
          (by simp [code, succ, he, word32]) ?_ (.inl rfl)
        refine ⟨by simp [PTX.next, setReg, hat.1, Site.pc], hat.2.1,
          by simp [PTX.next, setReg, hat.2.2.1, hk0],
          by simp [PTX.next, setReg]; simpa [hk0] using hat.2.2.2.1,
          startRegs_frame hat.2.2.2.2.1 (fun r hr => hne_fix r (by simp [packetFixedRegs, hr])),
          packetRegs_frame hat.2.2.2.2.2.1 hne_fix hne_sz, ?_⟩
        obtain ⟨r1, r2, r3, r4, r5, r5', r6, -, -⟩ := hat.2.2.2.2.2.2
        refine ⟨by rw [next_regs, setReg_regs_ne hlw0.symm]; exact r1,
          by rw [next_regs, setReg_regs_ne hlw1.symm]; exact r2,
          fun hi => by
            rcases hi with hge | h2
            · rw [next_regs, setReg_regs_ne hoff.symm]; exact r3 (.inl hge)
            · omega,
          fun hi => by
            rcases hi with hge | h2
            · rw [next_regs, setReg_regs_ne hdst0.symm]; exact r4 (.inl hge)
            · omega,
          fun hi => by
            rcases hi with hge | ⟨-, h2⟩
            · rw [next_regs, setReg_regs_ne hdst1.symm]; exact r5 (.inl hge)
            · omega,
          fun hnp hi => by
            rcases hi with ⟨-, h2⟩ | ⟨hi1, -⟩
            · omega
            · have hk2 : pk per half ≥ 2 := by cases per <;> cases half <;> simp_all [pk]
              simp only [hk2, hi1, and_self, ↓reduceIte, bne_iff_ne] at hroff
              rw [next_regs, setReg_regs_ne hroff.symm]; exact r5' hnp (.inr ⟨hi1, by decide⟩),
          fun hnh _ => by
            have hk0' : pk per half % 2 = 0 := by cases per <;> cases half <;> simp_all [pk]
            simp only [hk0', ↓reduceIte, bne_iff_ne] at hpr
            rw [next_regs, setReg_regs_ne hpr.symm]; exact r6 hnh (by decide),
          fun _ => by rw [next_regs, hd0, setReg_regs_eq],
          fun h2 => by omega⟩
      · exact PostS.stop (by simp [code, succ, he, word32, hbw])
    | _ => exact PostS.stop (by simp [code, succ, he, word32])
  · contradiction

private theorem lw_fresh_chk : (List.finRange 6).all (fun pkf => (List.finRange 2).all (fun h =>
    let k := pkf.val
    let i0 : Fin 16 := ⟨8 * h.val, by omega⟩
    let d0 := dstRegAt (lwPc k h)
    let d1 := dst1RegAt (lwPc k h)
    let szK := if k % 2 = 1 then k - 1 else k
    (lwPc k h + 1 == xlPc k i0) && (d0 != d1) &&
    ([d0, d1].all (fun d =>
      (!packetFixedRegs.contains d) &&
      (d != srcRegAt (xlPc k 1 + 3) 1) &&
      (d != cpAsyncDstAt (cpPc k 0)) && (d != cpAsyncDstAt (cpPc k 1)) &&
      (if k % 2 = 0 then d != srcRegAt (cpPc k i0 - 1) 2 else true) &&
      ((List.finRange 16).all (fun j => d != cpAsyncSzAt (cpPc szK j))))))) = true := by
  decide +kernel

private theorem lw_regs_chk : (List.finRange 6).all (fun pkf => (List.finRange 2).all (fun h =>
    match s01Instr (lwPc pkf.val h) with
    | some ⟨none, .mem a⟩ =>
      (a.regs == [dstRegAt (lwPc pkf.val h), dst1RegAt (lwPc pkf.val h)]) && (a.ext == .same)
    | _ => false)) = true := by decide +kernel

private theorem stepAt_lw {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {per : Per} {half : Bool} {h : Fin 2} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.lw per half h, v, k⟩ := by
  have hok := fin2_all lw_chk (pkFin per half) h
  have hfr := fin2_all lw_fresh_chk (pkFin per half) h
  have hrg := fin2_all lw_regs_chk (pkFin per half) h
  dsimp only at hok
  split at hok
  · rename_i a hcode
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    have hck : kernel.code[(Site.lw per half h).pc]? = some ⟨none, .mem a⟩ := s01_code hcode
    rw [hcode] at hrg
    simp only [Bool.and_eq_true, beq_iff_eq] at hrg
    obtain ⟨haregs, haext⟩ := hrg
    refine sAt_of_post (hcode := hck)
      (by simp [Op.isLocal, hok.1.1.1.1.1.1.1.2]) rfl fun {t e u} hat _ hf => ?_
    have hlb : t.regs (if pk per half = 2 ∨ pk per half = 4 then 7293 else 7292) =
        some (b64 (L.localBase + if pk per half = 2 ∨ pk per half = 4 then 32 else 0)) := by
      by_cases h24 : pk per half = 2 ∨ pk per half = 4
      · simp only [h24, ↓reduceIte]
        have hr := hat.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1
        simp only [rStart_eq] at hr; exact hr
      · simp only [h24, ↓reduceIte]
        have hr := hat.2.2.2.2.1.2.2.2.2.2.2.2.2.1
        simp only [rStart_eq] at hr; exact hr
    have hloc : accessLoc L g t a = .ok ⟨.local, g, wrapAddr 64
        (if pk per half = 2 ∨ pk per half = 4 then lb L 32 else lb L 0)
        (if h.val = 0 then 0 else 8)⟩ := by
      have htr : wrapAddr 64 (truncBits 64
          (if pk per half = 2 ∨ pk per half = 4 then lb L 32 else lb L 0))
          (if h.val = 0 then 0 else 8) =
          wrapAddr 64 (if pk per half = 2 ∨ pk per half = 4 then lb L 32 else lb L 0)
          (if h.val = 0 then 0 else 8) := by simp [wrapAddr, truncBits]
      simp only [accessLoc, hok.1.1.1.1.1.1.1.2, hok.1.2, hok.2, pkFin, Bool.or_eq_true,
        beq_iff_eq, bind, Except.bind, pure, Except.pure]
      have hrb : readBits L g t 64 (.reg
          (if pk per half = 2 ∨ pk per half = 4 then 7293 else 7292)) =
          .ok (truncBits 64 (if pk per half = 2 ∨ pk per half = 4 then lb L 32 else lb L 0)) := by
        split_ifs at hlb ⊢ <;> simpa [lb, b64] using readBits_of_reg hlb
      rw [hrb]; simp [wrapAddr, truncBits]
    have hal : wrapAddr 64 (if pk per half = 2 ∨ pk per half = 4 then lb L 32 else lb L 0)
        (if h.val = 0 then 0 else 8) % (a.elem.width / 8 * 2) = 0 := by
      rw [hok.1.1.2]
      have h32 := hp.localMemory.1
      split_ifs with h24 hh0
      · rw [lb, wrap64_zero_ofNat]; exact localBase_mod8 h32 32
      · rw [lb, wrap64_eight_ofNat]; exact localBase_mod8 h32 40
      · rw [lb, wrap64_zero_ofNat]; exact localBase_mod8 h32 0
      · rw [lb, wrap64_eight_ofNat]; exact localBase_mod8 h32 8
    have hgo : a.hints.globalOnly = false := by rw [hok.1.1.1.1.2]; rfl
    have hnc : a.nc = false := by simpa using hok.1.1.1.1.1.2
    have htmpl := tmpl_load_local_v2 (A := Assumptions.all) hck hck
      hok.1.1.1.1.1.1.1.2 hok.1.1.1.1.1.1.1.1.1 hok.1.1.1.1.1.1.1.1.2
      hok.1.1.1.1.1.1.2 hnc hgo hok.1.1.1.2 haregs hloc hat.2.2.1
      (by simp [hok.1.1.2]) hal
    rw [htmpl] at hf
    obtain ⟨bs, -, he, hu⟩ := hf
    simp only [afterAccessLoad, haext, hok.1.1.2] at hu
    cases hrb : rebuild 3 bs with
    | error _ =>
      simp only [hrb, bind, Except.bind, Option.some.injEq] at hu
      subst hu
      have hnext : (code p L g w).next ⟨.lw per half h, v, k⟩ e = none := by
        fin_cases k <;> simp [code, succ, he, hrb]
      exact PostS.fault hnext rfl
    | ok val =>
      simp only [hrb, Option.some.injEq] at hu
      cases val with
      | bits bw x =>
        by_cases hbw : bw = 32
        · subst hbw
          have hacc0 := hat.2.2.2.1
          fin_cases k
          · -- k = 0 -> k = 1
            have hnext : (code p L g w).next ⟨.lw per half h, v, 0⟩ e =
                some (some ⟨.lw per half h, { v with l0 := x }, 1⟩) := by
              simp [code, succ, he, hrb, word32]
            have hsub0 : t.sub = 0 := hat.2.2.1
            have hacc_nil : t.acc = [] := hacc0
            simp only [hsub0, hacc_nil, bind, Except.bind, extendLoaded,
              pure, Except.pure, List.length_cons, List.length_nil,
              show (0 + 1 < 2) = true by decide, ↓reduceIte, List.nil_append] at hu
            subst hu
            refine PostS.here hnext ?_ (.inr trivial)
            exact ⟨hat.1, hat.2.1, rfl, rfl, hat.2.2.2.2.1, hat.2.2.2.2.2⟩
          · -- k = 1 -> xl (8*h)
            have hnext : (code p L g w).next ⟨.lw per half h, v, 1⟩ e =
                some (some (D.mk' (.xl per half ⟨8 * h.val, by omega⟩) { v with l1 := x })) := by
              simp [code, succ, he, hrb, word32]
            have hsub1 : t.sub = 1 := hat.2.2.1
            have hacc_one : t.acc = [.bits 32 v.l0] := hacc0
            simp only [hsub1, hacc_one, bind, Except.bind, extendLoaded,
              pure, Except.pure, List.length_cons, List.length_nil,
              show ¬ (1 + 1 < 2) by decide, ↓reduceIte, List.cons_append, List.nil_append,
              setRegs, pkFin] at hu
            subst hu
            simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, List.all_cons, List.all_nil,
              Bool.and_true, Bool.not_eq_true', pkFin] at hfr
            obtain ⟨⟨hpc1, hd01⟩, ⟨hfr0, hfr1⟩⟩ := hfr
            obtain ⟨⟨⟨⟨⟨hfix0, hoff0⟩, hdst00⟩, hdst10⟩, hpr0⟩, hsz0⟩ := hfr0
            obtain ⟨⟨⟨⟨⟨hfix1, hoff1⟩, hdst01⟩, hdst11⟩, hpr1⟩, hsz1⟩ := hfr1
            have hfix0' := not_mem_of_contains_false hfix0
            have hfix1' := not_mem_of_contains_false hfix1
            let d0 := dstRegAt (lwPc (pk per half) h)
            let d1 := dst1RegAt (lwPc (pk per half) h)
            have hwr : ∀ r, r ≠ d0 → r ≠ d1 →
                (setReg (setReg t d0 (Value.bits 32 v.l0)) d1 (Value.bits 32 x)).regs r =
                t.regs r := by
              intro r hr0 hr1
              rw [setReg_regs_ne hr1, setReg_regs_ne hr0]
            have hne_fix : ∀ r ∈ packetFixedRegs,
                (setReg (setReg t d0 (Value.bits 32 v.l0)) d1 (Value.bits 32 x)).regs r =
                t.regs r :=
              fun r hr => hwr r (fun heq => hfix0' (by
                dsimp only [d0] at heq; rw [← heq]; exact hr))
                (fun heq => hfix1' (by dsimp only [d1] at heq; rw [← heq]; exact hr))
            have hne_sz : ∀ j : Fin 16, j.val < (if half then 16 else 8 * h.val) →
                (setReg (setReg t d0 (Value.bits 32 v.l0)) d1 (Value.bits 32 x)).regs
                  (cpAsyncSzAt (cpPc (if half then pk per half - 1 else pk per half) j)) =
                t.regs (cpAsyncSzAt (cpPc (if half then pk per half - 1 else pk per half) j)) := by
              intro j _
              have h0 := List.all_eq_true.mp hsz0 j (List.mem_finRange _)
              have h1 := List.all_eq_true.mp hsz1 j (List.mem_finRange _)
              simp only [bne_iff_ne] at h0 h1
              cases per <;> cases half <;> exact hwr _ h0.symm h1.symm
            refine PostS.here hnext ?_ (.inl rfl)
            refine ⟨by simpa [hat.1, Site.pc] using hpc1, hat.2.1, rfl, rfl,
              startRegs_frame hat.2.2.2.2.1 (fun r hr => hne_fix r (by simp [packetFixedRegs, hr])),
              packetRegs_frame hat.2.2.2.2.2.1 hne_fix hne_sz, ?_⟩
            have hdiv : (⟨8 * h.val, by omega⟩ : Fin 16).val / 8 = h.val := by simp
            have hfin : (⟨(⟨8 * h.val, by omega⟩ : Fin 16).val / 8, by omega⟩ : Fin 2) = h :=
              Fin.ext hdiv
            refine ⟨?_, ?_, ?_, ?_, ?_, fun _ h01 => by rcases h01 with ⟨-, h2⟩ | ⟨h1, -⟩ <;>
              (simp at *), ?_, fun h1 => by omega, fun h2 => by omega⟩
            · rw [hfin]; change (setReg (setReg t d0 _) d1 _).regs d0 = _
              rw [setReg_regs_ne hd01, setReg_regs_eq]
            · rw [hfin]; change (setReg (setReg t d0 _) d1 _).regs d1 = _
              rw [setReg_regs_eq]
            · intro hge
              rcases hge with hge | h2
              · have hh1 : h.val = 1 := by simp at hge; omega
                exact (hwr _ hoff0.symm hoff1.symm).trans (hat.2.2.2.2.2.2.2 hh1).1
              · omega
            · intro hge
              rcases hge with hge | h2
              · have hh1 : h.val = 1 := by simp at hge; omega
                exact (hwr _ hdst00.symm hdst01.symm).trans (hat.2.2.2.2.2.2.2 hh1).2.1
              · omega
            · intro hge
              rcases hge with hge | ⟨-, h2⟩
              · have hh1 : h.val = 1 := by simp at hge; omega
                exact (hwr _ hdst10.symm hdst11.symm).trans (hat.2.2.2.2.2.2.2 hh1).2.2
              · omega
            · intro hnh _
              have hk0' : pk per half % 2 = 0 := by cases per <;> cases half <;> simp_all [pk]
              simp only [hk0', ↓reduceIte, bne_iff_ne] at hpr0 hpr1
              exact (hwr _ hpr0.symm hpr1.symm).trans (hat.2.2.2.2.2.2.1 hnh)
        · exact PostS.stop (by fin_cases k <;> simp [code, succ, he, hrb, word32, hbw])
      | _ =>
        exact PostS.stop (by fin_cases k <;> simp [code, succ, he, hrb, word32])
  · contradiction

private theorem cp_step_chk : (List.finRange 6).all (fun pkf => (List.finRange 16).all (fun i =>
    (List.finRange 2).all (fun c =>
    match s01Instr (cpPc pkf.val i + c.val) with
    | some ⟨none, .cpAsync db _ sb _ 16 (.size (.reg _)) none⟩ =>
      (db == cpAsyncDstAt (cpPc pkf.val (if i.val % 2 = 0 then 0 else 1))) &&
      (sb == cpAsyncSrcAt (cpPc pkf.val i))
    | _ => false))) = true := by decide +kernel

private theorem cp_next_chk : (List.finRange 6).all (fun pkf => (List.finRange 16).all (fun i =>
    let k := pkf.val
    if h15 : i.val = 15 then cpPc k i + 2 == commitPc k
    else
      let i1 : Fin 16 := ⟨i.val + 1, by omega⟩
      let nextPc := if i.val = 7 then lwPc k 1 else xlPc k i1
      if k % 2 = 1 then cpPc k i + 2 == nextPc
      else
        let setpPc := cpPc k i + 2
        let lenReg := if k = 0 then dstRegAt 541 else if k = 2 then dstRegAt 1001 else dstRegAt 1467
        let h1 : Fin 2 := ⟨i1.val / 8, by omega⟩
        match s01Instr setpPc with
        | some ⟨none, .int ⟨.setp .gt none, .int .s 32, false, [some p],
            [.reg lr, .imm imm]⟩⟩ =>
          (setpPc + 1 == nextPc) && (setpPc < 1907) &&
          (lr == lenReg) && (imm == (8 * i1.val : Int)) &&
          (p == srcRegAt (cpPc k i1 - 1) 2) &&
          (!packetFixedRegs.contains p) &&
          (p != dstRegAt (lwPc k h1)) && (p != dst1RegAt (lwPc k h1)) &&
          (p != srcRegAt (xlPc k 1 + 3) 1) &&
          (p != cpAsyncDstAt (cpPc k 0)) && (p != cpAsyncDstAt (cpPc k 1)) &&
          (if k ≥ 2 ∧ i.val = 0 then p != srcRegAt (xlPc k 1 + 4) 1 else true) &&
          ((List.finRange 16).all (fun j => p != cpAsyncSzAt (cpPc k j)))
        | _ => false)) = true := by decide +kernel

private theorem execLocal_setp_gt_s32 {L : Launch} {g pr lr : Nat} {imm : Int} {t : TState}
    {x : BitVec 64} (h : t.regs lr = some (w32 x)) :
    execLocal L g t (.int ⟨.setp .gt none, .int .s 32, false, [some pr], [.reg lr, .imm imm]⟩) =
      .ok (PTX.next (setReg t pr (.pred (scmpi .gt .s x imm)))) := by
  have hrb : readBits L g t 32 (.reg lr) = .ok (truncBits 32 x) := readBits_of_reg h
  have him : readBits L g t 32 (.imm imm) = .ok (truncBits 32 (BitVec.ofInt 64 imm)) := by
    simp [readBits, pure, Except.pure]
  have hrule : (Op.int ⟨.setp .gt none, .int .s 32, false, [some pr],
      [.reg lr, .imm imm]⟩).rule = some .threadInt := rfl
  simp only [execLocal, hrule, execInt, hrb, him, DType.width, DType.kind?,
    Option.getD, bind, Except.bind, pure, Except.pure, scmpi, i32, r32, setReg, PTX.next]

private theorem stepAt_cp {p : Params} {L : Launch} {g w : Nat}
    {per : Per} {half : Bool} {i : Fin 16} {c : Fin 2} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.cp per half i c, v, k⟩ := by
  have hok := fin3_all cp_step_chk (pkFin per half) i c
  split at hok
  · rename_i db doff sb soff srcSz hcode
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    have hck : kernel.code[(Site.cp per half i c).pc]? =
        some ⟨none, .cpAsync db doff sb soff 16 (.size (.reg srcSz)) none⟩ := s01_code hcode
    refine sAt_of_post (hcode := hck) rfl rfl fun {t e u} hat hinv hf => ?_
    have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
    have hdb : t.regs db = some (w32 (if i.val % 2 = 0 then cpDstWord L g v per half
        else cpDstWordOdd L g v per half)) := by
      rw [hok.1]
      by_cases hev : i.val % 2 = 0
      · simp only [hev, ↓reduceIte]; exact hat.2.2.2.2.2.2.2.2.2.1 (.inr rfl)
      · simp only [hev, ↓reduceIte]
        by_cases hi1 : i.val = 1
        · exact hat.2.2.2.2.2.2.2.2.2.2.1 (.inr ⟨hi1, rfl⟩)
        · exact hat.2.2.2.2.2.2.2.2.2.2.1 (.inl (by omega))
    have hsb : t.regs sb = some (w64 (add64 (v.x0 ||| v.x1 <<< 32)
        (if per = .warm ∧ half then and64 (zext (shl (tidW L g) 4)) 112
         else wideU2 (andi (shl (tidW L g) 3) 56)))) := by
      rw [hok.2]; exact hat.2.2.2.2.2.2.2.2.2.2.2.2.2.2 rfl
    rcases fires_cpAsync_or_ub hdb hsb hf with ⟨n, he, hu⟩ | ⟨f, -, hu⟩
    · obtain rfl := Option.some.inj hu
      fin_cases c
      · -- c = 0 -> c = 1 (Post.here)
        refine PostS.here (d' := D.mk' (.cp per half i 1) v)
          (by simp [code, succ]) ?_ (.inl rfl)
        exact ⟨by simp [PTX.next, hat.1, Site.pc], hat.2.1,
          by simp [PTX.next, hat.2.2.1, hk0], by simpa [PTX.next, hk0] using hat.2.2.2.1,
          hat.2.2.2.2.1, hat.2.2.2.2.2⟩
      · -- c = 1 -> next (xl (i+1), lw 1, or commit)
        have hnx := fin2_all cp_next_chk (pkFin per half) i
        by_cases h15 : i.val = 15
        · -- i = 15 -> commit (Post.here)
          simp only [pkFin, h15, ↓reduceDIte, beq_iff_eq] at hnx
          refine PostS.here (d' := D.mk' (.commit per half) v)
            (by simp [code, succ, h15]) ?_ (.inl rfl)
          have hpk16 : PacketRegs p L g w v per half 16 t := by
            simpa [h15] using hat.2.2.2.2.2.1
          exact ⟨by simpa [PTX.next, hat.1, Site.pc, Nat.add_assoc] using hnx, hat.2.1,
            by simp [PTX.next, hat.2.2.1, hk0], by simpa [PTX.next, hk0] using hat.2.2.2.1,
            hat.2.2.2.2.1, hpk16⟩
        · simp only [pkFin, h15, ↓reduceDIte] at hnx
          by_cases hhalf : half = true
          · -- V packet, i < 15 -> lw 1 (if i = 7) or xl (i+1) (Post.here)
            subst hhalf
            have hcond : pk per true % 2 = 1 := by cases per <;> rfl
            simp only [hcond, ↓reduceIte, beq_iff_eq] at hnx
            by_cases h7 : i.val = 7
            · simp only [h7, ↓reduceIte] at hnx
              refine PostS.here (d' := D.mk' (.lw per true 1) v)
                (by simp [code, succ, h7]) ?_ (.inl rfl)
              refine ⟨by simpa [PTX.next, hat.1, Site.pc, Nat.add_assoc] using hnx, hat.2.1,
                by simp [PTX.next, hat.2.2.1, hk0], by simpa [PTX.next, hk0] using hat.2.2.2.1,
                hat.2.2.2.2.1, ?_⟩
              have hpk8 : PacketRegs p L g w v per true 8 (PTX.next t) := by
                simpa [h7] using packetRegs_frame (t' := PTX.next t) hat.2.2.2.2.2.1
                  (fun _ _ => rfl) (fun _ _ => rfl)
              refine ⟨hpk8, fun hnh => (hnh rfl).elim,
                fun _ => ⟨hat.2.2.2.2.2.2.2.2.1 (.inr rfl),
                  hat.2.2.2.2.2.2.2.2.2.1 (.inr rfl),
                  hat.2.2.2.2.2.2.2.2.2.2.1 (.inl (by omega))⟩⟩
            · simp only [h7, ↓reduceIte] at hnx
              let i1 : Fin 16 := ⟨i.val + 1, by omega⟩
              have hi_add : i + 1 = i1 := Fin.ext (by simp [i1, Fin.val_add]; omega)
              refine PostS.here (d' := D.mk' (.xl per true i1) v)
                (by simp [code, succ, h15, h7, hi_add]) ?_ (.inl rfl)
              have hdiv : i1.val / 8 = i.val / 8 := by dsimp only [i1]; omega
              have hfin : (⟨i1.val / 8, by omega⟩ : Fin 2) = ⟨i.val / 8, by omega⟩ := Fin.ext hdiv
              refine ⟨by simpa [PTX.next, hat.1, Site.pc, Nat.add_assoc, i1] using hnx, hat.2.1,
                by simp [PTX.next, hat.2.2.1, hk0], by simpa [PTX.next, hk0] using hat.2.2.2.1,
                hat.2.2.2.2.1, hat.2.2.2.2.2.1, ?_⟩
              obtain ⟨r1, r2, r3, r4, r5, r5', -, -, -⟩ := hat.2.2.2.2.2.2
              refine ⟨by rwa [hfin], by rwa [hfin], fun _ => r3 (.inr rfl),
                fun _ => r4 (.inr rfl),
                fun hge => r5 (by
                  rcases hge with hge | ⟨-, h0⟩
                  · by_cases hi1 : i.val = 1
                    · exact .inr ⟨hi1, rfl⟩
                    · exact .inl (by dsimp only [i1] at hge; omega)
                  · omega),
                fun hnp h01 => by
                  rcases h01 with ⟨-, h2⟩ | ⟨hi1, -⟩
                  · omega
                  · exact r5' hnp (.inl ⟨by dsimp only [i1] at hi1; omega, rfl⟩),
                fun hnh _ => (hnh rfl).elim, fun h1 => by omega, fun h2 => by omega⟩
          · -- K packet (half = false), i < 15 -> 1 setp.gt.s32 instr to lw 1 or xl (i+1)
            have hhf : half = false := Bool.eq_false_iff.mpr hhalf
            subst hhf
            have hcond : ¬ (pk per false % 2 = 1) := by cases per <;> simp [pk]
            simp only [hcond, ↓reduceIte] at hnx
            split at hnx
            · rename_i pr lr imm hsp
              simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at hnx
              obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnpc, hlt1907⟩, hlr⟩, himm⟩, hpr⟩, hfix⟩, hlw0⟩, hlw1⟩, hoff⟩,
                hdst0⟩, hdst1⟩, hroff⟩, hszf⟩ := hnx
              let i1 : Fin 16 := ⟨i.val + 1, by omega⟩
              let insS : Instr := ⟨none, .int ⟨.setp .gt none, .int .s 32, false, [some pr],
                [.reg lr, .imm imm]⟩⟩
              have htbl : checkCodeTable kernel [(cpPc (pk per false) i + 2, insS)] :=
                checkCodeTable_cons (s01_code hsp) checkCodeTable_nil
              have hlen :
                  t.regs lr = some (w32 (if per = .prime then lenPrime L g v else v.len)) := by
                rw [hlr]; cases per
                · exact hat.2.2.2.2.2.1.2.2.1
                · exact hat.2.2.2.2.2.1.2.2.2.2.2.2
                · exact hat.2.2.2.2.2.1.2.2.2.2.1
              have heval : execLocal L g (PTX.next t) insS.op =
                  .ok (PTX.next (setReg (PTX.next t) pr
                    (.pred (scmpi .gt .s (if per = .prime then lenPrime L g v else v.len)
                      (8 * i1.val))))) := by
                have himm' : imm = (8 * i1.val : Int) := himm
                simpa only [insS, himm'] using execLocal_setp_gt_s32 (L := L) (g := g)
                  (pr := pr) (t := PTX.next t) (imm := (8 * i1.val : Int)) hlen
              have hpc_next : (PTX.next t).pc = cpPc (pk per false) i + 2 := by
                simp only [PTX.next, hat.1, Site.pc]
              have hlt' : cpPc (pk per false) i + 2 < 1907 := of_decide_eq_true hlt1907
              have hexec := execPath_one_local hpc_next hat.2.1 rfl rfl hlt' heval
              let t' := PTX.next (setReg (PTX.next t) pr
                (.pred (scmpi .gt .s (if per = .prime then lenPrime L g v else v.len)
                  (8 * i1.val))))
              have hfix' : pr ∉ packetFixedRegs := not_mem_of_contains_false hfix
              have hne_fix : ∀ r ∈ packetFixedRegs, t'.regs r = t.regs r :=
                fun r hr => setReg_regs_ne (fun heq => hfix' (heq ▸ hr))
              have hne_sz : ∀ j : Fin 16, j.val < i1.val →
                  t'.regs (cpAsyncSzAt (cpPc (pk per false) j)) =
                  t.regs (cpAsyncSzAt (cpPc (pk per false) j)) := by
                intro j _
                have h := List.all_eq_true.mp hszf j (List.mem_finRange _)
                simp only [bne_iff_ne] at h
                exact setReg_regs_ne h.symm
              by_cases h7 : i.val = 7
              · simp only [h7, ↓reduceIte] at hnpc
                refine PostS.lands (d' := D.mk' (.lw per false 1) v)
                  (by simp [code, succ, h7]) htbl ⟨t', hexec, ?_, .inl rfl⟩
                refine ⟨by simp only [t', PTX.next, setReg, Site.pc] at hpc_next ⊢; omega, hat.2.1,
                  by simp [t', PTX.next, setReg, hat.2.2.1, hk0],
                  by simpa [t', PTX.next, setReg, hk0] using hat.2.2.2.1,
                  startRegs_frame hat.2.2.2.2.1
                    (fun r hr => hne_fix r (by simp [packetFixedRegs, hr])),
                  ?_, ?_, ?_⟩
                · simpa [h7] using packetRegs_frame hat.2.2.2.2.2.1 hne_fix hne_sz
                · intro _
                  have hi1_8 : i1 = ⟨8 * (1 : Fin 2).val,
                      by omega⟩ := Fin.ext (by dsimp only [i1]; omega)
                  rw [← hi1_8, ← hpr]
                  simpa [t', next_regs, i1, h7] using (setReg_regs_eq (t := PTX.next t) (d := pr)
                    (val := .pred (scmpi .gt .s (if per = .prime then lenPrime L g v else v.len)
                      (8 * i1.val))))
                · intro _
                  exact ⟨by rw [next_regs,
                      setReg_regs_ne hoff.symm]; exact hat.2.2.2.2.2.2.2.2.1 (.inr rfl),
                    by rw [next_regs,
                        setReg_regs_ne hdst0.symm]; exact hat.2.2.2.2.2.2.2.2.2.1 (.inr rfl),
                    by rw [next_regs, setReg_regs_ne hdst1.symm]
                       exact hat.2.2.2.2.2.2.2.2.2.2.1 (.inl (by omega))⟩
              · simp only [h7, ↓reduceIte] at hnpc
                have hi_add : i + 1 = i1 := Fin.ext (by simp [i1, Fin.val_add]; omega)
                refine PostS.lands (d' := D.mk' (.xl per false i1) v)
                  (by simp [code, succ, h15, h7, hi_add]) htbl ⟨t', hexec, ?_, .inl rfl⟩
                have hdiv : i1.val / 8 = i.val / 8 := by dsimp only [i1]; omega
                have hfin : (⟨i1.val / 8, by omega⟩ : Fin 2) = ⟨i.val / 8, by omega⟩ := Fin.ext hdiv
                refine ⟨by simp only [t', PTX.next, setReg, Site.pc, i1] at hpc_next ⊢; omega,
                    hat.2.1,
                  by simp [t', PTX.next, setReg, hat.2.2.1, hk0],
                  by simpa [t', PTX.next, setReg, hk0] using hat.2.2.2.1,
                  startRegs_frame hat.2.2.2.2.1
                    (fun r hr => hne_fix r (by simp [packetFixedRegs, hr])),
                  packetRegs_frame hat.2.2.2.2.2.1 hne_fix hne_sz, ?_⟩
                obtain ⟨r1, r2, r3, r4, r5, r5', -, -, -⟩ := hat.2.2.2.2.2.2
                refine ⟨by rw [next_regs, setReg_regs_ne hlw0.symm]; rwa [hfin],
                  by rw [next_regs, setReg_regs_ne hlw1.symm]; rwa [hfin],
                  fun _ => by rw [next_regs, setReg_regs_ne hoff.symm]; exact r3 (.inr rfl),
                  fun _ => by rw [next_regs, setReg_regs_ne hdst0.symm]; exact r4 (.inr rfl),
                  fun hge => by
                    rw [next_regs, setReg_regs_ne hdst1.symm]
                    rcases hge with hge | ⟨-, h0⟩
                    · by_cases hi1 : i.val = 1
                      · exact r5 (.inr ⟨hi1, rfl⟩)
                      · exact r5 (.inl (by dsimp only [i1] at hge; omega))
                    · omega,
                  fun hnp h01 => by
                    rcases h01 with ⟨-, h2⟩ | ⟨hi1, -⟩
                    · omega
                    · have hi0 : i.val = 0 := by dsimp only [i1] at hi1; omega
                      have hk2 : pk per false ≥ 2 := by cases per <;> simp_all [pk]
                      simp only [hk2, hi0, and_self, ↓reduceIte, bne_iff_ne] at hroff
                      rw [next_regs, setReg_regs_ne hroff.symm]
                      exact r5' hnp (.inl ⟨hi0, rfl⟩),
                  fun _ _ => by rw [← hpr]; exact setReg_regs_eq,
                  fun h1 => by omega, fun h2 => by omega⟩
            · contradiction
    · cases hu
  · contradiction

private theorem execLocal_pack_b64 {L : Launch} {g d a b : Nat} {t : TState} {x0 x1 : BitVec 64}
    (ha : t.regs a = some (w32 x0)) (hb : t.regs b = some (w32 x1)) :
    execLocal L g t (.move ⟨.pack, .int .b 64, [some d], [.reg a, .reg b]⟩) =
      .ok (PTX.next (setReg t d (w64 (x0 ||| x1 <<< 32)))) := by
  have hrule : (Op.move ⟨.pack, .int .b 64, [some d], [.reg a, .reg b]⟩).rule =
      some .threadMove := rfl
  have hra : readValue L g t 32 (.reg a) = .ok (w32 x0) := by
    simp [readValue, readReg, ha, pure, Except.pure]
  have hrb : readValue L g t 32 (.reg b) = .ok (w32 x1) := by
    simp [readValue, readReg, hb, pure, Except.pure]
  simp only [execLocal, hrule, execMove, DType.width, hra, hrb, Value.bytes, bind, Except.bind,
    pure, Except.pure, joinValue, w32, w64, setReg, PTX.next]
  rfl

private theorem execLocal_add_s64 {L : Launch} {g d a b : Nat} {t : TState} {xa xb : BitVec 64}
    (ha : t.regs a = some (w64 xa)) (hb : t.regs b = some (w64 xb)) :
    execLocal L g t (.int ⟨.add, .int .s 64, false, [some d], [.reg a, .reg b]⟩) =
      .ok (PTX.next (setReg t d (w64 (add64 xa xb)))) := by
  have hrule : (Op.int ⟨.add, .int .s 64, false, [some d], [.reg a, .reg b]⟩).rule =
      some .threadInt := rfl
  have hva : readValue L g t 64 (.reg a) = .ok (w64 xa) := by
    simp [readValue, readReg, ha, pure, Except.pure]
  have hvb : readValue L g t 64 (.reg b) = .ok (w64 xb) := by
    simp [readValue, readReg, hb, pure, Except.pure]
  have hba : readBits L g t 64 (.reg a) = .ok (truncBits 64 xa) := readBits_of_reg ha
  have hbb : readBits L g t 64 (.reg b) = .ok (truncBits 64 xb) := readBits_of_reg hb
  simp only [execLocal, hrule, execInt, DType.width, hva, hvb, hba, hbb, bind, Except.bind,
    pure, Except.pure, add64, r64, w64, setReg, PTX.next]

private theorem execLocal_selp_b32 {L : Launch} {g d p : Nat} {t : TState} {b : Bool}
    (hp : t.regs p = some (.pred b)) :
    execLocal L g t (.int ⟨.selp, .int .b 32, false, [some d], [.imm 16, .imm 0, .reg p]⟩) =
      .ok (PTX.next (setReg t d (w32 (sel b (i32 16) (i32 0))))) := by
  have hrule : (Op.int ⟨.selp, .int .b 32, false, [some d],
      [.imm 16, .imm 0, .reg p]⟩).rule = some .threadMove := rfl
  have h16 : readValue L g t 32 (.imm 16) = .ok (w32 (i32 16)) := by
    pcc_close [readValue, readBits, truncBits, pure, Except.pure, w32, i32]
  have h0 : readValue L g t 32 (.imm 0) = .ok (w32 (i32 0)) := by
    pcc_close [readValue, readBits, truncBits, pure, Except.pure, w32, i32]
  cases b <;> simp only [execLocal, hrule, execMove, DType.width, readReg, hp, h16, h0,
    Value.bytes, bind, Except.bind, pure, Except.pure, sel, setReg, PTX.next, ↓reduceIte,
    Bool.false_eq_true]

private def xhGe2RowOk (pkf : Fin 6) (i : Fin 16) : Bool :=
  if i.val < 2 then true
  else
    let k := pkf.val
    let xpc := xlPc k i
    let h : Fin 2 := ⟨i.val / 8, by omega⟩
    let szK := if k % 2 = 1 then k - 1 else k
    let d1 := dstRegAt (xpc + 1)
    let rOff := srcRegAt (xlPc k 1 + 3) 1
    match s01Instr (xpc + 2), s01Instr (xpc + 3) with
    | some ⟨none, .move ⟨.pack, .int .b 64, [some rP], [.reg rX0, .reg rX1]⟩⟩,
      some ⟨none, .int ⟨.add, .int .s 64, false, [some rS], [.reg rP', .reg rO]⟩⟩ =>
      let baseOk :=
        (rX0 == dstRegAt xpc) && (rX1 == d1) && (rP' == rP) && (rO == rOff) &&
        (rS == cpAsyncSrcAt (cpPc k i)) && (xpc + 4 < 1907) &&
        (d1 != rX0) && (rP != rO) &&
        ([d1, rP, rS].all (fun r =>
          (!packetFixedRegs.contains r) &&
          (r != dstRegAt (lwPc k h)) && (r != dst1RegAt (lwPc k h)) &&
          (r != rOff) && (r != cpAsyncDstAt (cpPc k 0)) && (r != cpAsyncDstAt (cpPc k 1)) &&
          ((List.finRange 16).all (fun j => r != cpAsyncSzAt (cpPc szK j)))))
      if k % 2 = 1 then
        baseOk && (xpc + 4 == cpPc k i)
      else
        match s01Instr (xpc + 4) with
        | some ⟨none, .int ⟨.selp, .int .b 32, false, [some rZ],
            [.imm 16, .imm 0, .reg rPr]⟩⟩ =>
          baseOk && (xpc + 5 == cpPc k i) && (xpc + 5 < 1907) &&
          (rPr == srcRegAt (cpPc k i - 1) 2) && (rZ == cpAsyncSzAt (cpPc k i)) &&
          (d1 != rPr) && (rP != rPr) && (rS != rPr) && (rZ != rS) &&
          (!packetFixedRegs.contains rZ) &&
          (rZ != dstRegAt (lwPc k h)) && (rZ != dst1RegAt (lwPc k h)) &&
          (rZ != rOff) && (rZ != cpAsyncDstAt (cpPc k 0)) && (rZ != cpAsyncDstAt (cpPc k 1)) &&
          ((List.finRange 16).all (fun j => if j.val < i.val then rZ != cpAsyncSzAt (cpPc k j)
            else true))
        | _ => false
    | _, _ => false

private theorem xh_ge2_chk0 : (List.finRange 16).all (xhGe2RowOk 0) = true := by decide +kernel
private theorem xh_ge2_chk1 : (List.finRange 16).all (xhGe2RowOk 1) = true := by decide +kernel
private theorem xh_ge2_chk2 : (List.finRange 16).all (xhGe2RowOk 2) = true := by decide +kernel
private theorem xh_ge2_chk3 : (List.finRange 16).all (xhGe2RowOk 3) = true := by decide +kernel
private theorem xh_ge2_chk4 : (List.finRange 16).all (xhGe2RowOk 4) = true := by decide +kernel
private theorem xh_ge2_chk5 : (List.finRange 16).all (xhGe2RowOk 5) = true := by decide +kernel

private theorem xh_ge2_chk (pkf : Fin 6) (i : Fin 16) : xhGe2RowOk pkf i = true := by
  fin_cases pkf
  · exact List.all_eq_true.mp xh_ge2_chk0 i (List.mem_finRange _)
  · exact List.all_eq_true.mp xh_ge2_chk1 i (List.mem_finRange _)
  · exact List.all_eq_true.mp xh_ge2_chk2 i (List.mem_finRange _)
  · exact List.all_eq_true.mp xh_ge2_chk3 i (List.mem_finRange _)
  · exact List.all_eq_true.mp xh_ge2_chk4 i (List.mem_finRange _)
  · exact List.all_eq_true.mp xh_ge2_chk5 i (List.mem_finRange _)

private theorem stepAt_xh_ge2 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {per : Per} {half : Bool} {i : Fin 16} (hge2 : 2 ≤ i.val) {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.xh per half i, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hok := fin2_all xl_xh_chk (pkFin per half) i
  have hge := xh_ge2_chk (pkFin per half) i
  unfold xhGe2RowOk at hge
  dsimp only at hok
  split at hok
  · rename_i _ _ _ _ _ _ _ d1 s1 lane1 hl _ hx1
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨hm, -⟩, hl1⟩ := hok
    have hck : kernel.code[(Site.xh per half i).pc]? = some ⟨none, .warp ⟨.shfl .idx,
        some (.int .b 32), [some d1], [.reg s1, .imm lane1, .imm 6175], some (.imm (-1))⟩⟩ :=
      s01_code hx1
    have hd1 : dstRegAt (xlPc (pk per half) i + 1) = d1 := by
      unfold dstRegAt; rw [show kernel.code[xlPc (pk per half) i + 1]? = _ from hck]
    have hs1 : dst1RegAt (lwPc (pk per half) ⟨i.val / 8, by omega⟩) = s1 := by
      unfold dst1RegAt
      rw [show kernel.code[lwPc (pk per half) ⟨i.val / 8, by omega⟩]? = _ from s01_code hl]
      simp [hm]
    have hnotlt : ¬ (i.val < 2) := by omega
    simp only [hnotlt, ↓reduceIte, pkFin] at hge
    split at hge
    · rename_i rP rX0 rX1 rS rP' rO hpack hadd
      refine sAt_of_post (hcode := hck) rfl rfl fun {t e u} hat hinv hf => ?_
      have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
      have hr1 : t.regs s1 = some (w32 v.l1) := by rw [← hs1]; exact hat.2.2.2.2.2.2.2.1
      have hlane : readBits L g t 32 (.imm lane1) = .ok (BitVec.ofNat 64 (i.val % 8)) := by
        have hl1' : lane1 = ((i.val % 8 : Nat) : Int) := by omega
        rw [hl1']
        have h8 : i.val % 8 = 0 ∨ i.val % 8 = 1 ∨ i.val % 8 = 2 ∨ i.val % 8 = 3 ∨
            i.val % 8 = 4 ∨ i.val % 8 = 5 ∨ i.val % 8 = 6 ∨ i.val % 8 = 7 := by omega
        rcases h8 with h | h | h | h | h | h | h | h <;> rw [h] <;>
          pcc_close [readBits, truncBits, pure, Except.pure]
      have ha : readValue L g t 32 (.reg s1) = .ok (w32 v.l1) := by
        simp [readValue, readReg, hr1, pure, Except.pure]
      have hmask : readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := by
        pcc_close [readBits, truncBits, pure, Except.pure]
      obtain ⟨recv, ok, he, hu⟩ :=
        site_shfl_idx (p := none) hck hck hmask (by decide) hb32 ha rfl hlane
          (readBits_imm (n := 6175) (by decide)) hf
      obtain rfl := Option.some.inj hu
      cases recv with
      | bits bw x1 =>
        by_cases hbw : bw = 32
        · subst hbw
          let t0 := PTX.next (setReg t d1 (w32 x1))
          let pair := v.x0 ||| x1 <<< 32
          let off := if per = .warm ∧ half then and64 (zext (shl (tidW L g) 4)) 112
            else wideU2 (andi (shl (tidW L g) 3) 56)
          let t1 := PTX.next (setReg t0 rP (w64 pair))
          let t2 := PTX.next (setReg t1 rS (w64 (add64 pair off)))
          let insP : Instr := ⟨none, .move ⟨.pack, .int .b 64, [some rP], [.reg rX0, .reg rX1]⟩⟩
          let insA : Instr := ⟨none, .int ⟨.add, .int .s 64, false, [some rS],
            [.reg rP', .reg rO]⟩⟩
          by_cases hhalf : half = true
          · -- V packet: 2 instructions (pack, add)
            subst hhalf
            have hmod : pk per true % 2 = 1 := by cases per <;> rfl
            simp only [hmod, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
              Bool.not_eq_true', List.all_cons, List.all_nil, Bool.and_true, hd1] at hge
            obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hrX0, hrX1⟩, hrP'⟩, hrO⟩, hrS⟩, hlt4⟩, hd1X0⟩, hrPO⟩,
              ⟨hfr_d1, hfr_rP, hfr_rS⟩⟩, hpc4⟩ := hge
            have hlt' : xlPc (pk per true) i + 4 < 1907 := of_decide_eq_true hlt4
            have htbl : checkCodeTable kernel
                [(xlPc (pk per true) i + 2, insP), (xlPc (pk per true) i + 3, insA)] :=
              checkCodeTable_cons (s01_code hpack)
                (checkCodeTable_cons (s01_code hadd) checkCodeTable_nil)
            have ht0_x0 : t0.regs rX0 = some (w32 v.x0) := by
              rw [next_regs, setReg_regs_ne hd1X0.symm, hrX0]
              exact hat.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
            have ht0_x1 : t0.regs rX1 = some (w32 x1) := by
              rw [hrX1, next_regs, setReg_regs_eq]
            have ht1_p : t1.regs rP' = some (w64 pair) := by
              rw [hrP', next_regs, setReg_regs_eq]
            have ht1_o : t1.regs rO = some (w64 off) := by
              rw [next_regs, setReg_regs_ne hrPO.symm, next_regs,
                setReg_regs_ne (by rw [hrO]; exact hfr_d1.1.1.1.2.symm), hrO]
              exact hat.2.2.2.2.2.2.2.2.1 (.inl (by omega))
            have hexec : execPath Assumptions.all L g
                [(xlPc (pk per true) i + 2, insP), (xlPc (pk per true) i + 3, insA)] t0 =
                some t2 :=
              execPath_cons_local (by simp [t0, PTX.next, setReg, hat.1, Site.pc]) hat.2.1
                rfl rfl (by omega) (execLocal_pack_b64 ht0_x0 ht0_x1)
                (execPath_one_local (by simp [t0, PTX.next, setReg, hat.1, Site.pc])
                  hat.2.1 rfl rfl (by omega) (execLocal_add_s64 ht1_p ht1_o))
            have hwr : ∀ r, r ≠ d1 → r ≠ rP → r ≠ rS → t2.regs r = t.regs r := by
              intro r h1 h2 h3
              simp only [t2, t1, t0, next_regs, setReg_regs_ne h3, setReg_regs_ne h2,
                setReg_regs_ne h1]
            have hne_fix : ∀ r ∈ packetFixedRegs, t2.regs r = t.regs r := fun r hr =>
              hwr r (fun h => not_mem_of_contains_false hfr_d1.1.1.1.1.1.1 (h ▸ hr))
                (fun h => not_mem_of_contains_false hfr_rP.1.1.1.1.1.1 (h ▸ hr))
                (fun h => not_mem_of_contains_false hfr_rS.1.1.1.1.1.1 (h ▸ hr))
            have hne_sz : ∀ j : Fin 16, j.val < 16 →
                t2.regs (cpAsyncSzAt (cpPc (pk per true - 1) j)) =
                t.regs (cpAsyncSzAt (cpPc (pk per true - 1) j)) := by
              intro j _
              have h1 := List.all_eq_true.mp hfr_d1.2 j (List.mem_finRange _)
              have h2 := List.all_eq_true.mp hfr_rP.2 j (List.mem_finRange _)
              have h3 := List.all_eq_true.mp hfr_rS.2 j (List.mem_finRange _)
              simp only [bne_iff_ne] at h1 h2 h3
              exact hwr _ h1.symm h2.symm h3.symm
            refine PostS.lands (d' := D.mk' (.cp per true i 0) { v with x1 := x1 })
              (by simp [code, succ, he, word32]) htbl ⟨t2, hexec, ?_, .inl rfl⟩
            refine ⟨by simp only [t2, t1, t0, PTX.next, setReg, hat.1, Site.pc]; omega,
              hat.2.1, by simp [t2, t1, t0, PTX.next, setReg, hat.2.2.1, hk0],
              by simp [t2, t1, t0, PTX.next, setReg]; simpa [hk0] using hat.2.2.2.1,
              startRegs_frame hat.2.2.2.2.1
                (fun r hr => hne_fix r (by simp [packetFixedRegs, hr])),
              packetRegs_frame hat.2.2.2.2.2.1 hne_fix hne_sz, ?_⟩
            obtain ⟨r1, r2, r3, r4, r5, -, -, -, -⟩ := hat.2.2.2.2.2.2
            refine ⟨(hwr _ hfr_d1.1.1.1.1.1.2.symm hfr_rP.1.1.1.1.1.2.symm
                hfr_rS.1.1.1.1.1.2.symm).trans r1,
              (hwr _ hfr_d1.1.1.1.1.2.symm hfr_rP.1.1.1.1.2.symm
                hfr_rS.1.1.1.1.2.symm).trans r2,
              fun _ => (hwr _ hfr_d1.1.1.1.2.symm hfr_rP.1.1.1.2.symm
                hfr_rS.1.1.1.2.symm).trans (r3 (.inl (by omega))),
              fun _ => (hwr _ hfr_d1.1.1.2.symm hfr_rP.1.1.2.symm
                hfr_rS.1.1.2.symm).trans (r4 (.inl (by omega))),
              fun _ => (hwr _ hfr_d1.1.2.symm hfr_rP.1.2.symm
                hfr_rS.1.2.symm).trans (r5 (.inl (by omega))),
              fun _ h01 => by rcases h01 with ⟨h0, -⟩ | ⟨h1, -⟩ <;> omega,
              fun hnh _ => (hnh rfl).elim, fun h1 => by omega,
              fun _ => by rw [← hrS]; exact setReg_regs_eq⟩
          · -- K packet: 3 instructions (pack, add, selp)
            have hhf : half = false := Bool.eq_false_iff.mpr hhalf
            subst hhf
            have hmod : ¬ (pk per false % 2 = 1) := by cases per <;> simp [pk]
            simp only [hmod, ↓reduceIte] at hge
            split at hge
            · rename_i rZ rPr hselp
              simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true',
                List.all_cons, List.all_nil, Bool.and_true, hd1] at hge
              obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrX0, hrX1⟩, hrP'⟩, hrO⟩, hrS⟩, hlt4⟩, hd1X0⟩, hrPO⟩,
                ⟨hfr_d1, hfr_rP, hfr_rS⟩⟩, hpc5⟩, hlt5⟩, hrPr⟩, hrZ⟩, hd1Pr⟩, hrPPr⟩, hrSPr⟩,
                hrZS⟩, hfixZ⟩, hlw0Z⟩, hlw1Z⟩, hoffZ⟩, hdst0Z⟩, hdst1Z⟩, hszZ⟩ := hge
              have hlt5' : xlPc (pk per false) i + 5 < 1907 := of_decide_eq_true hlt5
              let insZ : Instr := ⟨none, .int ⟨.selp, .int .b 32, false, [some rZ],
                [.imm 16, .imm 0, .reg rPr]⟩⟩
              have htbl : checkCodeTable kernel
                  [(xlPc (pk per false) i + 2, insP), (xlPc (pk per false) i + 3, insA),
                   (xlPc (pk per false) i + 4, insZ)] :=
                checkCodeTable_cons (s01_code hpack)
                  (checkCodeTable_cons (s01_code hadd)
                    (checkCodeTable_cons (s01_code hselp) checkCodeTable_nil))
              have ht0_x0 : t0.regs rX0 = some (w32 v.x0) := by
                rw [next_regs, setReg_regs_ne hd1X0.symm, hrX0]
                exact hat.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
              have ht0_x1 : t0.regs rX1 = some (w32 x1) := by
                rw [hrX1, next_regs, setReg_regs_eq]
              have ht1_p : t1.regs rP' = some (w64 pair) := by
                rw [hrP', next_regs, setReg_regs_eq]
              have ht1_o : t1.regs rO = some (w64 off) := by
                rw [next_regs, setReg_regs_ne hrPO.symm, next_regs,
                  setReg_regs_ne (by rw [hrO]; exact hfr_d1.1.1.1.2.symm), hrO]
                exact hat.2.2.2.2.2.2.2.2.1 (.inl (by omega))
              let len := if per = .prime then lenPrime L g v else v.len
              have ht2_pr : t2.regs rPr = some (.pred (scmpi .gt .s len (8 * i.val))) := by
                rw [next_regs, setReg_regs_ne hrSPr.symm, next_regs, setReg_regs_ne hrPPr.symm,
                  next_regs, setReg_regs_ne hd1Pr.symm, hrPr]
                exact hat.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
              let t3 := PTX.next (setReg t2 rZ (w32 (sel (scmpi .gt .s len (8 * i.val))
                (i32 16) (i32 0))))
              have hexec : execPath Assumptions.all L g
                  [(xlPc (pk per false) i + 2, insP), (xlPc (pk per false) i + 3, insA),
                   (xlPc (pk per false) i + 4, insZ)] t0 = some t3 :=
                execPath_cons_local (by simp [t0, PTX.next, setReg, hat.1, Site.pc]) hat.2.1
                  rfl rfl (by omega) (execLocal_pack_b64 ht0_x0 ht0_x1)
                  (execPath_cons_local (by simp [t0, PTX.next, setReg, hat.1, Site.pc])
                    hat.2.1 rfl rfl (by omega) (execLocal_add_s64 ht1_p ht1_o)
                    (execPath_one_local (by simp [t0, PTX.next, setReg, hat.1, Site.pc])
                      hat.2.1 rfl rfl (by omega) (execLocal_selp_b32 ht2_pr)))
              have hwr : ∀ r, r ≠ d1 → r ≠ rP → r ≠ rS → r ≠ rZ → t3.regs r = t.regs r := by
                intro r h1 h2 h3 h4
                simp only [t3, t2, t1, t0, next_regs, setReg_regs_ne h4, setReg_regs_ne h3,
                  setReg_regs_ne h2, setReg_regs_ne h1]
              have hne_fix : ∀ r ∈ packetFixedRegs, t3.regs r = t.regs r := fun r hr =>
                hwr r (fun h => not_mem_of_contains_false hfr_d1.1.1.1.1.1.1 (h ▸ hr))
                  (fun h => not_mem_of_contains_false hfr_rP.1.1.1.1.1.1 (h ▸ hr))
                  (fun h => not_mem_of_contains_false hfr_rS.1.1.1.1.1.1 (h ▸ hr))
                  (fun h => not_mem_of_contains_false hfixZ (h ▸ hr))
              have hsz_prev : SzReady (pk per false) len i.val t3 := by
                refine szReady_frame hat.2.2.2.2.2.1.2.1 ?_
                intro j hj
                have h1 := List.all_eq_true.mp hfr_d1.2 j (List.mem_finRange _)
                have h2 := List.all_eq_true.mp hfr_rP.2 j (List.mem_finRange _)
                have h3 := List.all_eq_true.mp hfr_rS.2 j (List.mem_finRange _)
                have h4 := List.all_eq_true.mp hszZ j (List.mem_finRange _)
                simp only [hj, ↓reduceIte, bne_iff_ne] at h1 h2 h3 h4
                exact hwr _ h1.symm h2.symm h3.symm h4.symm
              have hsz_ext : SzReady (pk per false) len (i.val + 1) t3 :=
                szReady_extend hsz_prev (fun _ _ => rfl) (by rw [← hrZ]; exact setReg_regs_eq)
              have hpk_next : PacketRegs p L g w { v with x1 := x1 } per false (i.val + 1) t3 := by
                have hpk0 := packetRegs_frame hat.2.2.2.2.2.1 hne_fix (fun j hj => by
                  simp only [Bool.false_eq_true, ↓reduceIte] at hj
                  have h1 := List.all_eq_true.mp hfr_d1.2 j (List.mem_finRange _)
                  have h2 := List.all_eq_true.mp hfr_rP.2 j (List.mem_finRange _)
                  have h3 := List.all_eq_true.mp hfr_rS.2 j (List.mem_finRange _)
                  have h4 := List.all_eq_true.mp hszZ j (List.mem_finRange _)
                  simp only [hj, ↓reduceIte, bne_iff_ne] at h1 h2 h3 h4
                  exact hwr _ h1.symm h2.symm h3.symm h4.symm)
                exact ⟨hpk0.1, hsz_ext, hpk0.2.2⟩
              refine PostS.lands (d' := D.mk' (.cp per false i 0) { v with x1 := x1 })
                (by simp [code, succ, he, word32]) htbl ⟨t3, hexec, ?_, .inl rfl⟩
              refine ⟨by simp only [t3, t2, t1, t0, PTX.next, setReg, hat.1, Site.pc]; omega,
                hat.2.1, by simp [t3, t2, t1, t0, PTX.next, setReg, hat.2.2.1, hk0],
                by simp [t3, t2, t1, t0, PTX.next, setReg]; simpa [hk0] using hat.2.2.2.1,
                startRegs_frame hat.2.2.2.2.1
                  (fun r hr => hne_fix r (by simp [packetFixedRegs, hr])),
                hpk_next, ?_⟩
              obtain ⟨r1, r2, r3, r4, r5, -, -, -, -⟩ := hat.2.2.2.2.2.2
              refine ⟨(hwr _ hfr_d1.1.1.1.1.1.2.symm hfr_rP.1.1.1.1.1.2.symm
                  hfr_rS.1.1.1.1.1.2.symm hlw0Z.symm).trans r1,
                (hwr _ hfr_d1.1.1.1.1.2.symm hfr_rP.1.1.1.1.2.symm
                  hfr_rS.1.1.1.1.2.symm hlw1Z.symm).trans r2,
                fun _ => (hwr _ hfr_d1.1.1.1.2.symm hfr_rP.1.1.1.2.symm
                  hfr_rS.1.1.1.2.symm hoffZ.symm).trans (r3 (.inl (by omega))),
                fun _ => (hwr _ hfr_d1.1.1.2.symm hfr_rP.1.1.2.symm
                  hfr_rS.1.1.2.symm hdst0Z.symm).trans (r4 (.inl (by omega))),
                fun _ => (hwr _ hfr_d1.1.2.symm hfr_rP.1.2.symm
                  hfr_rS.1.2.symm hdst1Z.symm).trans (r5 (.inl (by omega))),
                fun _ h01 => by rcases h01 with ⟨h0, -⟩ | ⟨h1, -⟩ <;> omega,
                fun _ hlt2 => by omega, fun h1 => by omega,
                fun _ => by
                  rw [← hrS, next_regs, setReg_regs_ne hrZS.symm, next_regs, setReg_regs_eq]⟩
            · contradiction
        · exact PostS.stop (by simp [code, succ, he, word32, hbw])
      | _ => exact PostS.stop (by simp [code, succ, he, word32])
    · contradiction
  · contradiction

private theorem execLocal_add_s32 {L : Launch} {g d a b : Nat} {t : TState} {xa xb : BitVec 64}
    (ha : t.regs a = some (w32 xa)) (hb : t.regs b = some (w32 xb)) :
    execLocal L g t (.int ⟨.add, .int .s 32, false, [some d], [.reg a, .reg b]⟩) =
      .ok (PTX.next (setReg t d (w32 (add32 xa xb)))) := by
  have hrule : (Op.int ⟨.add, .int .s 32, false, [some d], [.reg a, .reg b]⟩).rule =
      some .threadInt := rfl
  have hva : readValue L g t 32 (.reg a) = .ok (w32 xa) := by
    simp [readValue, readReg, ha, pure, Except.pure]
  have hvb : readValue L g t 32 (.reg b) = .ok (w32 xb) := by
    simp [readValue, readReg, hb, pure, Except.pure]
  have hba : readBits L g t 32 (.reg a) = .ok (truncBits 32 xa) := readBits_of_reg ha
  have hbb : readBits L g t 32 (.reg b) = .ok (truncBits 32 xb) := readBits_of_reg hb
  simp only [execLocal, hrule, execInt, DType.width, hva, hvb, hba, hbb, bind, Except.bind,
    pure, Except.pure, add32, r32, w32, setReg, PTX.next]

private theorem execLocal_shl_b32 {L : Launch} {g d a : Nat} {n : Nat} {t : TState} {xa : BitVec 64}
    (_hn : n < 32) (ha : t.regs a = some (w32 xa)) :
    execLocal L g t (.int ⟨.shl, .int .b 32, false, [some d], [.reg a, .imm (n : Int)]⟩) =
      .ok (PTX.next (setReg t d (w32 (shl xa n)))) := by
  have hrule : (Op.int ⟨.shl, .int .b 32, false, [some d], [.reg a, .imm (n : Int)]⟩).rule =
      some .threadInt := rfl
  have hba : readBits L g t 32 (.reg a) = .ok (truncBits 32 xa) := readBits_of_reg ha
  have hbn : readBits L g t 32 (.imm (n : Int)) = .ok (i32 (n : Int)) := by
    simp [readBits, pure, Except.pure, i32]
  simp only [execLocal, hrule, execInt, DType.width, hba, hbn, bind, Except.bind,
    pure, Except.pure, shl, r32, w32, setReg, PTX.next]
  rfl

private theorem execLocal_mul_wide_u32_2 {L : Launch} {g d a : Nat} {t : TState} {xa : BitVec 64}
    (ha : t.regs a = some (w32 xa)) :
    execLocal L g t (.int ⟨.mul .wide, .int .u 32, false, [some d], [.reg a, .imm 2]⟩) =
      .ok (PTX.next (setReg t d (w64 (wideU2 xa)))) := by
  have hrule : (Op.int ⟨.mul .wide, .int .u 32, false, [some d], [.reg a, .imm 2]⟩).rule =
      some .threadInt := rfl
  have hba : readBits L g t 32 (.reg a) = .ok (truncBits 32 xa) := readBits_of_reg ha
  have hb2 : readBits L g t 32 (.imm 2) = .ok (BitVec.ofNat 64 2) := by
    pcc_close [readBits, truncBits, pure, Except.pure]
  simp only [execLocal, hrule, execInt, DType.width, DType.kind?, hba, hb2, bind, Except.bind,
    pure, Except.pure, wideU2, mulWide, w64, setReg, PTX.next]
  rfl

private theorem execLocal_cvt_u64_u32 {L : Launch} {g d a : Nat} {t : TState} {xa : BitVec 64}
    (ha : t.regs a = some (w32 xa)) :
    execLocal L g t (.cvt ⟨.int .u 64, .int .u 32, none, false, false, false, false, false,
      false, false, d, .same, [.reg a]⟩) =
      .ok (PTX.next (setReg t d (w64 (zext xa)))) := by
  have hrule : (Op.cvt ⟨.int .u 64, .int .u 32, none, false, false, false, false, false,
      false, false, d, .same, [.reg a]⟩).rule = some .threadCvt := rfl
  have hva : readValue L g t 32 (.reg a) = .ok (w32 xa) := by
    simp [readValue, readReg, ha, pure, Except.pure]
  have hba : readBits L g t 32 (.reg a) = .ok (truncBits 32 xa) := readBits_of_reg ha
  simp only [execLocal, hrule, execCvt, hva, hba, bind, Except.bind, pure, Except.pure,
    zext, r32, w64, setReg, PTX.next]

private theorem execLocal_and_b64_imm {L : Launch} {g d a : Nat} {n : Int} {t : TState}
    {xa : BitVec 64} (ha : t.regs a = some (w64 xa)) :
    execLocal L g t (.int ⟨.and, .int .b 64, false, [some d], [.reg a, .imm n]⟩) =
      .ok (PTX.next (setReg t d (w64 (and64 xa n)))) := by
  have hrule : (Op.int ⟨.and, .int .b 64, false, [some d], [.reg a, .imm n]⟩).rule =
      some .threadInt := rfl
  have hba : readBits L g t 64 (.reg a) = .ok (truncBits 64 xa) := readBits_of_reg ha
  have hbn : readBits L g t 64 (.imm n) = .ok (truncBits 64 (BitVec.ofInt 64 n)) := by
    simp [readBits, pure, Except.pure]
  simp only [execLocal, hrule, execInt, DType.width, hba, hbn, bind, Except.bind,
    pure, Except.pure, and64, r64, w64, setReg, PTX.next]
  rfl

private def xhRow1Ok (pkf : Fin 6) : Bool :=
  let k := pkf.val
  let xpc := xlPc k 1
  let d1 := dstRegAt (xpc + 1)
  let rOff := srcRegAt (xpc + 3) 1
  let szK := if k % 2 = 1 then k - 1 else k
  match s01Instr (xpc + 2), s01Instr (xpc + 3) with
  | some ⟨none, .move ⟨.pack, .int .b 64, [some rP], [.reg rX0, .reg rX1]⟩⟩,
    some ⟨none, .int ⟨.add, .int .s 64, false, [some rS], [.reg rP', .reg rO]⟩⟩ =>
    let baseOk :=
      (rX0 == dstRegAt xpc) && (rX1 == d1) && (rP' == rP) && (rO == rOff) &&
      (rS == cpAsyncSrcAt (cpPc k 1)) && (xpc + 6 < 1907) &&
      (d1 != rX0) && (rP != rO) &&
      ([d1, rP, rS].all (fun r =>
        (!packetFixedRegs.contains r) &&
        (r != dstRegAt (lwPc k 0)) && (r != dst1RegAt (lwPc k 0)) &&
        (r != rOff) && (r != cpAsyncDstAt (cpPc k 0)) &&
        (r != cpAsyncDstAt (cpPc k 1)) &&
        ((List.finRange 16).all (fun j => r != cpAsyncSzAt (cpPc szK j)))))
    if k < 2 then
      if k = 1 then baseOk && (xpc + 4 == cpPc k 1)
      else match s01Instr (xpc + 4) with
        | some ⟨none, .int ⟨.selp, .int .b 32, false, [some rZ],
            [.imm 16, .imm 0, .reg rPr]⟩⟩ =>
          baseOk && (xpc + 5 == cpPc k 1) &&
          (rPr == srcRegAt (cpPc k 1 - 1) 2) && (rZ == cpAsyncSzAt (cpPc k 1)) &&
          (d1 != rPr) && (rP != rPr) && (rS != rPr) && (rZ != rS) &&
          (!packetFixedRegs.contains rZ) && (rZ != dstRegAt (lwPc k 0)) &&
          (rZ != dst1RegAt (lwPc k 0)) && (rZ != rOff) &&
          (rZ != cpAsyncDstAt (cpPc k 0)) && (rZ != cpAsyncDstAt (cpPc k 1)) &&
          (rZ != cpAsyncSzAt (cpPc k 0))
        | _ => false
    else
      let swzOdd := match k with
        | 2 => dstRegAt 991 | 3 => dstRegAt 1233 | _ => dstRegAt 1459
      let rRoff := srcRegAt (xpc + 4) 1
      match s01Instr (xpc + 4) with
      | some ⟨none, .int ⟨.add, .int .s 32, false, [some rD1], [.reg rSw, .reg rRo]⟩⟩ =>
        let d1Ok := baseOk && (rSw == swzOdd) && (rRo == rRoff) &&
          (rD1 == cpAsyncDstAt (cpPc k 1)) &&
          (d1 != rRoff) && (rP != rRoff) && (rS != rRoff) &&
          (rD1 != rS) && (!packetFixedRegs.contains rD1) &&
          (rD1 != dstRegAt (lwPc k 0)) && (rD1 != dst1RegAt (lwPc k 0)) &&
          (rD1 != rOff) && (rD1 != cpAsyncDstAt (cpPc k 0)) &&
          ((List.finRange 16).all (fun j => rD1 != cpAsyncSzAt (cpPc szK j)))
        if k % 2 = 1 then d1Ok && (xpc + 5 == cpPc k 1)
        else match s01Instr (xpc + 5) with
          | some ⟨none, .int ⟨.selp, .int .b 32, false, [some rZ],
              [.imm 16, .imm 0, .reg rPr]⟩⟩ =>
            d1Ok && (xpc + 6 == cpPc k 1) &&
            (rPr == srcRegAt (cpPc k 1 - 1) 2) && (rZ == cpAsyncSzAt (cpPc k 1)) &&
            (d1 != rPr) && (rP != rPr) && (rS != rPr) && (rD1 != rPr) &&
            (rZ != rS) && (rZ != rD1) &&
            (!packetFixedRegs.contains rZ) && (rZ != dstRegAt (lwPc k 0)) &&
            (rZ != dst1RegAt (lwPc k 0)) && (rZ != rOff) &&
            (rZ != cpAsyncDstAt (cpPc k 0)) && (rZ != cpAsyncSzAt (cpPc k 0))
          | _ => false
      | _ => false
  | _, _ => false

private theorem xh_row1_chk : (List.finRange 6).all xhRow1Ok = true := by decide +kernel

private theorem stepAt_xh_row1 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {per : Per} {half : Bool} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.xh per half 1, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hok := fin2_all xl_xh_chk (pkFin per half) 1
  have hr1 := List.all_eq_true.mp xh_row1_chk (pkFin per half) (List.mem_finRange _)
  unfold xhRow1Ok at hr1
  dsimp only at hok
  split at hok
  · rename_i _ _ _ _ _ _ _ d1 s1 lane1 hl _ hx1
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨hm, -⟩, hl1⟩ := hok
    have hck : kernel.code[(Site.xh per half 1).pc]? = some ⟨none, .warp ⟨.shfl .idx,
        some (.int .b 32), [some d1], [.reg s1, .imm lane1, .imm 6175], some (.imm (-1))⟩⟩ :=
      s01_code hx1
    have hd1 : dstRegAt (xlPc (pk per half) 1 + 1) = d1 := by
      unfold dstRegAt; rw [show kernel.code[xlPc (pk per half) 1 + 1]? = _ from hck]
    have hs1 : dst1RegAt (lwPc (pk per half) 0) = s1 := by
      unfold dst1RegAt
      rw [show kernel.code[lwPc (pk per half) 0]? = _ from s01_code hl]
      simp [hm]
    simp only [pkFin] at hr1
    rw [hd1] at hr1
    split at hr1
    · rename_i rP rX0 rX1 rS rP' rO hpack hadd
      refine sAt_of_post (hcode := hck) rfl rfl fun {t e u} hat hinv hf => ?_
      have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
      have hreg_s1 : t.regs s1 = some (w32 v.l1) := by rw [← hs1]; exact hat.2.2.2.2.2.2.2.1
      have hlane : readBits L g t 32 (.imm lane1) = .ok (BitVec.ofNat 64 1) := by
        have hl1' : lane1 = 1 := by omega
        rw [hl1']; pcc_close [readBits, truncBits, pure, Except.pure]
      have ha : readValue L g t 32 (.reg s1) = .ok (w32 v.l1) := by
        simp [readValue, readReg, hreg_s1, pure, Except.pure]
      have hmask : readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := by
        pcc_close [readBits, truncBits, pure, Except.pure]
      obtain ⟨recv, ok, he, hu⟩ :=
        site_shfl_idx (p := none) hck hck hmask (by decide) hb32 ha rfl hlane
          (readBits_imm (n := 6175) (by decide)) hf
      obtain rfl := Option.some.inj hu
      cases recv with
      | bits bw x1 =>
        by_cases hbw : bw = 32
        · subst hbw
          let t0 := PTX.next (setReg t d1 (w32 x1))
          let pair := v.x0 ||| x1 <<< 32
          let off := if per = .warm ∧ half then and64 (zext (shl (tidW L g) 4)) 112
            else wideU2 (andi (shl (tidW L g) 3) 56)
          let t1 := PTX.next (setReg t0 rP (w64 pair))
          let t2 := PTX.next (setReg t1 rS (w64 (add64 pair off)))
          let insP : Instr := ⟨none, .move ⟨.pack, .int .b 64, [some rP], [.reg rX0, .reg rX1]⟩⟩
          let insA : Instr := ⟨none, .int ⟨.add, .int .s 64, false, [some rS],
            [.reg rP', .reg rO]⟩⟩
          cases per
          · -- prime (k = 0 or 1)
            cases half
            · -- prime, false (k = 0): pack, add, selp
              simp only [pk, show (0 : Nat) < 2 by decide, ↓reduceIte,
                show ¬ ((0 : Nat) = 1) by decide] at hr1
              split at hr1
              · rename_i rZ rPr hselp
                simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true',
                  List.all_cons, List.all_nil, Bool.and_true] at hr1
                obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrX0, hrX1⟩, hrP'⟩, hrO⟩, hrS⟩, hlt6⟩, hd1X0⟩, hrPO⟩,
                  ⟨hfr_d1, hfr_rP, hfr_rS⟩⟩, hpc5⟩, hrPr⟩, hrZ⟩, hd1Pr⟩, hrPPr⟩, hrSPr⟩, hrZS⟩,
                  hfixZ⟩, hlw0Z⟩, hlw1Z⟩, hoffZ⟩, hdst0Z⟩, hdst1Z⟩, hsz0Z⟩ := hr1
                have hlt6' : xlPc 0 1 + 6 < 1907 := of_decide_eq_true hlt6
                let insZ : Instr := ⟨none, .int ⟨.selp, .int .b 32, false, [some rZ],
                  [.imm 16, .imm 0, .reg rPr]⟩⟩
                have htbl : checkCodeTable kernel
                    [(xlPc 0 1 + 2, insP), (xlPc 0 1 + 3, insA), (xlPc 0 1 + 4, insZ)] :=
                  checkCodeTable_cons (s01_code hpack)
                    (checkCodeTable_cons (s01_code hadd)
                      (checkCodeTable_cons (s01_code hselp) checkCodeTable_nil))
                have ht0_x0 : t0.regs rX0 = some (w32 v.x0) := by
                  rw [next_regs, setReg_regs_ne hd1X0.symm, hrX0]
                  exact hat.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
                have ht0_x1 : t0.regs rX1 = some (w32 x1) := by
                  rw [hrX1, next_regs, setReg_regs_eq]
                have ht1_p : t1.regs rP' = some (w64 pair) := by
                  rw [hrP', next_regs, setReg_regs_eq]
                have ht1_o : t1.regs rO = some (w64 off) := by
                  rw [next_regs, setReg_regs_ne hrPO.symm, next_regs,
                    setReg_regs_ne (by rw [hrO]; exact hfr_d1.1.1.1.2.symm), hrO]
                  exact hat.2.2.2.2.2.2.2.2.1 (.inl (by decide))
                have ht2_pr : t2.regs rPr = some (.pred (scmpi .gt .s (lenPrime L g v) 8)) := by
                  rw [next_regs, setReg_regs_ne hrSPr.symm, next_regs, setReg_regs_ne hrPPr.symm,
                    next_regs, setReg_regs_ne hd1Pr.symm, hrPr]
                  exact hat.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
                let t3 := PTX.next (setReg t2 rZ (w32 (sel (scmpi .gt .s (lenPrime L g v) 8)
                  (i32 16) (i32 0))))
                have hexec : execPath Assumptions.all L g
                    [(xlPc 0 1 + 2, insP), (xlPc 0 1 + 3, insA), (xlPc 0 1 + 4, insZ)] t0 =
                    some t3 :=
                  execPath_cons_local (by simp [t0, PTX.next, setReg, hat.1, Site.pc, pk]) hat.2.1
                    rfl rfl (by omega) (execLocal_pack_b64 ht0_x0 ht0_x1)
                    (execPath_cons_local (by simp [t0, PTX.next, setReg, hat.1, Site.pc,
                        pk]) hat.2.1
                      rfl rfl (by omega) (execLocal_add_s64 ht1_p ht1_o)
                      (execPath_one_local (by simp [t0, PTX.next, setReg, hat.1, Site.pc,
                          pk]) hat.2.1
                        rfl rfl (by omega) (execLocal_selp_b32 ht2_pr)))
                have hwr : ∀ r, r ≠ d1 → r ≠ rP → r ≠ rS → r ≠ rZ → t3.regs r = t.regs r := by
                  intro r h1 h2 h3 h4
                  simp only [t3, t2, t1, t0, next_regs, setReg_regs_ne h4, setReg_regs_ne h3,
                    setReg_regs_ne h2, setReg_regs_ne h1]
                have hne_fix : ∀ r ∈ packetFixedRegs, t3.regs r = t.regs r := fun r hr =>
                  hwr r (fun h => not_mem_of_contains_false hfr_d1.1.1.1.1.1.1 (h ▸ hr))
                    (fun h => not_mem_of_contains_false hfr_rP.1.1.1.1.1.1 (h ▸ hr))
                    (fun h => not_mem_of_contains_false hfr_rS.1.1.1.1.1.1 (h ▸ hr))
                    (fun h => not_mem_of_contains_false hfixZ (h ▸ hr))
                have hsz_prev : SzReady 0 (lenPrime L g v) 1 t3 := by
                  refine szReady_frame hat.2.2.2.2.2.1.2.1 ?_
                  intro j hj
                  have hj0 : j = 0 := Fin.ext (by omega)
                  subst hj0
                  have h1 := List.all_eq_true.mp hfr_d1.2 0 (List.mem_finRange _)
                  have h2 := List.all_eq_true.mp hfr_rP.2 0 (List.mem_finRange _)
                  have h3 := List.all_eq_true.mp hfr_rS.2 0 (List.mem_finRange _)
                  simp only [bne_iff_ne] at h1 h2 h3
                  exact hwr _ h1.symm h2.symm h3.symm hsz0Z.symm
                have hsz_ext : SzReady 0 (lenPrime L g v) 2 t3 :=
                  szReady_extend (i := 1) hsz_prev (fun _ _ => rfl)
                    (by rw [← hrZ]; exact setReg_regs_eq)
                have hpk_next : PacketRegs p L g w { v with x1 := x1 } .prime false 2 t3 := by
                  have hpk0 := packetRegs_frame hat.2.2.2.2.2.1 hne_fix (fun j hj => by
                    simp only [Bool.false_eq_true, ↓reduceIte] at hj
                    have hj0 : j = 0 := Fin.ext (by omega)
                    subst hj0
                    have h1 := List.all_eq_true.mp hfr_d1.2 0 (List.mem_finRange _)
                    have h2 := List.all_eq_true.mp hfr_rP.2 0 (List.mem_finRange _)
                    have h3 := List.all_eq_true.mp hfr_rS.2 0 (List.mem_finRange _)
                    simp only [bne_iff_ne] at h1 h2 h3
                    exact hwr _ h1.symm h2.symm h3.symm hsz0Z.symm)
                  exact ⟨hpk0.1, hsz_ext, hpk0.2.2⟩
                refine PostS.lands (d' := D.mk' (.cp .prime false 1 0) { v with x1 := x1 })
                  (by simp [code, succ, he, word32]) htbl ⟨t3, hexec, ?_, .inl rfl⟩
                refine ⟨by simp only [t3, t2, t1, t0, PTX.next, setReg, hat.1, Site.pc, pk]; omega,
                  hat.2.1, by simp [t3, t2, t1, t0, PTX.next, setReg, hat.2.2.1, hk0],
                  by simp [t3, t2, t1, t0, PTX.next, setReg]; simpa [hk0] using hat.2.2.2.1,
                  startRegs_frame hat.2.2.2.2.1
                    (fun r hr => hne_fix r (by simp [packetFixedRegs, hr])),
                  hpk_next, ?_⟩
                obtain ⟨r1, r2, r3, r4, -, -, -, -, -⟩ := hat.2.2.2.2.2.2
                have hdst1_su : t3.regs (cpAsyncDstAt (cpPc 0 1)) =
                    some (w32 (swz (addi (rowBase L g) 69632))) := by
                  have h := hpk_next.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  have heq : cpAsyncDstAt (cpPc 0 1) = dstRegAt 370 := by decide +kernel
                  rw [heq]; exact h
                refine ⟨(hwr _ hfr_d1.1.1.1.1.1.2.symm hfr_rP.1.1.1.1.1.2.symm
                    hfr_rS.1.1.1.1.1.2.symm hlw0Z.symm).trans r1,
                  (hwr _ hfr_d1.1.1.1.1.2.symm hfr_rP.1.1.1.1.2.symm
                    hfr_rS.1.1.1.1.2.symm hlw1Z.symm).trans r2,
                  fun _ => (hwr _ hfr_d1.1.1.1.2.symm hfr_rP.1.1.1.2.symm
                    hfr_rS.1.1.1.2.symm hoffZ.symm).trans (r3 (.inl (by decide))),
                  fun _ => (hwr _ hfr_d1.1.1.2.symm hfr_rP.1.1.2.symm
                    hfr_rS.1.1.2.symm hdst0Z.symm).trans (r4 (.inl (by decide))),
                  fun _ => hdst1_su, fun hnp _ => (hnp rfl).elim,
                  fun _ hlt2 => by omega, fun h1 => by omega,
                  fun _ => by
                    simp only [pk]; rw [← hrS, next_regs, setReg_regs_ne hrZS.symm, next_regs,
                        setReg_regs_eq]⟩
              · contradiction
            · -- prime, true (k = 1): pack, add
              simp only [pk, show (1 : Nat) < 2 by decide, ↓reduceIte, Bool.and_eq_true,
                beq_iff_eq, bne_iff_ne, Bool.not_eq_true', List.all_cons, List.all_nil,
                Bool.and_true] at hr1
              obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hrX0, hrX1⟩, hrP'⟩, hrO⟩, hrS⟩, hlt6⟩, hd1X0⟩, hrPO⟩,
                ⟨hfr_d1, hfr_rP, hfr_rS⟩⟩, hpc4⟩ := hr1
              have hlt6' : xlPc 1 1 + 6 < 1907 := of_decide_eq_true hlt6
              have htbl : checkCodeTable kernel
                  [(xlPc 1 1 + 2, insP), (xlPc 1 1 + 3, insA)] :=
                checkCodeTable_cons (s01_code hpack)
                  (checkCodeTable_cons (s01_code hadd) checkCodeTable_nil)
              have ht0_x0 : t0.regs rX0 = some (w32 v.x0) := by
                rw [next_regs, setReg_regs_ne hd1X0.symm, hrX0]
                exact hat.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
              have ht0_x1 : t0.regs rX1 = some (w32 x1) := by
                rw [hrX1, next_regs, setReg_regs_eq]
              have ht1_p : t1.regs rP' = some (w64 pair) := by
                rw [hrP', next_regs, setReg_regs_eq]
              have ht1_o : t1.regs rO = some (w64 off) := by
                rw [next_regs, setReg_regs_ne hrPO.symm, next_regs,
                  setReg_regs_ne (by rw [hrO]; exact hfr_d1.1.1.1.2.symm), hrO]
                exact hat.2.2.2.2.2.2.2.2.1 (.inl (by decide))
              have hexec : execPath Assumptions.all L g
                  [(xlPc 1 1 + 2, insP), (xlPc 1 1 + 3, insA)] t0 = some t2 :=
                execPath_cons_local (by simp [t0, PTX.next, setReg, hat.1, Site.pc, pk]) hat.2.1
                  rfl rfl (by omega) (execLocal_pack_b64 ht0_x0 ht0_x1)
                  (execPath_one_local (by simp [t0, PTX.next, setReg, hat.1, Site.pc, pk]) hat.2.1
                    rfl rfl (by omega) (execLocal_add_s64 ht1_p ht1_o))
              have hwr : ∀ r, r ≠ d1 → r ≠ rP → r ≠ rS → t2.regs r = t.regs r := by
                intro r h1 h2 h3
                simp only [t2, t1, t0, next_regs, setReg_regs_ne h3, setReg_regs_ne h2,
                  setReg_regs_ne h1]
              have hne_fix : ∀ r ∈ packetFixedRegs, t2.regs r = t.regs r := fun r hr =>
                hwr r (fun h => not_mem_of_contains_false hfr_d1.1.1.1.1.1.1 (h ▸ hr))
                  (fun h => not_mem_of_contains_false hfr_rP.1.1.1.1.1.1 (h ▸ hr))
                  (fun h => not_mem_of_contains_false hfr_rS.1.1.1.1.1.1 (h ▸ hr))
              have hne_sz : ∀ j : Fin 16, j.val < 16 →
                  t2.regs (cpAsyncSzAt (cpPc 0 j)) = t.regs (cpAsyncSzAt (cpPc 0 j)) := by
                intro j _
                have h1 := List.all_eq_true.mp hfr_d1.2 j (List.mem_finRange _)
                have h2 := List.all_eq_true.mp hfr_rP.2 j (List.mem_finRange _)
                have h3 := List.all_eq_true.mp hfr_rS.2 j (List.mem_finRange _)
                simp only [bne_iff_ne] at h1 h2 h3
                exact hwr _ h1.symm h2.symm h3.symm
              have hpk_next := packetRegs_frame hat.2.2.2.2.2.1 hne_fix hne_sz
              refine PostS.lands (d' := D.mk' (.cp .prime true 1 0) { v with x1 := x1 })
                (by simp [code, succ, he, word32]) htbl ⟨t2, hexec, ?_, .inl rfl⟩
              refine ⟨by simp only [t2, t1, t0, PTX.next, setReg, hat.1, Site.pc, pk]; omega,
                hat.2.1, by simp [t2, t1, t0, PTX.next, setReg, hat.2.2.1, hk0],
                by simp [t2, t1, t0, PTX.next, setReg]; simpa [hk0] using hat.2.2.2.1,
                startRegs_frame hat.2.2.2.2.1
                  (fun r hr => hne_fix r (by simp [packetFixedRegs, hr])),
                hpk_next, ?_⟩
              obtain ⟨r1, r2, r3, r4, -, -, -, -, -⟩ := hat.2.2.2.2.2.2
              have hdst1_su : t2.regs (cpAsyncDstAt (cpPc 1 1)) =
                  some (w32 (swz (addi (rowBase L g) 69632))) := by
                have h := hpk_next.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                have heq : cpAsyncDstAt (cpPc 1 1) = dstRegAt 370 := by decide +kernel
                rw [heq]; exact h
              refine ⟨(hwr _ hfr_d1.1.1.1.1.1.2.symm hfr_rP.1.1.1.1.1.2.symm
                  hfr_rS.1.1.1.1.1.2.symm).trans r1,
                (hwr _ hfr_d1.1.1.1.1.2.symm hfr_rP.1.1.1.1.2.symm
                  hfr_rS.1.1.1.1.2.symm).trans r2,
                fun _ => (hwr _ hfr_d1.1.1.1.2.symm hfr_rP.1.1.1.2.symm
                  hfr_rS.1.1.1.2.symm).trans (r3 (.inl (by decide))),
                fun _ => (hwr _ hfr_d1.1.1.2.symm hfr_rP.1.1.2.symm
                  hfr_rS.1.1.2.symm).trans (r4 (.inl (by decide))),
                fun _ => hdst1_su, fun hnp _ => (hnp rfl).elim,
                fun hnh _ => (hnh rfl).elim, fun h1 => by omega,
                fun _ => by simp only [pk]; rw [← hrS, next_regs, setReg_regs_eq]; simp [pair, off]⟩
          · -- warm or steady (k = 2, 3, 4, 5): pack, add.s64, add.s32, [selp]
            have hge2k : ¬ (pk .warm half < 2) := by cases half <;> decide
            simp only [hge2k, ↓reduceIte] at hr1
            split at hr1
            · rename_i rD1 rSw rRo hadd32
              let s := if half then nslot v.slot else v.slot
              let rOffVal := shl s 15
              let swzOddVal := if half then
                swz (addi (add32 (sbW L) (andi (shl (tidW L g) 4) 1008)) 69632)
                else swz (addi (rowsAt L g (andi (shl (tidW L g) 3) 56)) 69632)
              let b1 := add32 swzOddVal rOffVal
              let insD1 : Instr := ⟨none, .int ⟨.add, .int .s 32, false, [some rD1],
                [.reg rSw, .reg rRo]⟩⟩
              let t3 := PTX.next (setReg t2 rD1 (w32 b1))
              cases half
              · -- warm, false (k = 2): pack, add.s64, add.s32, selp
                simp only [pk, show ¬ ((2 : Nat) % 2 = 1) by decide, ↓reduceIte] at hr1
                split at hr1
                · rename_i rZ rPr hselp
                  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true',
                    List.all_cons, List.all_nil, Bool.and_true] at hr1
                  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrX0, hrX1⟩, hrP'⟩, hrO⟩, hrS⟩, hlt6⟩,
                    hd1X0⟩, hrPO⟩, ⟨hfr_d1, hfr_rP, hfr_rS⟩⟩, hrSw⟩, hrRo⟩, hrD1⟩, hd1Ro⟩,
                    hrPRo⟩, hrSRo⟩, hrD1S⟩, hfixD1⟩, hlw0D1⟩, hlw1D1⟩, hoffD1⟩, hdst0D1⟩,
                    hszD1⟩, hpc6⟩, hrPr⟩, hrZ⟩, hd1Pr⟩, hrPPr⟩, hrSPr⟩, hrD1Pr⟩, hrZS⟩, hrZD1⟩,
                    hfixZ⟩, hlw0Z⟩, hlw1Z⟩, hoffZ⟩, hdst0Z⟩, hsz0Z⟩ := hr1
                  have hlt6' : xlPc 2 1 + 6 < 1907 := of_decide_eq_true hlt6
                  let insZ : Instr := ⟨none, .int ⟨.selp, .int .b 32, false, [some rZ],
                    [.imm 16, .imm 0, .reg rPr]⟩⟩
                  have htbl : checkCodeTable kernel
                      [(xlPc 2 1 + 2, insP), (xlPc 2 1 + 3, insA),
                       (xlPc 2 1 + 4, insD1), (xlPc 2 1 + 5, insZ)] :=
                    checkCodeTable_cons (s01_code hpack)
                      (checkCodeTable_cons (s01_code hadd)
                        (checkCodeTable_cons (s01_code hadd32)
                          (checkCodeTable_cons (s01_code hselp) checkCodeTable_nil)))
                  have ht0_x0 : t0.regs rX0 = some (w32 v.x0) := by
                    rw [next_regs, setReg_regs_ne hd1X0.symm, hrX0]
                    exact hat.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
                  have ht0_x1 : t0.regs rX1 = some (w32 x1) := by
                    rw [hrX1, next_regs, setReg_regs_eq]
                  have ht1_p : t1.regs rP' = some (w64 pair) := by
                    rw [hrP', next_regs, setReg_regs_eq]
                  have ht1_o : t1.regs rO = some (w64 off) := by
                    rw [next_regs, setReg_regs_ne hrPO.symm, next_regs,
                      setReg_regs_ne (by rw [hrO]; exact hfr_d1.1.1.1.2.symm), hrO]
                    exact hat.2.2.2.2.2.2.2.2.1 (.inl (by decide))
                  have ht2_sw : t2.regs rSw = some (w32 swzOddVal) := by
                    have hmem : dstRegAt 991 ∈ packetFixedRegs := by simp [packetFixedRegs]
                    rw [hrSw, next_regs, setReg_regs_ne (fun h => not_mem_of_contains_false
                        hfr_rS.1.1.1.1.1.1 (by rw [← h]; exact hmem)), next_regs,
                      setReg_regs_ne (fun h => not_mem_of_contains_false
                        hfr_rP.1.1.1.1.1.1 (by rw [← h]; exact hmem)), next_regs,
                      setReg_regs_ne (fun h => not_mem_of_contains_false
                        hfr_d1.1.1.1.1.1.1 (by rw [← h]; exact hmem))]
                    exact hat.2.2.2.2.2.1.2.2.2.2.1
                  have ht2_ro : t2.regs rRo = some (w32 rOffVal) := by
                    rw [hrRo, next_regs, setReg_regs_ne hrSRo.symm, next_regs,
                      setReg_regs_ne hrPRo.symm, next_regs, setReg_regs_ne hd1Ro.symm]
                    exact hat.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (.inr ⟨rfl, by decide⟩)
                  have ht3_pr : t3.regs rPr = some (.pred (scmpi .gt .s v.len 8)) := by
                    rw [next_regs, setReg_regs_ne hrD1Pr.symm, next_regs, setReg_regs_ne hrSPr.symm,
                      next_regs, setReg_regs_ne hrPPr.symm, next_regs, setReg_regs_ne hd1Pr.symm,
                      hrPr]
                    exact hat.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
                  let t4 := PTX.next (setReg t3 rZ (w32 (sel (scmpi .gt .s v.len 8)
                    (i32 16) (i32 0))))
                  have hexec : execPath Assumptions.all L g
                      [(xlPc 2 1 + 2, insP), (xlPc 2 1 + 3, insA),
                       (xlPc 2 1 + 4, insD1), (xlPc 2 1 + 5, insZ)] t0 = some t4 :=
                    execPath_cons_local (by simp [t0, PTX.next, setReg, hat.1, Site.pc, pk]) hat.2.1
                      rfl rfl (by omega) (execLocal_pack_b64 ht0_x0 ht0_x1)
                      (execPath_cons_local (by simp [t0, PTX.next, setReg, hat.1, Site.pc,
                          pk]) hat.2.1
                        rfl rfl (by omega) (execLocal_add_s64 ht1_p ht1_o)
                        (execPath_cons_local (by simp [t0, PTX.next, setReg, hat.1, Site.pc,
                            pk]) hat.2.1
                          rfl rfl (by omega) (execLocal_add_s32 ht2_sw ht2_ro)
                          (execPath_one_local (by simp [t0, PTX.next, setReg, hat.1, Site.pc, pk])
                            hat.2.1 rfl rfl (by omega) (execLocal_selp_b32 ht3_pr))))
                  have hwr : ∀ r, r ≠ d1 → r ≠ rP → r ≠ rS → r ≠ rD1 → r ≠ rZ →
                      t4.regs r = t.regs r := by
                    intro r h1 h2 h3 h4 h5
                    simp only [t4, t3, t2, t1, t0, next_regs, setReg_regs_ne h5, setReg_regs_ne h4,
                      setReg_regs_ne h3, setReg_regs_ne h2, setReg_regs_ne h1]
                  have hne_fix : ∀ r ∈ packetFixedRegs, t4.regs r = t.regs r := fun r hr =>
                    hwr r (fun h => not_mem_of_contains_false hfr_d1.1.1.1.1.1.1 (h ▸ hr))
                      (fun h => not_mem_of_contains_false hfr_rP.1.1.1.1.1.1 (h ▸ hr))
                      (fun h => not_mem_of_contains_false hfr_rS.1.1.1.1.1.1 (h ▸ hr))
                      (fun h => not_mem_of_contains_false hfixD1 (h ▸ hr))
                      (fun h => not_mem_of_contains_false hfixZ (h ▸ hr))
                  have hsz_prev : SzReady 2 v.len 1 t4 := by
                    refine szReady_frame hat.2.2.2.2.2.1.2.1 ?_
                    intro j hj
                    have hj0 : j = 0 := Fin.ext (by omega)
                    subst hj0
                    have h1 := List.all_eq_true.mp hfr_d1.2 0 (List.mem_finRange _)
                    have h2 := List.all_eq_true.mp hfr_rP.2 0 (List.mem_finRange _)
                    have h3 := List.all_eq_true.mp hfr_rS.2 0 (List.mem_finRange _)
                    have h4 := List.all_eq_true.mp hszD1 0 (List.mem_finRange _)
                    simp only [bne_iff_ne] at h1 h2 h3 h4
                    exact hwr _ h1.symm h2.symm h3.symm h4.symm hsz0Z.symm
                  have hsz_ext : SzReady 2 v.len 2 t4 :=
                    szReady_extend (i := 1) hsz_prev (fun _ _ => rfl)
                      (by rw [← hrZ]; exact setReg_regs_eq)
                  have hpk_next : PacketRegs p L g w { v with x1 := x1 } .warm false 2 t4 := by
                    have hpk0 := packetRegs_frame hat.2.2.2.2.2.1 hne_fix (fun j hj => by
                      simp only [Bool.false_eq_true, ↓reduceIte] at hj
                      have hj0 : j = 0 := Fin.ext (by omega)
                      subst hj0
                      have h1 := List.all_eq_true.mp hfr_d1.2 0 (List.mem_finRange _)
                      have h2 := List.all_eq_true.mp hfr_rP.2 0 (List.mem_finRange _)
                      have h3 := List.all_eq_true.mp hfr_rS.2 0 (List.mem_finRange _)
                      have h4 := List.all_eq_true.mp hszD1 0 (List.mem_finRange _)
                      simp only [bne_iff_ne] at h1 h2 h3 h4
                      exact hwr _ h1.symm h2.symm h3.symm h4.symm hsz0Z.symm)
                    exact ⟨hpk0.1, hsz_ext, hpk0.2.2⟩
                  refine PostS.lands (d' := D.mk' (.cp .warm false 1 0) { v with x1 := x1 })
                    (by simp [code, succ, he, word32]) htbl ⟨t4, hexec, ?_, .inl rfl⟩
                  refine ⟨by
                      simp only [t4, t3, t2, t1, t0, PTX.next, setReg, hat.1, Site.pc, pk]; omega,
                    hat.2.1, by simp [t4, t3, t2, t1, t0, PTX.next, setReg, hat.2.2.1, hk0],
                    by simp [t4, t3, t2, t1, t0, PTX.next, setReg]; simpa [hk0] using hat.2.2.2.1,
                    startRegs_frame hat.2.2.2.2.1
                      (fun r hr => hne_fix r (by simp [packetFixedRegs, hr])),
                    hpk_next, ?_⟩
                  obtain ⟨r1, r2, r3, r4, -, -, -, -, -⟩ := hat.2.2.2.2.2.2
                  refine ⟨(hwr _ hfr_d1.1.1.1.1.1.2.symm hfr_rP.1.1.1.1.1.2.symm
                      hfr_rS.1.1.1.1.1.2.symm hlw0D1.symm hlw0Z.symm).trans r1,
                    (hwr _ hfr_d1.1.1.1.1.2.symm hfr_rP.1.1.1.1.2.symm
                      hfr_rS.1.1.1.1.2.symm hlw1D1.symm hlw1Z.symm).trans r2,
                    fun _ => (hwr _ hfr_d1.1.1.1.2.symm hfr_rP.1.1.1.2.symm
                      hfr_rS.1.1.1.2.symm hoffD1.symm hoffZ.symm).trans (r3 (.inl (by decide))),
                    fun _ => (hwr _ hfr_d1.1.1.2.symm hfr_rP.1.1.2.symm
                      hfr_rS.1.1.2.symm hdst0D1.symm hdst0Z.symm).trans (r4 (.inl (by decide))),
                    fun _ => by
                      simp only [pk]
                      rw [← hrD1, next_regs, setReg_regs_ne hrZD1.symm, next_regs, setReg_regs_eq]
                      simp [b1, swzOddVal, rOffVal, s],
                    fun _ h01 => by rcases h01 with ⟨h0, -⟩ | ⟨-, h2⟩ <;> omega,
                    fun _ hlt2 => by omega, fun h1 => by omega,
                    fun _ => by
                      simp only [pk]
                      rw [← hrS, next_regs, setReg_regs_ne hrZS.symm, next_regs,
                        setReg_regs_ne hrD1S.symm, next_regs, setReg_regs_eq]
                      simp [pair, off]⟩
                · contradiction
              · -- warm, true (k = 3): pack, add.s64, add.s32
                simp only [pk, show (3 : Nat) % 2 = 1 by decide, ↓reduceIte, Bool.and_eq_true,
                  beq_iff_eq, bne_iff_ne, Bool.not_eq_true', List.all_cons, List.all_nil,
                  Bool.and_true] at hr1
                obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrX0, hrX1⟩, hrP'⟩, hrO⟩, hrS⟩, hlt6⟩,
                  hd1X0⟩, hrPO⟩, ⟨hfr_d1, hfr_rP, hfr_rS⟩⟩, hrSw⟩, hrRo⟩, hrD1⟩, hd1Ro⟩,
                  hrPRo⟩, hrSRo⟩, hrD1S⟩, hfixD1⟩, hlw0D1⟩, hlw1D1⟩, hoffD1⟩, hdst0D1⟩,
                  hszD1⟩, hpc5⟩ := hr1
                have hlt6' : xlPc 3 1 + 6 < 1907 := of_decide_eq_true hlt6
                have htbl : checkCodeTable kernel
                    [(xlPc 3 1 + 2, insP), (xlPc 3 1 + 3, insA), (xlPc 3 1 + 4, insD1)] :=
                  checkCodeTable_cons (s01_code hpack)
                    (checkCodeTable_cons (s01_code hadd)
                      (checkCodeTable_cons (s01_code hadd32) checkCodeTable_nil))
                have ht0_x0 : t0.regs rX0 = some (w32 v.x0) := by
                  rw [next_regs, setReg_regs_ne hd1X0.symm, hrX0]
                  exact hat.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
                have ht0_x1 : t0.regs rX1 = some (w32 x1) := by
                  rw [hrX1, next_regs, setReg_regs_eq]
                have ht1_p : t1.regs rP' = some (w64 pair) := by
                  rw [hrP', next_regs, setReg_regs_eq]
                have ht1_o : t1.regs rO = some (w64 off) := by
                  rw [next_regs, setReg_regs_ne hrPO.symm, next_regs,
                    setReg_regs_ne (by rw [hrO]; exact hfr_d1.1.1.1.2.symm), hrO]
                  exact hat.2.2.2.2.2.2.2.2.1 (.inl (by decide))
                have ht2_sw : t2.regs rSw = some (w32 swzOddVal) := by
                  have hmem : dstRegAt 1233 ∈ packetFixedRegs := by simp [packetFixedRegs]
                  rw [hrSw, next_regs, setReg_regs_ne (fun h => not_mem_of_contains_false
                      hfr_rS.1.1.1.1.1.1 (by rw [← h]; exact hmem)), next_regs,
                    setReg_regs_ne (fun h => not_mem_of_contains_false
                      hfr_rP.1.1.1.1.1.1 (by rw [← h]; exact hmem)), next_regs,
                    setReg_regs_ne (fun h => not_mem_of_contains_false
                      hfr_d1.1.1.1.1.1.1 (by rw [← h]; exact hmem))]
                  exact hat.2.2.2.2.2.1.2.2.2.2.2.2.1
                have ht2_ro : t2.regs rRo = some (w32 rOffVal) := by
                  rw [hrRo, next_regs, setReg_regs_ne hrSRo.symm, next_regs,
                    setReg_regs_ne hrPRo.symm, next_regs, setReg_regs_ne hd1Ro.symm]
                  exact hat.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (.inr ⟨rfl, by decide⟩)
                have hexec : execPath Assumptions.all L g
                    [(xlPc 3 1 + 2, insP), (xlPc 3 1 + 3, insA), (xlPc 3 1 + 4, insD1)] t0 =
                    some t3 :=
                  execPath_cons_local (by simp [t0, PTX.next, setReg, hat.1, Site.pc, pk]) hat.2.1
                    rfl rfl (by omega) (execLocal_pack_b64 ht0_x0 ht0_x1)
                    (execPath_cons_local (by simp [t0, PTX.next, setReg, hat.1, Site.pc,
                        pk]) hat.2.1
                      rfl rfl (by omega) (execLocal_add_s64 ht1_p ht1_o)
                      (execPath_one_local (by simp [t0, PTX.next, setReg, hat.1, Site.pc,
                          pk]) hat.2.1
                        rfl rfl (by omega) (execLocal_add_s32 ht2_sw ht2_ro)))
                have hwr : ∀ r, r ≠ d1 → r ≠ rP → r ≠ rS → r ≠ rD1 → t3.regs r = t.regs r := by
                  intro r h1 h2 h3 h4
                  simp only [t3, t2, t1, t0, next_regs, setReg_regs_ne h4, setReg_regs_ne h3,
                    setReg_regs_ne h2, setReg_regs_ne h1]
                have hne_fix : ∀ r ∈ packetFixedRegs, t3.regs r = t.regs r := fun r hr =>
                  hwr r (fun h => not_mem_of_contains_false hfr_d1.1.1.1.1.1.1 (h ▸ hr))
                    (fun h => not_mem_of_contains_false hfr_rP.1.1.1.1.1.1 (h ▸ hr))
                    (fun h => not_mem_of_contains_false hfr_rS.1.1.1.1.1.1 (h ▸ hr))
                    (fun h => not_mem_of_contains_false hfixD1 (h ▸ hr))
                have hne_sz : ∀ j : Fin 16, j.val < 16 →
                    t3.regs (cpAsyncSzAt (cpPc 2 j)) = t.regs (cpAsyncSzAt (cpPc 2 j)) := by
                  intro j _
                  have h1 := List.all_eq_true.mp hfr_d1.2 j (List.mem_finRange _)
                  have h2 := List.all_eq_true.mp hfr_rP.2 j (List.mem_finRange _)
                  have h3 := List.all_eq_true.mp hfr_rS.2 j (List.mem_finRange _)
                  have h4 := List.all_eq_true.mp hszD1 j (List.mem_finRange _)
                  simp only [bne_iff_ne] at h1 h2 h3 h4
                  exact hwr _ h1.symm h2.symm h3.symm h4.symm
                refine PostS.lands (d' := D.mk' (.cp .warm true 1 0) { v with x1 := x1 })
                  (by simp [code, succ, he, word32]) htbl ⟨t3, hexec, ?_, .inl rfl⟩
                refine ⟨by simp only [t3, t2, t1, t0, PTX.next, setReg, hat.1, Site.pc, pk]; omega,
                  hat.2.1, by simp [t3, t2, t1, t0, PTX.next, setReg, hat.2.2.1, hk0],
                  by simp [t3, t2, t1, t0, PTX.next, setReg]; simpa [hk0] using hat.2.2.2.1,
                  startRegs_frame hat.2.2.2.2.1
                    (fun r hr => hne_fix r (by simp [packetFixedRegs, hr])),
                  packetRegs_frame hat.2.2.2.2.2.1 hne_fix hne_sz, ?_⟩
                obtain ⟨r1, r2, r3, r4, -, -, -, -, -⟩ := hat.2.2.2.2.2.2
                refine ⟨(hwr _ hfr_d1.1.1.1.1.1.2.symm hfr_rP.1.1.1.1.1.2.symm
                    hfr_rS.1.1.1.1.1.2.symm hlw0D1.symm).trans r1,
                  (hwr _ hfr_d1.1.1.1.1.2.symm hfr_rP.1.1.1.1.2.symm
                    hfr_rS.1.1.1.1.2.symm hlw1D1.symm).trans r2,
                  fun _ => (hwr _ hfr_d1.1.1.1.2.symm hfr_rP.1.1.1.2.symm
                    hfr_rS.1.1.1.2.symm hoffD1.symm).trans (r3 (.inl (by decide))),
                  fun _ => (hwr _ hfr_d1.1.1.2.symm hfr_rP.1.1.2.symm
                    hfr_rS.1.1.2.symm hdst0D1.symm).trans (r4 (.inl (by decide))),
                  fun _ => by simp only [pk]; rw [← hrD1, next_regs, setReg_regs_eq]; simp [b1,
                      swzOddVal, rOffVal, s],
                  fun _ h01 => by rcases h01 with ⟨h0, -⟩ | ⟨-, h2⟩ <;> omega,
                  fun hnh _ => (hnh rfl).elim, fun h1 => by omega,
                  fun _ => by
                    simp only [pk]; rw [← hrS, next_regs, setReg_regs_ne hrD1S.symm, next_regs,
                        setReg_regs_eq]; simp [pair, off]⟩
            · contradiction
          · -- steady (k = 4, 5): pack, add.s64, add.s32, [selp]
            have hge2k : ¬ (pk .steady half < 2) := by cases half <;> decide
            simp only [hge2k, ↓reduceIte] at hr1
            split at hr1
            · rename_i rD1 rSw rRo hadd32
              let s := if half then nslot v.slot else v.slot
              let rOffVal := shl s 15
              let swzOddVal := swz (addi (rowsAt L g (andi (shl (tidW L g) 3) 56)) 69632)
              let b1 := add32 swzOddVal rOffVal
              let insD1 : Instr := ⟨none, .int ⟨.add, .int .s 32, false, [some rD1],
                [.reg rSw, .reg rRo]⟩⟩
              let t3 := PTX.next (setReg t2 rD1 (w32 b1))
              cases half
              · -- steady, false (k = 4): pack, add.s64, add.s32, selp
                simp only [pk, show ¬ ((4 : Nat) % 2 = 1) by decide, ↓reduceIte] at hr1
                split at hr1
                · rename_i rZ rPr hselp
                  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true',
                    List.all_cons, List.all_nil, Bool.and_true] at hr1
                  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrX0, hrX1⟩, hrP'⟩, hrO⟩, hrS⟩, hlt6⟩,
                    hd1X0⟩, hrPO⟩, ⟨hfr_d1, hfr_rP, hfr_rS⟩⟩, hrSw⟩, hrRo⟩, hrD1⟩, hd1Ro⟩,
                    hrPRo⟩, hrSRo⟩, hrD1S⟩, hfixD1⟩, hlw0D1⟩, hlw1D1⟩, hoffD1⟩, hdst0D1⟩,
                    hszD1⟩, hpc6⟩, hrPr⟩, hrZ⟩, hd1Pr⟩, hrPPr⟩, hrSPr⟩, hrD1Pr⟩, hrZS⟩, hrZD1⟩,
                    hfixZ⟩, hlw0Z⟩, hlw1Z⟩, hoffZ⟩, hdst0Z⟩, hsz0Z⟩ := hr1
                  have hlt6' : xlPc 4 1 + 6 < 1907 := of_decide_eq_true hlt6
                  let insZ : Instr := ⟨none, .int ⟨.selp, .int .b 32, false, [some rZ],
                    [.imm 16, .imm 0, .reg rPr]⟩⟩
                  have htbl : checkCodeTable kernel
                      [(xlPc 4 1 + 2, insP), (xlPc 4 1 + 3, insA),
                       (xlPc 4 1 + 4, insD1), (xlPc 4 1 + 5, insZ)] :=
                    checkCodeTable_cons (s01_code hpack)
                      (checkCodeTable_cons (s01_code hadd)
                        (checkCodeTable_cons (s01_code hadd32)
                          (checkCodeTable_cons (s01_code hselp) checkCodeTable_nil)))
                  have ht0_x0 : t0.regs rX0 = some (w32 v.x0) := by
                    rw [next_regs, setReg_regs_ne hd1X0.symm, hrX0]
                    exact hat.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
                  have ht0_x1 : t0.regs rX1 = some (w32 x1) := by
                    rw [hrX1, next_regs, setReg_regs_eq]
                  have ht1_p : t1.regs rP' = some (w64 pair) := by
                    rw [hrP', next_regs, setReg_regs_eq]
                  have ht1_o : t1.regs rO = some (w64 off) := by
                    rw [next_regs, setReg_regs_ne hrPO.symm, next_regs,
                      setReg_regs_ne (by rw [hrO]; exact hfr_d1.1.1.1.2.symm), hrO]
                    exact hat.2.2.2.2.2.2.2.2.1 (.inl (by decide))
                  have ht2_sw : t2.regs rSw = some (w32 swzOddVal) := by
                    have hmem : dstRegAt 1459 ∈ packetFixedRegs := by simp [packetFixedRegs]
                    rw [hrSw, next_regs, setReg_regs_ne (fun h => not_mem_of_contains_false
                        hfr_rS.1.1.1.1.1.1 (by rw [← h]; exact hmem)), next_regs,
                      setReg_regs_ne (fun h => not_mem_of_contains_false
                        hfr_rP.1.1.1.1.1.1 (by rw [← h]; exact hmem)), next_regs,
                      setReg_regs_ne (fun h => not_mem_of_contains_false
                        hfr_d1.1.1.1.1.1.1 (by rw [← h]; exact hmem))]
                    exact hat.2.2.2.2.2.1.2.2.2.2.2.1
                  have ht2_ro : t2.regs rRo = some (w32 rOffVal) := by
                    rw [hrRo, next_regs, setReg_regs_ne hrSRo.symm, next_regs,
                      setReg_regs_ne hrPRo.symm, next_regs, setReg_regs_ne hd1Ro.symm]
                    exact hat.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (.inr ⟨rfl, by decide⟩)
                  have ht3_pr : t3.regs rPr = some (.pred (scmpi .gt .s v.len 8)) := by
                    rw [next_regs, setReg_regs_ne hrD1Pr.symm, next_regs, setReg_regs_ne hrSPr.symm,
                      next_regs, setReg_regs_ne hrPPr.symm, next_regs, setReg_regs_ne hd1Pr.symm,
                      hrPr]
                    exact hat.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
                  let t4 := PTX.next (setReg t3 rZ (w32 (sel (scmpi .gt .s v.len 8)
                    (i32 16) (i32 0))))
                  have hexec : execPath Assumptions.all L g
                      [(xlPc 4 1 + 2, insP), (xlPc 4 1 + 3, insA),
                       (xlPc 4 1 + 4, insD1), (xlPc 4 1 + 5, insZ)] t0 = some t4 :=
                    execPath_cons_local (by simp [t0, PTX.next, setReg, hat.1, Site.pc, pk]) hat.2.1
                      rfl rfl (by omega) (execLocal_pack_b64 ht0_x0 ht0_x1)
                      (execPath_cons_local (by simp [t0, PTX.next, setReg, hat.1, Site.pc,
                          pk]) hat.2.1
                        rfl rfl (by omega) (execLocal_add_s64 ht1_p ht1_o)
                        (execPath_cons_local (by simp [t0, PTX.next, setReg, hat.1, Site.pc,
                            pk]) hat.2.1
                          rfl rfl (by omega) (execLocal_add_s32 ht2_sw ht2_ro)
                          (execPath_one_local (by simp [t0, PTX.next, setReg, hat.1, Site.pc, pk])
                            hat.2.1 rfl rfl (by omega) (execLocal_selp_b32 ht3_pr))))
                  have hwr : ∀ r, r ≠ d1 → r ≠ rP → r ≠ rS → r ≠ rD1 → r ≠ rZ →
                      t4.regs r = t.regs r := by
                    intro r h1 h2 h3 h4 h5
                    simp only [t4, t3, t2, t1, t0, next_regs, setReg_regs_ne h5, setReg_regs_ne h4,
                      setReg_regs_ne h3, setReg_regs_ne h2, setReg_regs_ne h1]
                  have hne_fix : ∀ r ∈ packetFixedRegs, t4.regs r = t.regs r := fun r hr =>
                    hwr r (fun h => not_mem_of_contains_false hfr_d1.1.1.1.1.1.1 (h ▸ hr))
                      (fun h => not_mem_of_contains_false hfr_rP.1.1.1.1.1.1 (h ▸ hr))
                      (fun h => not_mem_of_contains_false hfr_rS.1.1.1.1.1.1 (h ▸ hr))
                      (fun h => not_mem_of_contains_false hfixD1 (h ▸ hr))
                      (fun h => not_mem_of_contains_false hfixZ (h ▸ hr))
                  have hsz_prev : SzReady 4 v.len 1 t4 := by
                    refine szReady_frame hat.2.2.2.2.2.1.2.1 ?_
                    intro j hj
                    have hj0 : j = 0 := Fin.ext (by omega)
                    subst hj0
                    have h1 := List.all_eq_true.mp hfr_d1.2 0 (List.mem_finRange _)
                    have h2 := List.all_eq_true.mp hfr_rP.2 0 (List.mem_finRange _)
                    have h3 := List.all_eq_true.mp hfr_rS.2 0 (List.mem_finRange _)
                    have h4 := List.all_eq_true.mp hszD1 0 (List.mem_finRange _)
                    simp only [bne_iff_ne] at h1 h2 h3 h4
                    exact hwr _ h1.symm h2.symm h3.symm h4.symm hsz0Z.symm
                  have hsz_ext : SzReady 4 v.len 2 t4 :=
                    szReady_extend (i := 1) hsz_prev (fun _ _ => rfl)
                      (by rw [← hrZ]; exact setReg_regs_eq)
                  have hpk_next : PacketRegs p L g w { v with x1 := x1 } .steady false 2 t4 := by
                    have hpk0 := packetRegs_frame hat.2.2.2.2.2.1 hne_fix (fun j hj => by
                      simp only [Bool.false_eq_true, ↓reduceIte] at hj
                      have hj0 : j = 0 := Fin.ext (by omega)
                      subst hj0
                      have h1 := List.all_eq_true.mp hfr_d1.2 0 (List.mem_finRange _)
                      have h2 := List.all_eq_true.mp hfr_rP.2 0 (List.mem_finRange _)
                      have h3 := List.all_eq_true.mp hfr_rS.2 0 (List.mem_finRange _)
                      have h4 := List.all_eq_true.mp hszD1 0 (List.mem_finRange _)
                      simp only [bne_iff_ne] at h1 h2 h3 h4
                      exact hwr _ h1.symm h2.symm h3.symm h4.symm hsz0Z.symm)
                    exact ⟨hpk0.1, hsz_ext, hpk0.2.2⟩
                  refine PostS.lands (d' := D.mk' (.cp .steady false 1 0) { v with x1 := x1 })
                    (by simp [code, succ, he, word32]) htbl ⟨t4, hexec, ?_, .inl rfl⟩
                  refine ⟨by
                      simp only [t4, t3, t2, t1, t0, PTX.next, setReg, hat.1, Site.pc, pk]; omega,
                    hat.2.1, by simp [t4, t3, t2, t1, t0, PTX.next, setReg, hat.2.2.1, hk0],
                    by simp [t4, t3, t2, t1, t0, PTX.next, setReg]; simpa [hk0] using hat.2.2.2.1,
                    startRegs_frame hat.2.2.2.2.1
                      (fun r hr => hne_fix r (by simp [packetFixedRegs, hr])),
                    hpk_next, ?_⟩
                  obtain ⟨r1, r2, r3, r4, -, -, -, -, -⟩ := hat.2.2.2.2.2.2
                  refine ⟨(hwr _ hfr_d1.1.1.1.1.1.2.symm hfr_rP.1.1.1.1.1.2.symm
                      hfr_rS.1.1.1.1.1.2.symm hlw0D1.symm hlw0Z.symm).trans r1,
                    (hwr _ hfr_d1.1.1.1.1.2.symm hfr_rP.1.1.1.1.2.symm
                      hfr_rS.1.1.1.1.2.symm hlw1D1.symm hlw1Z.symm).trans r2,
                    fun _ => (hwr _ hfr_d1.1.1.1.2.symm hfr_rP.1.1.1.2.symm
                      hfr_rS.1.1.1.2.symm hoffD1.symm hoffZ.symm).trans (r3 (.inl (by decide))),
                    fun _ => (hwr _ hfr_d1.1.1.2.symm hfr_rP.1.1.2.symm
                      hfr_rS.1.1.2.symm hdst0D1.symm hdst0Z.symm).trans (r4 (.inl (by decide))),
                    fun _ => by
                      simp only [pk]
                      rw [← hrD1, next_regs, setReg_regs_ne hrZD1.symm, next_regs, setReg_regs_eq],
                    fun _ h01 => by rcases h01 with ⟨h0, -⟩ | ⟨-, h2⟩ <;> omega,
                    fun _ hlt2 => by omega, fun h1 => by omega,
                    fun _ => by
                      simp only [pk]
                      rw [← hrS, next_regs, setReg_regs_ne hrZS.symm, next_regs,
                        setReg_regs_ne hrD1S.symm, next_regs, setReg_regs_eq]⟩
                · contradiction
              · -- steady, true (k = 5): pack, add.s64, add.s32
                simp only [pk, show (5 : Nat) % 2 = 1 by decide, ↓reduceIte, Bool.and_eq_true,
                  beq_iff_eq, bne_iff_ne, Bool.not_eq_true', List.all_cons, List.all_nil,
                  Bool.and_true] at hr1
                obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrX0, hrX1⟩, hrP'⟩, hrO⟩, hrS⟩, hlt6⟩,
                  hd1X0⟩, hrPO⟩, ⟨hfr_d1, hfr_rP, hfr_rS⟩⟩, hrSw⟩, hrRo⟩, hrD1⟩, hd1Ro⟩,
                  hrPRo⟩, hrSRo⟩, hrD1S⟩, hfixD1⟩, hlw0D1⟩, hlw1D1⟩, hoffD1⟩, hdst0D1⟩,
                  hszD1⟩, hpc5⟩ := hr1
                have hlt6' : xlPc 5 1 + 6 < 1907 := of_decide_eq_true hlt6
                have htbl : checkCodeTable kernel
                    [(xlPc 5 1 + 2, insP), (xlPc 5 1 + 3, insA), (xlPc 5 1 + 4, insD1)] :=
                  checkCodeTable_cons (s01_code hpack)
                    (checkCodeTable_cons (s01_code hadd)
                      (checkCodeTable_cons (s01_code hadd32) checkCodeTable_nil))
                have ht0_x0 : t0.regs rX0 = some (w32 v.x0) := by
                  rw [next_regs, setReg_regs_ne hd1X0.symm, hrX0]
                  exact hat.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
                have ht0_x1 : t0.regs rX1 = some (w32 x1) := by
                  rw [hrX1, next_regs, setReg_regs_eq]
                have ht1_p : t1.regs rP' = some (w64 pair) := by
                  rw [hrP', next_regs, setReg_regs_eq]
                have ht1_o : t1.regs rO = some (w64 off) := by
                  rw [next_regs, setReg_regs_ne hrPO.symm, next_regs,
                    setReg_regs_ne (by rw [hrO]; exact hfr_d1.1.1.1.2.symm), hrO]
                  exact hat.2.2.2.2.2.2.2.2.1 (.inl (by decide))
                have ht2_sw : t2.regs rSw = some (w32 swzOddVal) := by
                  have hmem : dstRegAt 1459 ∈ packetFixedRegs := by simp [packetFixedRegs]
                  rw [hrSw, next_regs, setReg_regs_ne (fun h => not_mem_of_contains_false
                      hfr_rS.1.1.1.1.1.1 (by rw [← h]; exact hmem)), next_regs,
                    setReg_regs_ne (fun h => not_mem_of_contains_false
                      hfr_rP.1.1.1.1.1.1 (by rw [← h]; exact hmem)), next_regs,
                    setReg_regs_ne (fun h => not_mem_of_contains_false
                      hfr_d1.1.1.1.1.1.1 (by rw [← h]; exact hmem))]
                  exact hat.2.2.2.2.2.1.2.2.2.2.2.2.1
                have ht2_ro : t2.regs rRo = some (w32 rOffVal) := by
                  rw [hrRo, next_regs, setReg_regs_ne hrSRo.symm, next_regs,
                    setReg_regs_ne hrPRo.symm, next_regs, setReg_regs_ne hd1Ro.symm]
                  exact hat.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (.inr ⟨rfl, by decide⟩)
                have hexec : execPath Assumptions.all L g
                    [(xlPc 5 1 + 2, insP), (xlPc 5 1 + 3, insA), (xlPc 5 1 + 4, insD1)] t0 =
                    some t3 :=
                  execPath_cons_local (by simp [t0, PTX.next, setReg, hat.1, Site.pc, pk]) hat.2.1
                    rfl rfl (by omega) (execLocal_pack_b64 ht0_x0 ht0_x1)
                    (execPath_cons_local (by simp [t0, PTX.next, setReg, hat.1, Site.pc,
                        pk]) hat.2.1
                      rfl rfl (by omega) (execLocal_add_s64 ht1_p ht1_o)
                      (execPath_one_local (by simp [t0, PTX.next, setReg, hat.1, Site.pc,
                          pk]) hat.2.1
                        rfl rfl (by omega) (execLocal_add_s32 ht2_sw ht2_ro)))
                have hwr : ∀ r, r ≠ d1 → r ≠ rP → r ≠ rS → r ≠ rD1 → t3.regs r = t.regs r := by
                  intro r h1 h2 h3 h4
                  simp only [t3, t2, t1, t0, next_regs, setReg_regs_ne h4, setReg_regs_ne h3,
                    setReg_regs_ne h2, setReg_regs_ne h1]
                have hne_fix : ∀ r ∈ packetFixedRegs, t3.regs r = t.regs r := fun r hr =>
                  hwr r (fun h => not_mem_of_contains_false hfr_d1.1.1.1.1.1.1 (h ▸ hr))
                    (fun h => not_mem_of_contains_false hfr_rP.1.1.1.1.1.1 (h ▸ hr))
                    (fun h => not_mem_of_contains_false hfr_rS.1.1.1.1.1.1 (h ▸ hr))
                    (fun h => not_mem_of_contains_false hfixD1 (h ▸ hr))
                have hne_sz : ∀ j : Fin 16, j.val < 16 →
                    t3.regs (cpAsyncSzAt (cpPc 4 j)) = t.regs (cpAsyncSzAt (cpPc 4 j)) := by
                  intro j _
                  have h1 := List.all_eq_true.mp hfr_d1.2 j (List.mem_finRange _)
                  have h2 := List.all_eq_true.mp hfr_rP.2 j (List.mem_finRange _)
                  have h3 := List.all_eq_true.mp hfr_rS.2 j (List.mem_finRange _)
                  have h4 := List.all_eq_true.mp hszD1 j (List.mem_finRange _)
                  simp only [bne_iff_ne] at h1 h2 h3 h4
                  exact hwr _ h1.symm h2.symm h3.symm h4.symm
                refine PostS.lands (d' := D.mk' (.cp .steady true 1 0) { v with x1 := x1 })
                  (by simp [code, succ, he, word32]) htbl ⟨t3, hexec, ?_, .inl rfl⟩
                refine ⟨by simp only [t3, t2, t1, t0, PTX.next, setReg, hat.1, Site.pc, pk]; omega,
                  hat.2.1, by simp [t3, t2, t1, t0, PTX.next, setReg, hat.2.2.1, hk0],
                  by simp [t3, t2, t1, t0, PTX.next, setReg]; simpa [hk0] using hat.2.2.2.1,
                  startRegs_frame hat.2.2.2.2.1
                    (fun r hr => hne_fix r (by simp [packetFixedRegs, hr])),
                  packetRegs_frame hat.2.2.2.2.2.1 hne_fix hne_sz, ?_⟩
                obtain ⟨r1, r2, r3, r4, -, -, -, -, -⟩ := hat.2.2.2.2.2.2
                refine ⟨(hwr _ hfr_d1.1.1.1.1.1.2.symm hfr_rP.1.1.1.1.1.2.symm
                    hfr_rS.1.1.1.1.1.2.symm hlw0D1.symm).trans r1,
                  (hwr _ hfr_d1.1.1.1.1.2.symm hfr_rP.1.1.1.1.2.symm
                    hfr_rS.1.1.1.1.2.symm hlw1D1.symm).trans r2,
                  fun _ => (hwr _ hfr_d1.1.1.1.2.symm hfr_rP.1.1.1.2.symm
                    hfr_rS.1.1.1.2.symm hoffD1.symm).trans (r3 (.inl (by decide))),
                  fun _ => (hwr _ hfr_d1.1.1.2.symm hfr_rP.1.1.2.symm
                    hfr_rS.1.1.2.symm hdst0D1.symm).trans (r4 (.inl (by decide))),
                  fun _ => by simp only [pk]; rw [← hrD1, next_regs, setReg_regs_eq]; simp [b1,
                      swzOddVal, rOffVal, s],
                  fun _ h01 => by rcases h01 with ⟨h0, -⟩ | ⟨-, h2⟩ <;> omega,
                  fun hnh _ => (hnh rfl).elim, fun h1 => by omega,
                  fun _ => by
                    simp only [pk]; rw [← hrS, next_regs, setReg_regs_ne hrD1S.symm, next_regs,
                        setReg_regs_eq]; simp [pair, off]⟩
            · contradiction
        · exact PostS.stop (by simp [code, succ, he, word32, hbw])
      | _ => exact PostS.stop (by simp [code, succ, he, word32])
    · contradiction
  · contradiction

private theorem row0_regs_eq :
    dstRegAt 544 = 1855 ∧ dstRegAt 545 = 1856 ∧ dstRegAt 359 = 1082 ∧ srcRegAt 549 2 = 124 ∧
    srcRegAt 556 1 = 7547 ∧ cpAsyncSrcAt 550 = 7548 ∧ cpAsyncSzAt 550 = 1098 ∧
    cpAsyncDstAt 550 = 1083 ∧ dstRegAt 366 = 1083 ∧
    dstRegAt 805 = 1929 ∧ dstRegAt 806 = 1930 ∧ srcRegAt 815 1 = 7611 ∧ cpAsyncSrcAt 810 = 7612 ∧
    cpAsyncDstAt 810 = 1083 ∧
    dstRegAt 1004 = 2000 ∧ dstRegAt 1005 = 2001 ∧ dstRegAt 926 = 1119 ∧ dstRegAt 371 = 7179 ∧
    dstRegAt 995 = 1992 ∧ srcRegAt 1011 2 = 169 ∧ srcRegAt 1018 1 = 7666 ∧
    cpAsyncSrcAt 1012 = 7667 ∧ srcRegAt 1019 1 = 2002 ∧ cpAsyncDstAt 1012 = 2003 ∧
    cpAsyncSzAt 1012 = 1123 ∧
    dstRegAt 1239 = 2079 ∧ dstRegAt 1240 = 2080 ∧ dstRegAt 1227 = 2066 ∧ dstRegAt 1140 = 1139 ∧
    dstRegAt 1237 = 2076 ∧ srcRegAt 1252 1 = 7721 ∧ cpAsyncSrcAt 1247 = 7722 ∧
    srcRegAt 1253 1 = 2081 ∧ cpAsyncDstAt 1247 = 2082 ∧
    dstRegAt 1470 = 2158 ∧ dstRegAt 1471 = 2159 ∧ dstRegAt 1395 = 7781 ∧ dstRegAt 1463 = 1153 ∧
    srcRegAt 1476 2 = 212 ∧ srcRegAt 1483 1 = 7781 ∧ cpAsyncSrcAt 1477 = 7782 ∧
    srcRegAt 1484 1 = 2160 ∧ cpAsyncDstAt 1477 = 2161 ∧ cpAsyncSzAt 1477 = 1154 ∧
    dstRegAt 1633 = 2200 ∧ dstRegAt 1634 = 2201 ∧ dstRegAt 1389 = 1147 ∧ dstRegAt 1605 = 1170 ∧
    srcRegAt 1645 1 = 7825 ∧ cpAsyncSrcAt 1640 = 7826 ∧ srcRegAt 1646 1 = 2202 ∧
    cpAsyncDstAt 1640 = 2203 := by
  decide +kernel

private theorem row0_shfl_step {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {per : Per} {half : Bool} {v : V} {k : Fin 2}
    (hpost : ∀ t e (x1 : BitVec 64) (ok : Bool),
      (code p L g w).AtD ⟨.xh per half 0, v, k⟩ t →
      (code p L g w).inv ⟨.xh per half 0, v, k⟩ →
      k = 0 →
      e = ⟨(Site.xh per half 0).pc, .shfl .idx (w32 v.l1) 0 6175 (w32 x1) ok⟩ →
      PostS (code p L g w) ⟨.xh per half 0, v, k⟩ e
        (PTX.next (setReg t (dstRegAt (xlPc (pk per half) 0 + 1)) (w32 x1)))) :
    SAt (code p L g w) ⟨.xh per half 0, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hok := fin2_all xl_xh_chk (pkFin per half) 0
  dsimp only at hok
  split at hok
  · rename_i _ _ _ _ _ _ _ d1 s1 lane1 hl _ hx1
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨hm, -⟩, hl1⟩ := hok
    have hck : kernel.code[(Site.xh per half 0).pc]? = some ⟨none, .warp ⟨.shfl .idx,
        some (.int .b 32), [some d1], [.reg s1, .imm lane1, .imm 6175], some (.imm (-1))⟩⟩ :=
      s01_code hx1
    have hd1 : dstRegAt (xlPc (pk per half) 0 + 1) = d1 := by
      unfold dstRegAt; rw [show kernel.code[xlPc (pk per half) 0 + 1]? = _ from hck]
    have hs1 : dst1RegAt (lwPc (pk per half) 0) = s1 := by
      unfold dst1RegAt
      rw [show kernel.code[lwPc (pk per half) 0]? = _ from s01_code hl]
      simp [hm]
    refine sAt_of_post (hcode := hck) rfl rfl fun {t e u} hat hinv hf => ?_
    have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
    have hreg_s1 : t.regs s1 = some (w32 v.l1) := by rw [← hs1]; exact hat.2.2.2.2.2.2.2.1
    have hlane : readBits L g t 32 (.imm lane1) = .ok (BitVec.ofNat 64 0) := by
      have hl1' : lane1 = 0 := by omega
      rw [hl1']; pcc_close [readBits, truncBits, pure, Except.pure]
    have ha : readValue L g t 32 (.reg s1) = .ok (w32 v.l1) := by
      simp [readValue, readReg, hreg_s1, pure, Except.pure]
    have hmask : readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := by
      pcc_close [readBits, truncBits, pure, Except.pure]
    obtain ⟨recv, ok, he, hu⟩ :=
      site_shfl_idx (p := none) hck hck hmask (by decide) hb32 ha rfl hlane
        (readBits_imm (n := 6175) (by decide)) hf
    obtain rfl := Option.some.inj hu
    cases recv with
    | bits bw x1 =>
      by_cases hbw : bw = 32
      · subst hbw; rw [← hd1]
        exact hpost t e x1 ok hat hinv hk0 he
      · exact PostS.stop (by simp [code, succ, he, word32, hbw])
    | _ => exact PostS.stop (by simp [code, succ, he, word32])
  · contradiction

private theorem execPath_selp_b32 {L : Launch} {g pc d pr : Nat} {t : TState} {c : Bool}
    (hpc : t.pc = pc) (hft : t.fault = none) (hc : t.regs pr = some (.pred c)) :
    execPath [] L g [(pc, ⟨none, .int ⟨.selp, .int .b 32, false, [some d],
      [.imm 16, .imm 0, .reg pr]⟩⟩)] t =
    some (PTX.next (setReg t d (w32 (sel c (i32 16) (i32 0))))) := by
  have hloc : execLocal L g t (.int ⟨.selp, .int .b 32, false, [some d],
      [.imm 16, .imm 0, .reg pr]⟩) =
      .ok (PTX.next (setReg t d (w32 (sel c (i32 16) (i32 0))))) := execLocal_selp_b32 hc
  have hr : (Op.int ⟨.selp, .int .b 32, false, [some d], [.imm 16, .imm 0, .reg pr]⟩).isLocal =
      true := rfl
  simp only [execPath, hpc, ↓reduceIte, execInstr, hft, guardHolds, pure, Except.pure,
    hr, execLocalA, execLocalRule, List.findSome?, hloc, Option.bind]

private theorem stepAt_xh_row0_0 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.xh .prime false 0, v, k⟩ := by
  refine row0_shfl_step hp fun t e x1 ok hat _ hk0 he => ?_
  have h544 := row0_regs_eq.1; have h545 := row0_regs_eq.2.1; have h359 := row0_regs_eq.2.2.1
  have h549 := row0_regs_eq.2.2.2.1; have h556 := row0_regs_eq.2.2.2.2.1
  have h550s := row0_regs_eq.2.2.2.2.2.1; have h550z := row0_regs_eq.2.2.2.2.2.2.1
  have h550d := row0_regs_eq.2.2.2.2.2.2.2.1; have h366 := row0_regs_eq.2.2.2.2.2.2.2.2.1
  have hpc : t.pc = 545 := by simpa [Site.pc, xlPc, pk] using hat.1
  have hft : t.fault = none := hat.2.1
  have hsub : t.sub = 0 := by simpa [hk0] using hat.2.2.1
  have hacc : t.acc = [] := by simpa [hk0, accOf] using hat.2.2.2.1
  have h_x0 : t.regs 1855 = some (w32 v.x0) := by
    rw [← h544]; exact hat.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
  have h_1082 : t.regs 1082 = some (w32 (andi (shl (tidW L g) 3) 56)) := by
    rw [← h359]; exact hat.2.2.2.2.2.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h_124 : t.regs 124 = some (.pred (scmpi .gt .s (lenPrime L g v) 0)) := by
    rw [← h549]; exact hat.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
  rw [show dstRegAt (xlPc (pk .prime false) 0 + 1) = 1856 from h545]
  refine PostS.lands (d' := D.mk' (.cp .prime false 0 0) { v with x1 := x1 })
    (by simp [code, succ, he, word32]) Paths1.path_entry_106_ok ?_
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only at hpc hft hsub hacc h_x0 h_1082 h_124; subst hpc hft hsub hacc
  apply Exists.intro; constructor
  · simp only [PTX.next, setReg]; dsimp only [Paths1.path_entry_106]
    pcc_loader [Function.update, h_x0, h_1082]
    exact execPath_selp_b32 rfl rfl (by simp [Function.update]; exact h_124)
  · refine ⟨⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩, .inl rfl⟩
    · have hdisj : ([1856, 7546, 7547, 7548, 1098] : List Nat).all
          (fun r => !packetFixedRegs.contains r) = true := by decide +kernel
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
          Bool.not_eq_true'] at hdisj
      obtain ⟨hd0, hd1, hd2, hd3, hd4⟩ := hdisj
      exact startRegs_frame hat.2.2.2.2.1 fun r hr => by
        have hm : r ∈ packetFixedRegs := by simp [packetFixedRegs, hr]
        simp only [PTX.next, setReg, Function.update,
          show r ≠ 1856 from fun h => not_mem_of_contains_false hd0 (h ▸ hm),
          show r ≠ 7546 from fun h => not_mem_of_contains_false hd1 (h ▸ hm),
          show r ≠ 7547 from fun h => not_mem_of_contains_false hd2 (h ▸ hm),
          show r ≠ 7548 from fun h => not_mem_of_contains_false hd3 (h ▸ hm),
          show r ≠ 1098 from fun h => not_mem_of_contains_false hd4 (h ▸ hm), ↓reduceDIte]
    · have hdisj : ([1856, 7546, 7547, 7548, 1098] : List Nat).all
          (fun r => !packetFixedRegs.contains r) = true := by decide +kernel
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
          Bool.not_eq_true'] at hdisj
      obtain ⟨hd0, hd1, hd2, hd3, hd4⟩ := hdisj
      refine ⟨(packetRegs_frame hat.2.2.2.2.2.1 (fun r hr => by
          simp only [PTX.next, setReg, Function.update,
            show r ≠ 1856 from fun h => not_mem_of_contains_false hd0 (h ▸ hr),
            show r ≠ 7546 from fun h => not_mem_of_contains_false hd1 (h ▸ hr),
            show r ≠ 7547 from fun h => not_mem_of_contains_false hd2 (h ▸ hr),
            show r ≠ 7548 from fun h => not_mem_of_contains_false hd3 (h ▸ hr),
            show r ≠ 1098 from fun h => not_mem_of_contains_false hd4 (h ▸ hr),
            ↓reduceDIte]) (fun _ hj => by simp at hj)).1,
        szReady_extend (i := 0) (fun _ hj => by omega) (fun _ _ => rfl)
        (by simp only [pk, Bool.false_eq_true, ↓reduceIte]
            rw [show cpAsyncSzAt (cpPc 0 0) = 1098 from h550z]
            simp [PTX.next, setReg, Function.update]),
        (packetRegs_frame hat.2.2.2.2.2.1 (fun r hr => by
          simp only [PTX.next, setReg, Function.update,
            show r ≠ 1856 from fun h => not_mem_of_contains_false hd0 (h ▸ hr),
            show r ≠ 7546 from fun h => not_mem_of_contains_false hd1 (h ▸ hr),
            show r ≠ 7547 from fun h => not_mem_of_contains_false hd2 (h ▸ hr),
            show r ≠ 7548 from fun h => not_mem_of_contains_false hd3 (h ▸ hr),
            show r ≠ 1098 from fun h => not_mem_of_contains_false hd4 (h ▸ hr),
            ↓reduceDIte]) (fun _ hj => by simp at hj)).2.2⟩
    · have hdisj : ([1856, 7546, 7547, 7548, 1098] : List Nat).all (fun r =>
          r != dstRegAt (lwPc 0 0) && r != dst1RegAt (lwPc 0 0) &&
          r != dstRegAt 366) = true := by decide +kernel
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, bne_iff_ne] at hdisj
      obtain ⟨hd0, hd1, hd2, hd3, hd4⟩ := hdisj
      obtain ⟨r1, r2, -, -, -, -, -, -, -⟩ := hat.2.2.2.2.2.2
      refine ⟨by
          dsimp only [pk]; simp only [show (⟨(0 : Fin 16).val / 8, by decide⟩ : Fin 2) = 0 from rfl]
          simp only [PTX.next, setReg, Function.update, hd0.1.1.symm, hd1.1.1.symm, hd2.1.1.symm,
            hd3.1.1.symm, hd4.1.1.symm, ↓reduceDIte]; exact r1,
        by
          dsimp only [pk]; simp only [show (⟨(0 : Fin 16).val / 8, by decide⟩ : Fin 2) = 0 from rfl]
          simp only [PTX.next, setReg, Function.update, hd0.1.2.symm, hd1.1.2.symm, hd2.1.2.symm,
            hd3.1.2.symm, hd4.1.2.symm, ↓reduceDIte]; exact r2,
        fun _ => by
          rw [show srcRegAt (xlPc (pk .prime false) 1 + 3) 1 = 7547 from h556]
          simp only [PTX.next, setReg, Function.update, wideU2, mulWide, w64]; rfl,
        fun _ => by
          rw [show cpAsyncDstAt (cpPc (pk .prime false) 0) = 1083 from h550d, ← h366]
          simp only [PTX.next, setReg, Function.update, hd0.2.symm, hd1.2.symm, hd2.2.symm,
            hd3.2.symm, hd4.2.symm, ↓reduceDIte]
          exact hat.2.2.2.2.2.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        fun h => by omega, fun hnp _ => (hnp rfl).elim,
        fun _ hlt2 => by omega, fun h1 => by omega,
        fun _ => by
          rw [show cpAsyncSrcAt (cpPc (pk .prime false) 0) = 7548 from h550s]
          simp only [PTX.next, setReg, Function.update, wideU2, mulWide, add64, w64]; rfl⟩

private theorem stepAt_xh_row0_1 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.xh .prime true 0, v, k⟩ := by
  refine row0_shfl_step hp fun t e x1 ok hat _ hk0 he => ?_
  have h359 := row0_regs_eq.2.2.1; have h366 := row0_regs_eq.2.2.2.2.2.2.2.2.1
  have h805 := row0_regs_eq.2.2.2.2.2.2.2.2.2.1; have h806 := row0_regs_eq.2.2.2.2.2.2.2.2.2.2.1
  have h815 := row0_regs_eq.2.2.2.2.2.2.2.2.2.2.2.1
  have h810s := row0_regs_eq.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h810d := row0_regs_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpc : t.pc = 806 := by simpa [Site.pc, xlPc, pk] using hat.1
  have hft : t.fault = none := hat.2.1
  have hsub : t.sub = 0 := by simpa [hk0] using hat.2.2.1
  have hacc : t.acc = [] := by simpa [hk0, accOf] using hat.2.2.2.1
  have h_x0 : t.regs 1929 = some (w32 v.x0) := by
    rw [← h805]; exact hat.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
  have h_1082 : t.regs 1082 = some (w32 (andi (shl (tidW L g) 3) 56)) := by
    rw [← h359]; exact hat.2.2.2.2.2.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [show dstRegAt (xlPc (pk .prime true) 0 + 1) = 1930 from h806]
  refine PostS.lands (d' := D.mk' (.cp .prime true 0 0) { v with x1 := x1 })
    (by simp [code, succ, he, word32]) Paths1.path_entry_184_ok ?_
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only at hpc hft hsub hacc h_x0 h_1082; subst hpc hft hsub hacc
  apply Exists.intro; constructor
  · simp only [PTX.next, setReg]; dsimp only [Paths1.path_entry_184]
    pcc_loader [Function.update, h_x0, h_1082]
  · refine ⟨⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩, .inl rfl⟩
    · have hdisj : ([1930, 7610, 7611, 7612] : List Nat).all
          (fun r => !packetFixedRegs.contains r) = true := by decide +kernel
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
          Bool.not_eq_true'] at hdisj
      obtain ⟨hd0, hd1, hd2, hd3⟩ := hdisj
      exact startRegs_frame hat.2.2.2.2.1 fun r hr => by
        have hm : r ∈ packetFixedRegs := by simp [packetFixedRegs, hr]
        simp only [Function.update,
          show r ≠ 1930 from fun h => not_mem_of_contains_false hd0 (h ▸ hm),
          show r ≠ 7610 from fun h => not_mem_of_contains_false hd1 (h ▸ hm),
          show r ≠ 7611 from fun h => not_mem_of_contains_false hd2 (h ▸ hm),
          show r ≠ 7612 from fun h => not_mem_of_contains_false hd3 (h ▸ hm), ↓reduceDIte]
    · have hdisj : ([1930, 7610, 7611, 7612] : List Nat).all (fun r =>
          !packetFixedRegs.contains r &&
          (List.finRange 16).all (fun j => r != cpAsyncSzAt (cpPc 0 j))) = true := by decide +kernel
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
        Bool.not_eq_true'] at hdisj
      obtain ⟨hd0, hd1, hd2, hd3⟩ := hdisj
      exact packetRegs_frame hat.2.2.2.2.2.1
        (fun r hr => by
          simp only [Function.update,
            show r ≠ 1930 from fun h => not_mem_of_contains_false hd0.1 (h ▸ hr),
            show r ≠ 7610 from fun h => not_mem_of_contains_false hd1.1 (h ▸ hr),
            show r ≠ 7611 from fun h => not_mem_of_contains_false hd2.1 (h ▸ hr),
            show r ≠ 7612 from fun h => not_mem_of_contains_false hd3.1 (h ▸ hr), ↓reduceDIte])
        (fun j _ => by
          have h0 := List.all_eq_true.mp hd0.2 j (List.mem_finRange _)
          have h1 := List.all_eq_true.mp hd1.2 j (List.mem_finRange _)
          have h2 := List.all_eq_true.mp hd2.2 j (List.mem_finRange _)
          have h3 := List.all_eq_true.mp hd3.2 j (List.mem_finRange _)
          simp only [bne_iff_ne] at h0 h1 h2 h3
          simp only [pk, ↓reduceIte]; simp only [Function.update, h0.symm, h1.symm, h2.symm,
              h3.symm, ↓reduceDIte])
    · have hdisj : ([1930, 7610, 7611, 7612] : List Nat).all (fun r =>
          r != dstRegAt (lwPc 1 0) && r != dst1RegAt (lwPc 1 0) &&
          r != dstRegAt 366) = true := by decide +kernel
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, bne_iff_ne] at hdisj
      obtain ⟨hd0, hd1, hd2, hd3⟩ := hdisj
      obtain ⟨r1, r2, -, -, -, -, -, -, -⟩ := hat.2.2.2.2.2.2
      refine ⟨by
          dsimp only [pk]; simp only [show (⟨(0 : Fin 16).val / 8, by decide⟩ : Fin 2) = 0 from rfl]
          simp only [Function.update, hd0.1.1.symm, hd1.1.1.symm, hd2.1.1.symm, hd3.1.1.symm,
            ↓reduceDIte]; exact r1,
        by
          dsimp only [pk]; simp only [show (⟨(0 : Fin 16).val / 8, by decide⟩ : Fin 2) = 0 from rfl]
          simp only [Function.update, hd0.1.2.symm, hd1.1.2.symm, hd2.1.2.symm, hd3.1.2.symm,
            ↓reduceDIte]; exact r2,
        fun _ => by
          rw [show srcRegAt (xlPc (pk .prime true) 1 + 3) 1 = 7611 from h815]
          simp only [Function.update, wideU2, mulWide, w64]; rfl,
        fun _ => by
          rw [show cpAsyncDstAt (cpPc (pk .prime true) 0) = 1083 from h810d, ← h366]
          simp only [Function.update, hd0.2.symm, hd1.2.symm, hd2.2.symm, hd3.2.symm, ↓reduceDIte]
          exact hat.2.2.2.2.2.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        fun h => by omega, fun hnp _ => (hnp rfl).elim,
        fun hnh _ => (hnh rfl).elim, fun h1 => by omega,
        fun _ => by
          rw [show cpAsyncSrcAt (cpPc (pk .prime true) 0) = 7612 from h810s]
          simp only [Function.update, wideU2, mulWide, add64, w64]; rfl⟩

private theorem stepAt_xh_row0_2 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.xh .warm false 0, v, k⟩ := by
  refine row0_shfl_step hp fun t e x1 ok hat _ hk0 he => ?_
  have hr := row0_regs_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h1004 := hr.1; have h1005 := hr.2.1; have h926 := hr.2.2.1; have h371 := hr.2.2.2.1
  have h995 := hr.2.2.2.2.1; have h1011 := hr.2.2.2.2.2.1; have h1018 := hr.2.2.2.2.2.2.1
  have h1012s := hr.2.2.2.2.2.2.2.1; have h1019 := hr.2.2.2.2.2.2.2.2.1
  have h1012d := hr.2.2.2.2.2.2.2.2.2.1; have h1012z := hr.2.2.2.2.2.2.2.2.2.2.1
  have hpc : t.pc = 1005 := by simpa [Site.pc, xlPc, pk] using hat.1
  have hft : t.fault = none := hat.2.1
  have hsub : t.sub = 0 := by simpa [hk0] using hat.2.2.1
  have hacc : t.acc = [] := by simpa [hk0, accOf] using hat.2.2.2.1
  have h_x0 : t.regs 2000 = some (w32 v.x0) := by
    rw [← h1004]; exact hat.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
  have h_1119 : t.regs 1119 = some (w32 (andi (shl (tidW L g) 3) 56)) := by
    rw [← h926]; exact hat.2.2.2.2.2.1.2.2.1.2.2.2.2.2.2.2.2
  have h_7179 : t.regs 7179 = some (w32 v.slot) := by
    rw [← h371]; exact hat.2.2.2.2.2.1.2.2.1.2.2.2.1.1
  have h_1992 : t.regs 1992 =
      some (w32 (swz (addi (rowsAt L g (andi (shl (tidW L g) 3) 56)) 68608))) := by
    rw [← h995]; exact hat.2.2.2.2.2.1.2.2.2.2.2.1
  have h_169 : t.regs 169 = some (.pred (scmpi .gt .s v.len 0)) := by
    rw [← h1011]; exact hat.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
  rw [show dstRegAt (xlPc (pk .warm false) 0 + 1) = 2001 from h1005]
  refine PostS.lands (d' := D.mk' (.cp .warm false 0 0) { v with x1 := x1 })
    (by simp [code, succ, he, word32]) Paths1.path_entry_217_ok ?_
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only at hpc hft hsub hacc h_x0 h_1119 h_7179 h_1992 h_169; subst hpc hft hsub hacc
  apply Exists.intro; constructor
  · simp only [PTX.next, setReg]; dsimp only [Paths1.path_entry_217]
    pcc_loader [Function.update, h_x0, h_1119, h_7179, h_1992]
    exact execPath_selp_b32 rfl rfl (by simp [Function.update]; exact h_169)
  · refine ⟨⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩, .inl rfl⟩
    · have hdisj : ([2001, 7665, 7666, 7667, 2002, 2003, 1123] : List Nat).all
          (fun r => !packetFixedRegs.contains r) = true := by decide +kernel
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
          Bool.not_eq_true'] at hdisj
      obtain ⟨hd0, hd1, hd2, hd3, hd4, hd5, hd6⟩ := hdisj
      exact startRegs_frame hat.2.2.2.2.1 fun r hr => by
        have hm : r ∈ packetFixedRegs := by simp [packetFixedRegs, hr]
        simp only [PTX.next, setReg, Function.update,
          show r ≠ 2001 from fun h => not_mem_of_contains_false hd0 (h ▸ hm),
          show r ≠ 7665 from fun h => not_mem_of_contains_false hd1 (h ▸ hm),
          show r ≠ 7666 from fun h => not_mem_of_contains_false hd2 (h ▸ hm),
          show r ≠ 7667 from fun h => not_mem_of_contains_false hd3 (h ▸ hm),
          show r ≠ 2002 from fun h => not_mem_of_contains_false hd4 (h ▸ hm),
          show r ≠ 2003 from fun h => not_mem_of_contains_false hd5 (h ▸ hm),
          show r ≠ 1123 from fun h => not_mem_of_contains_false hd6 (h ▸ hm), ↓reduceDIte]
    · have hdisj : ([2001, 7665, 7666, 7667, 2002, 2003, 1123] : List Nat).all
          (fun r => !packetFixedRegs.contains r) = true := by decide +kernel
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
          Bool.not_eq_true'] at hdisj
      obtain ⟨hd0, hd1, hd2, hd3, hd4, hd5, hd6⟩ := hdisj
      refine ⟨(packetRegs_frame hat.2.2.2.2.2.1 (fun r hr => by
          simp only [PTX.next, setReg, Function.update,
            show r ≠ 2001 from fun h => not_mem_of_contains_false hd0 (h ▸ hr),
            show r ≠ 7665 from fun h => not_mem_of_contains_false hd1 (h ▸ hr),
            show r ≠ 7666 from fun h => not_mem_of_contains_false hd2 (h ▸ hr),
            show r ≠ 7667 from fun h => not_mem_of_contains_false hd3 (h ▸ hr),
            show r ≠ 2002 from fun h => not_mem_of_contains_false hd4 (h ▸ hr),
            show r ≠ 2003 from fun h => not_mem_of_contains_false hd5 (h ▸ hr),
            show r ≠ 1123 from fun h => not_mem_of_contains_false hd6 (h ▸ hr),
            ↓reduceDIte]) (fun _ hj => by simp at hj)).1,
        szReady_extend (i := 0) (fun _ hj => by omega) (fun _ _ => rfl)
        (by simp only [pk, Bool.false_eq_true, ↓reduceIte]
            rw [show cpAsyncSzAt (cpPc 2 0) = 1123 from h1012z]
            simp [PTX.next, setReg, Function.update]),
        (packetRegs_frame hat.2.2.2.2.2.1 (fun r hr => by
          simp only [PTX.next, setReg, Function.update,
            show r ≠ 2001 from fun h => not_mem_of_contains_false hd0 (h ▸ hr),
            show r ≠ 7665 from fun h => not_mem_of_contains_false hd1 (h ▸ hr),
            show r ≠ 7666 from fun h => not_mem_of_contains_false hd2 (h ▸ hr),
            show r ≠ 7667 from fun h => not_mem_of_contains_false hd3 (h ▸ hr),
            show r ≠ 2002 from fun h => not_mem_of_contains_false hd4 (h ▸ hr),
            show r ≠ 2003 from fun h => not_mem_of_contains_false hd5 (h ▸ hr),
            show r ≠ 1123 from fun h => not_mem_of_contains_false hd6 (h ▸ hr),
            ↓reduceDIte]) (fun _ hj => by simp at hj)).2.2⟩
    · have hdisj : ([2001, 7665, 7666, 7667, 2002, 2003, 1123] : List Nat).all (fun r =>
          r != dstRegAt (lwPc 2 0) && r != dst1RegAt (lwPc 2 0)) = true := by decide +kernel
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, bne_iff_ne] at hdisj
      obtain ⟨hd0, hd1, hd2, hd3, hd4, hd5, hd6⟩ := hdisj
      obtain ⟨r1, r2, -, -, -, -, -, -, -⟩ := hat.2.2.2.2.2.2
      refine ⟨by
          dsimp only [pk]; simp only [show (⟨(0 : Fin 16).val / 8, by decide⟩ : Fin 2) = 0 from rfl]
          simp only [PTX.next, setReg, Function.update, hd0.1.symm, hd1.1.symm, hd2.1.symm,
            hd3.1.symm, hd4.1.symm, hd5.1.symm, hd6.1.symm, ↓reduceDIte]; exact r1,
        by
          dsimp only [pk]; simp only [show (⟨(0 : Fin 16).val / 8, by decide⟩ : Fin 2) = 0 from rfl]
          simp only [PTX.next, setReg, Function.update, hd0.2.symm, hd1.2.symm, hd2.2.symm,
            hd3.2.symm, hd4.2.symm, hd5.2.symm, hd6.2.symm, ↓reduceDIte]; exact r2,
        fun _ => by
          rw [show srcRegAt (xlPc (pk .warm false) 1 + 3) 1 = 7666 from h1018]
          simp only [PTX.next, setReg, Function.update, wideU2, mulWide, w64]; rfl,
        fun _ => by
          rw [show cpAsyncDstAt (cpPc (pk .warm false) 0) = 2003 from h1012d]
          simp only [PTX.next, setReg, Function.update, add32, shl, r32, i32, w32]; rfl,
        fun h => by omega,
        fun _ _ => by
          rw [show srcRegAt (xlPc (pk .warm false) 1 + 4) 1 = 2002 from h1019]
          simp only [PTX.next, setReg, Function.update, shl, r32, i32, w32]; rfl,
        fun _ hlt2 => by omega, fun h1 => by omega,
        fun _ => by
          rw [show cpAsyncSrcAt (cpPc (pk .warm false) 0) = 7667 from h1012s]
          simp only [PTX.next, setReg, Function.update, wideU2, mulWide, add64, w64]; rfl⟩

private theorem stepAt_xh_row0_3 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.xh .warm true 0, v, k⟩ := by
  refine row0_shfl_step hp fun t e x1 ok hat _ hk0 he => ?_
  have hr := row0_regs_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h1239 := hr.1; have h1240 := hr.2.1; have h1227 := hr.2.2.1; have h1140 := hr.2.2.2.1
  have h1237 := hr.2.2.2.2.1; have h1252 := hr.2.2.2.2.2.1; have h1247s := hr.2.2.2.2.2.2.1
  have h1253 := hr.2.2.2.2.2.2.2.1; have h1247d := hr.2.2.2.2.2.2.2.2.1
  have hpc : t.pc = 1240 := by simpa [Site.pc, xlPc, pk] using hat.1
  have hft : t.fault = none := hat.2.1
  have hsub : t.sub = 0 := by simpa [hk0] using hat.2.2.1
  have hacc : t.acc = [] := by simpa [hk0, accOf] using hat.2.2.2.1
  have h_x0 : t.regs 2079 = some (w32 v.x0) := by
    rw [← h1239]; exact hat.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
  have h_2066 : t.regs 2066 = some (w32 (shl (tidW L g) 4)) := by
    rw [← h1227]; exact hat.2.2.2.2.2.1.2.2.2.2.2.1
  have h_1139 : t.regs 1139 = some (w32 (nslot v.slot)) := by
    rw [← h1140]; exact hat.2.2.2.2.2.1.2.2.2.1
  have h_2076 : t.regs 2076 =
      some (w32 (swz (addi (add32 (sbW L) (andi (shl (tidW L g) 4) 1008)) 68608))) := by
    rw [← h1237]; exact hat.2.2.2.2.2.1.2.2.2.2.2.2.2.1
  rw [show dstRegAt (xlPc (pk .warm true) 0 + 1) = 2080 from h1240]
  refine PostS.lands (d' := D.mk' (.cp .warm true 0 0) { v with x1 := x1 })
    (by simp [code, succ, he, word32]) Paths1.path_entry_277_ok ?_
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only at hpc hft hsub hacc h_x0 h_2066 h_1139 h_2076; subst hpc hft hsub hacc
  apply Exists.intro; constructor
  · simp only [PTX.next, setReg]; dsimp only [Paths1.path_entry_277]
    pcc_loader [Function.update, h_x0, h_2066, h_1139, h_2076]
  · refine ⟨⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩, .inl rfl⟩
    · have hdisj : ([2080, 7719, 7720, 7721, 7722, 2081, 2082] : List Nat).all
          (fun r => !packetFixedRegs.contains r) = true := by decide +kernel
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
          Bool.not_eq_true'] at hdisj
      obtain ⟨hd0, hd1, hd2, hd3, hd4, hd5, hd6⟩ := hdisj
      exact startRegs_frame hat.2.2.2.2.1 fun r hr => by
        have hm : r ∈ packetFixedRegs := by simp [packetFixedRegs, hr]
        simp only [Function.update,
          show r ≠ 2080 from fun h => not_mem_of_contains_false hd0 (h ▸ hm),
          show r ≠ 7719 from fun h => not_mem_of_contains_false hd1 (h ▸ hm),
          show r ≠ 7720 from fun h => not_mem_of_contains_false hd2 (h ▸ hm),
          show r ≠ 7721 from fun h => not_mem_of_contains_false hd3 (h ▸ hm),
          show r ≠ 7722 from fun h => not_mem_of_contains_false hd4 (h ▸ hm),
          show r ≠ 2081 from fun h => not_mem_of_contains_false hd5 (h ▸ hm),
          show r ≠ 2082 from fun h => not_mem_of_contains_false hd6 (h ▸ hm), ↓reduceDIte]
    · have hdisj : ([2080, 7719, 7720, 7721, 7722, 2081, 2082] : List Nat).all (fun r =>
          !packetFixedRegs.contains r &&
          (List.finRange 16).all (fun j => r != cpAsyncSzAt (cpPc 2 j))) = true := by decide +kernel
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
        Bool.not_eq_true'] at hdisj
      obtain ⟨hd0, hd1, hd2, hd3, hd4, hd5, hd6⟩ := hdisj
      exact packetRegs_frame hat.2.2.2.2.2.1
        (fun r hr => by
          simp only [Function.update,
            show r ≠ 2080 from fun h => not_mem_of_contains_false hd0.1 (h ▸ hr),
            show r ≠ 7719 from fun h => not_mem_of_contains_false hd1.1 (h ▸ hr),
            show r ≠ 7720 from fun h => not_mem_of_contains_false hd2.1 (h ▸ hr),
            show r ≠ 7721 from fun h => not_mem_of_contains_false hd3.1 (h ▸ hr),
            show r ≠ 7722 from fun h => not_mem_of_contains_false hd4.1 (h ▸ hr),
            show r ≠ 2081 from fun h => not_mem_of_contains_false hd5.1 (h ▸ hr),
            show r ≠ 2082 from fun h => not_mem_of_contains_false hd6.1 (h ▸ hr), ↓reduceDIte])
        (fun j _ => by
          have h0 := List.all_eq_true.mp hd0.2 j (List.mem_finRange _)
          have h1 := List.all_eq_true.mp hd1.2 j (List.mem_finRange _)
          have h2 := List.all_eq_true.mp hd2.2 j (List.mem_finRange _)
          have h3 := List.all_eq_true.mp hd3.2 j (List.mem_finRange _)
          have h4 := List.all_eq_true.mp hd4.2 j (List.mem_finRange _)
          have h5 := List.all_eq_true.mp hd5.2 j (List.mem_finRange _)
          have h6 := List.all_eq_true.mp hd6.2 j (List.mem_finRange _)
          simp only [bne_iff_ne] at h0 h1 h2 h3 h4 h5 h6
          simp only [pk, ↓reduceIte]; simp only [Function.update, h0.symm, h1.symm, h2.symm,
              h3.symm, h4.symm, h5.symm,
            h6.symm, ↓reduceDIte])
    · have hdisj : ([2080, 7719, 7720, 7721, 7722, 2081, 2082] : List Nat).all (fun r =>
          r != dstRegAt (lwPc 3 0) && r != dst1RegAt (lwPc 3 0)) = true := by decide +kernel
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, bne_iff_ne] at hdisj
      obtain ⟨hd0, hd1, hd2, hd3, hd4, hd5, hd6⟩ := hdisj
      obtain ⟨r1, r2, -, -, -, -, -, -, -⟩ := hat.2.2.2.2.2.2
      refine ⟨by
          dsimp only [pk]; simp only [show (⟨(0 : Fin 16).val / 8, by decide⟩ : Fin 2) = 0 from rfl]
          simp only [Function.update, hd0.1.symm, hd1.1.symm, hd2.1.symm, hd3.1.symm, hd4.1.symm,
            hd5.1.symm, hd6.1.symm, ↓reduceDIte]; exact r1,
        by
          dsimp only [pk]; simp only [show (⟨(0 : Fin 16).val / 8, by decide⟩ : Fin 2) = 0 from rfl]
          simp only [Function.update, hd0.2.symm, hd1.2.symm, hd2.2.symm, hd3.2.symm, hd4.2.symm,
            hd5.2.symm, hd6.2.symm, ↓reduceDIte]; exact r2,
        fun _ => by
          rw [show srcRegAt (xlPc (pk .warm true) 1 + 3) 1 = 7721 from h1252]
          simp [Function.update, zext, and64, r32, r64, m64, w64, Core.truncBits_64],
        fun _ => by
          rw [show cpAsyncDstAt (cpPc (pk .warm true) 0) = 2082 from h1247d]
          simp only [Function.update, add32, shl, r32, i32, w32]; rfl,
        fun h => by omega,
        fun _ _ => by
          rw [show srcRegAt (xlPc (pk .warm true) 1 + 4) 1 = 2081 from h1253]
          simp only [Function.update, shl, r32, i32, w32]; rfl,
        fun hnh _ => (hnh rfl).elim, fun h1 => by omega,
        fun _ => by
          rw [show cpAsyncSrcAt (cpPc (pk .warm true) 0) = 7722 from h1247s]
          simp [Function.update, zext, and64, add64, r32, r64, m64, w64, Core.truncBits_64]⟩

private theorem stepAt_xh_row0_4 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.xh .steady false 0, v, k⟩ := by
  refine row0_shfl_step hp fun t e x1 ok hat _ hk0 he => ?_
  have hr := row0_regs_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h1470 := hr.1; have h1471 := hr.2.1; have h1395 := hr.2.2.1; have h1463 := hr.2.2.2.1
  have h1476 := hr.2.2.2.2.1; have h1483 := hr.2.2.2.2.2.1; have h1477s := hr.2.2.2.2.2.2.1
  have h1484 := hr.2.2.2.2.2.2.2.1; have h1477d := hr.2.2.2.2.2.2.2.2.1
  have h1477z := hr.2.2.2.2.2.2.2.2.2.1
  have h371 := row0_regs_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpc : t.pc = 1471 := by simpa [Site.pc, xlPc, pk] using hat.1
  have hft : t.fault = none := hat.2.1
  have hsub : t.sub = 0 := by simpa [hk0] using hat.2.2.1
  have hacc : t.acc = [] := by simpa [hk0, accOf] using hat.2.2.2.1
  have h_x0 : t.regs 2158 = some (w32 v.x0) := by
    rw [← h1470]; exact hat.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
  have h_7781 : t.regs 7781 = some (w64 (wideU2 (andi (shl (tidW L g) 3) 56))) := by
    rw [← h1395]; exact hat.2.2.2.2.2.1.2.2.1.2.2.2.2.2.2.2.2.2
  have h_7179 : t.regs 7179 = some (w32 v.slot) := by
    rw [← h371]; exact hat.2.2.2.2.2.1.2.2.1.2.1.1
  have h_1153 : t.regs 1153 =
      some (w32 (swz (addi (rowsAt L g (andi (shl (tidW L g) 3) 56)) 68608))) := by
    rw [← h1463]; exact hat.2.2.2.2.2.1.2.2.2.2.2.2
  have h_212 : t.regs 212 = some (.pred (scmpi .gt .s v.len 0)) := by
    rw [← h1476]; exact hat.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
  rw [show dstRegAt (xlPc (pk .steady false) 0 + 1) = 2159 from h1471]
  refine PostS.lands (d' := D.mk' (.cp .steady false 0 0) { v with x1 := x1 })
    (by simp [code, succ, he, word32]) Paths1.path_entry_322_ok ?_
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only at hpc hft hsub hacc h_x0 h_7781 h_7179 h_1153 h_212; subst hpc hft hsub hacc
  apply Exists.intro; constructor
  · simp only [PTX.next, setReg]; dsimp only [Paths1.path_entry_322]
    pcc_loader [Function.update, h_x0, h_7781, h_7179, h_1153]
    exact execPath_selp_b32 rfl rfl (by simp [Function.update]; exact h_212)
  · refine ⟨⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩, .inl rfl⟩
    · have hdisj : ([2159, 7780, 7782, 2160, 2161, 1154] : List Nat).all
          (fun r => !packetFixedRegs.contains r) = true := by decide +kernel
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
          Bool.not_eq_true'] at hdisj
      obtain ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩ := hdisj
      exact startRegs_frame hat.2.2.2.2.1 fun r hr => by
        have hm : r ∈ packetFixedRegs := by simp [packetFixedRegs, hr]
        simp only [PTX.next, setReg, Function.update,
          show r ≠ 2159 from fun h => not_mem_of_contains_false hd0 (h ▸ hm),
          show r ≠ 7780 from fun h => not_mem_of_contains_false hd1 (h ▸ hm),
          show r ≠ 7782 from fun h => not_mem_of_contains_false hd2 (h ▸ hm),
          show r ≠ 2160 from fun h => not_mem_of_contains_false hd3 (h ▸ hm),
          show r ≠ 2161 from fun h => not_mem_of_contains_false hd4 (h ▸ hm),
          show r ≠ 1154 from fun h => not_mem_of_contains_false hd5 (h ▸ hm), ↓reduceDIte]
    · have hdisj : ([2159, 7780, 7782, 2160, 2161, 1154] : List Nat).all
          (fun r => !packetFixedRegs.contains r) = true := by decide +kernel
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
          Bool.not_eq_true'] at hdisj
      obtain ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩ := hdisj
      refine ⟨(packetRegs_frame hat.2.2.2.2.2.1 (fun r hr => by
          simp only [PTX.next, setReg, Function.update,
            show r ≠ 2159 from fun h => not_mem_of_contains_false hd0 (h ▸ hr),
            show r ≠ 7780 from fun h => not_mem_of_contains_false hd1 (h ▸ hr),
            show r ≠ 7782 from fun h => not_mem_of_contains_false hd2 (h ▸ hr),
            show r ≠ 2160 from fun h => not_mem_of_contains_false hd3 (h ▸ hr),
            show r ≠ 2161 from fun h => not_mem_of_contains_false hd4 (h ▸ hr),
            show r ≠ 1154 from fun h => not_mem_of_contains_false hd5 (h ▸ hr),
            ↓reduceDIte]) (fun _ hj => by simp at hj)).1,
        szReady_extend (i := 0) (fun _ hj => by omega) (fun _ _ => rfl)
        (by simp only [pk, Bool.false_eq_true, ↓reduceIte]
            rw [show cpAsyncSzAt (cpPc 4 0) = 1154 from h1477z]
            simp [PTX.next, setReg, Function.update]),
        (packetRegs_frame hat.2.2.2.2.2.1 (fun r hr => by
          simp only [PTX.next, setReg, Function.update,
            show r ≠ 2159 from fun h => not_mem_of_contains_false hd0 (h ▸ hr),
            show r ≠ 7780 from fun h => not_mem_of_contains_false hd1 (h ▸ hr),
            show r ≠ 7782 from fun h => not_mem_of_contains_false hd2 (h ▸ hr),
            show r ≠ 2160 from fun h => not_mem_of_contains_false hd3 (h ▸ hr),
            show r ≠ 2161 from fun h => not_mem_of_contains_false hd4 (h ▸ hr),
            show r ≠ 1154 from fun h => not_mem_of_contains_false hd5 (h ▸ hr),
            ↓reduceDIte]) (fun _ hj => by simp at hj)).2.2⟩
    · have hdisj : ([2159, 7780, 7782, 2160, 2161, 1154] : List Nat).all (fun r =>
          r != dstRegAt (lwPc 4 0) && r != dst1RegAt (lwPc 4 0)) = true := by decide +kernel
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, bne_iff_ne] at hdisj
      obtain ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩ := hdisj
      obtain ⟨r1, r2, -, -, -, -, -, -, -⟩ := hat.2.2.2.2.2.2
      refine ⟨by
          dsimp only [pk]; simp only [show (⟨(0 : Fin 16).val / 8, by decide⟩ : Fin 2) = 0 from rfl]
          simp only [PTX.next, setReg, Function.update, hd0.1.symm, hd1.1.symm, hd2.1.symm,
            hd3.1.symm, hd4.1.symm, hd5.1.symm, ↓reduceDIte]; exact r1,
        by
          dsimp only [pk]; simp only [show (⟨(0 : Fin 16).val / 8, by decide⟩ : Fin 2) = 0 from rfl]
          simp only [PTX.next, setReg, Function.update, hd0.2.symm, hd1.2.symm, hd2.2.symm,
            hd3.2.symm, hd4.2.symm, hd5.2.symm, ↓reduceDIte]; exact r2,
        fun _ => by
          rw [show srcRegAt (xlPc (pk .steady false) 1 + 3) 1 = 7781 from h1483]
          simp only [PTX.next, setReg, Function.update,
            show (7781 : Nat) ≠ 2159 by decide, show (7781 : Nat) ≠ 7780 by decide,
            show (7781 : Nat) ≠ 7782 by decide, show (7781 : Nat) ≠ 2160 by decide,
            show (7781 : Nat) ≠ 2161 by decide, show (7781 : Nat) ≠ 1154 by decide, ↓reduceDIte]
          exact h_7781,
        fun _ => by
          rw [show cpAsyncDstAt (cpPc (pk .steady false) 0) = 2161 from h1477d]
          simp only [PTX.next, setReg, Function.update, add32, shl, r32, i32, w32]; rfl,
        fun h => by omega,
        fun _ _ => by
          rw [show srcRegAt (xlPc (pk .steady false) 1 + 4) 1 = 2160 from h1484]
          simp only [PTX.next, setReg, Function.update, shl, r32, i32, w32]; rfl,
        fun _ hlt2 => by omega, fun h1 => by omega,
        fun _ => by
          rw [show cpAsyncSrcAt (cpPc (pk .steady false) 0) = 7782 from h1477s]
          simp only [PTX.next, setReg, Function.update, add64, w64]; rfl⟩

private theorem stepAt_xh_row0_5 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.xh .steady true 0, v, k⟩ := by
  refine row0_shfl_step hp fun t e x1 ok hat _ hk0 he => ?_
  have hr0 := row0_regs_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hr := hr0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h1633 := hr.1; have h1634 := hr.2.1; have h1389 := hr.2.2.1; have h1605 := hr.2.2.2.1
  have h1645 := hr.2.2.2.2.1; have h1640s := hr.2.2.2.2.2.1; have h1646 := hr.2.2.2.2.2.2.1
  have h1640d := hr.2.2.2.2.2.2.2
  have h1463 :=
      row0_regs_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpc : t.pc = 1634 := by simpa [Site.pc, xlPc, pk] using hat.1
  have hft : t.fault = none := hat.2.1
  have hsub : t.sub = 0 := by simpa [hk0] using hat.2.2.1
  have hacc : t.acc = [] := by simpa [hk0, accOf] using hat.2.2.2.1
  have h_x0 : t.regs 2200 = some (w32 v.x0) := by
    rw [← h1633]; exact hat.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
  have h_1147 : t.regs 1147 = some (w32 (andi (shl (tidW L g) 3) 56)) := by
    rw [← h1389]; exact hat.2.2.2.2.2.1.2.2.1.2.2.2.2.2.2.1
  have h_1170 : t.regs 1170 = some (w32 (nslot v.slot)) := by
    rw [← h1605]; exact hat.2.2.2.2.2.1.2.2.2.1
  have h_1153 : t.regs 1153 =
      some (w32 (swz (addi (rowsAt L g (andi (shl (tidW L g) 3) 56)) 68608))) := by
    rw [← h1463]; exact hat.2.2.2.2.2.1.2.2.2.2.2.2.2
  rw [show dstRegAt (xlPc (pk .steady true) 0 + 1) = 2201 from h1634]
  refine PostS.lands (d' := D.mk' (.cp .steady true 0 0) { v with x1 := x1 })
    (by simp [code, succ, he, word32]) Paths1.path_entry_361_ok ?_
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only at hpc hft hsub hacc h_x0 h_1147 h_1170 h_1153; subst hpc hft hsub hacc
  apply Exists.intro; constructor
  · simp only [PTX.next, setReg]; dsimp only [Paths1.path_entry_361]
    pcc_loader [Function.update, h_x0, h_1147, h_1170, h_1153]
  · refine ⟨⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩, .inl rfl⟩
    · have hdisj : ([2201, 7824, 7825, 7826, 2202, 2203] : List Nat).all
          (fun r => !packetFixedRegs.contains r) = true := by decide +kernel
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
          Bool.not_eq_true'] at hdisj
      obtain ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩ := hdisj
      exact startRegs_frame hat.2.2.2.2.1 fun r hr => by
        have hm : r ∈ packetFixedRegs := by simp [packetFixedRegs, hr]
        simp only [Function.update,
          show r ≠ 2201 from fun h => not_mem_of_contains_false hd0 (h ▸ hm),
          show r ≠ 7824 from fun h => not_mem_of_contains_false hd1 (h ▸ hm),
          show r ≠ 7825 from fun h => not_mem_of_contains_false hd2 (h ▸ hm),
          show r ≠ 7826 from fun h => not_mem_of_contains_false hd3 (h ▸ hm),
          show r ≠ 2202 from fun h => not_mem_of_contains_false hd4 (h ▸ hm),
          show r ≠ 2203 from fun h => not_mem_of_contains_false hd5 (h ▸ hm), ↓reduceDIte]
    · have hdisj : ([2201, 7824, 7825, 7826, 2202, 2203] : List Nat).all (fun r =>
          !packetFixedRegs.contains r &&
          (List.finRange 16).all (fun j => r != cpAsyncSzAt (cpPc 4 j))) = true := by decide +kernel
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
        Bool.not_eq_true'] at hdisj
      obtain ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩ := hdisj
      exact packetRegs_frame hat.2.2.2.2.2.1
        (fun r hr => by
          simp only [Function.update,
            show r ≠ 2201 from fun h => not_mem_of_contains_false hd0.1 (h ▸ hr),
            show r ≠ 7824 from fun h => not_mem_of_contains_false hd1.1 (h ▸ hr),
            show r ≠ 7825 from fun h => not_mem_of_contains_false hd2.1 (h ▸ hr),
            show r ≠ 7826 from fun h => not_mem_of_contains_false hd3.1 (h ▸ hr),
            show r ≠ 2202 from fun h => not_mem_of_contains_false hd4.1 (h ▸ hr),
            show r ≠ 2203 from fun h => not_mem_of_contains_false hd5.1 (h ▸ hr), ↓reduceDIte])
        (fun j _ => by
          have h0 := List.all_eq_true.mp hd0.2 j (List.mem_finRange _)
          have h1 := List.all_eq_true.mp hd1.2 j (List.mem_finRange _)
          have h2 := List.all_eq_true.mp hd2.2 j (List.mem_finRange _)
          have h3 := List.all_eq_true.mp hd3.2 j (List.mem_finRange _)
          have h4 := List.all_eq_true.mp hd4.2 j (List.mem_finRange _)
          have h5 := List.all_eq_true.mp hd5.2 j (List.mem_finRange _)
          simp only [bne_iff_ne] at h0 h1 h2 h3 h4 h5
          simp only [pk, ↓reduceIte]; simp only [Function.update, h0.symm, h1.symm, h2.symm,
              h3.symm, h4.symm, h5.symm,
            ↓reduceDIte])
    · have hdisj : ([2201, 7824, 7825, 7826, 2202, 2203] : List Nat).all (fun r =>
          r != dstRegAt (lwPc 5 0) && r != dst1RegAt (lwPc 5 0)) = true := by decide +kernel
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, bne_iff_ne] at hdisj
      obtain ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩ := hdisj
      obtain ⟨r1, r2, -, -, -, -, -, -, -⟩ := hat.2.2.2.2.2.2
      refine ⟨by
          dsimp only [pk]; simp only [show (⟨(0 : Fin 16).val / 8, by decide⟩ : Fin 2) = 0 from rfl]
          simp only [Function.update, hd0.1.symm, hd1.1.symm, hd2.1.symm, hd3.1.symm, hd4.1.symm,
            hd5.1.symm, ↓reduceDIte]; exact r1,
        by
          dsimp only [pk]; simp only [show (⟨(0 : Fin 16).val / 8, by decide⟩ : Fin 2) = 0 from rfl]
          simp only [Function.update, hd0.2.symm, hd1.2.symm, hd2.2.symm, hd3.2.symm, hd4.2.symm,
            hd5.2.symm, ↓reduceDIte]; exact r2,
        fun _ => by
          rw [show srcRegAt (xlPc (pk .steady true) 1 + 3) 1 = 7825 from h1645]
          simp only [Function.update, wideU2, mulWide, w64]; rfl,
        fun _ => by
          rw [show cpAsyncDstAt (cpPc (pk .steady true) 0) = 2203 from h1640d]
          simp only [Function.update, add32, shl, r32, i32, w32]; rfl,
        fun h => by omega,
        fun _ _ => by
          rw [show srcRegAt (xlPc (pk .steady true) 1 + 4) 1 = 2202 from h1646]
          simp only [Function.update, shl, r32, i32, w32]; rfl,
        fun hnh _ => (hnh rfl).elim, fun h1 => by omega,
        fun _ => by
          rw [show cpAsyncSrcAt (cpPc (pk .steady true) 0) = 7826 from h1640s]
          simp only [Function.update, wideU2, mulWide, add64, w64]; rfl⟩

private theorem stepAt_xh_row0 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {per : Per} {half : Bool} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.xh per half 0, v, k⟩ := by
  cases per <;> cases half
  · exact stepAt_xh_row0_0 hp
  · exact stepAt_xh_row0_1 hp
  · exact stepAt_xh_row0_2 hp
  · exact stepAt_xh_row0_3 hp
  · exact stepAt_xh_row0_4 hp
  · exact stepAt_xh_row0_5 hp

private theorem stepAt_xh {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {per : Per} {half : Bool} {i : Fin 16} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.xh per half i, v, k⟩ := by
  by_cases h0 : i.val = 0
  · have hi : i = 0 := Fin.ext h0; subst hi; exact stepAt_xh_row0 hp
  · by_cases h1 : i.val = 1
    · have hi : i = 1 := Fin.ext h1; subst hi; exact stepAt_xh_row1 hp
    · exact stepAt_xh_ge2 hp (by omega)

/-! ### 7.2 Pointer loops (`slot`, `ptP`, `ptR`, `ptS`) -/

private theorem execLocal_mul_lo_s64 {L : Launch} {g d a b : Nat} {t : TState} {xa xb : BitVec 64}
    (ha : t.regs a = some (w64 xa)) (hb : t.regs b = some (w64 xb)) :
    execLocal L g t (.int ⟨.mul .lo, .int .s 64, false, [some d], [.reg a, .reg b]⟩) =
      .ok (PTX.next (setReg t d (w64 (mul64 xa xb)))) := by
  have hrule : (Op.int ⟨.mul .lo, .int .s 64, false, [some d], [.reg a, .reg b]⟩).rule =
      some .threadInt := rfl
  have hba : readBits L g t 64 (.reg a) = .ok (truncBits 64 xa) := readBits_of_reg ha
  have hbb : readBits L g t 64 (.reg b) = .ok (truncBits 64 xb) := readBits_of_reg hb
  simp only [execLocal, hrule, execInt, DType.width, hba, hbb, bind, Except.bind,
    pure, Except.pure, mul64, r64, w64, setReg, PTX.next]

private theorem execLocal_mad_lo_s64 {L : Launch} {g d a b c : Nat} {t : TState}
    {xa xb xc : BitVec 64} (ha : t.regs a = some (w64 xa)) (hb : t.regs b = some (w64 xb))
    (hc : t.regs c = some (w64 xc)) :
    execLocal L g t (.int ⟨.mad .lo, .int .s 64, false, [some d], [.reg a, .reg b, .reg c]⟩) =
      .ok (PTX.next (setReg t d (w64 (mad64 xa xb xc)))) := by
  have hrule : (Op.int ⟨.mad .lo, .int .s 64, false, [some d], [.reg a, .reg b, .reg c]⟩).rule =
      some .threadInt := rfl
  have hba : readBits L g t 64 (.reg a) = .ok (truncBits 64 xa) := readBits_of_reg ha
  have hbb : readBits L g t 64 (.reg b) = .ok (truncBits 64 xb) := readBits_of_reg hb
  have hbc : readBits L g t 64 (.reg c) = .ok (truncBits 64 xc) := readBits_of_reg hc
  simp only [execLocal, hrule, execInt, DType.width, hba, hbb, hbc, bind, Except.bind,
    pure, Except.pure, mad64, r64, w64, setReg, PTX.next]

private theorem execLocal_shl_b64 {L : Launch} {g d a n : Nat} {t : TState} {xa : BitVec 64}
    (ha : t.regs a = some (w64 xa)) :
    execLocal L g t (.int ⟨.shl, .int .b 64, false, [some d], [.reg a, .imm (n : Int)]⟩) =
      .ok (PTX.next (setReg t d (w64 (shl64 xa n)))) := by
  have hrule : (Op.int ⟨.shl, .int .b 64, false, [some d], [.reg a, .imm (n : Int)]⟩).rule =
      some .threadInt := rfl
  have hba : readBits L g t 64 (.reg a) = .ok (truncBits 64 xa) := readBits_of_reg ha
  simp only [execLocal, hrule, execInt, DType.width, hba, bind, Except.bind,
    pure, Except.pure, shl64, r64, w64, setReg, PTX.next]
  rfl

private theorem execLocal_mov_b64_imm {L : Launch} {g d : Nat} {n : Int} {t : TState} :
    execLocal L g t (.move ⟨.scalar, .int .b 64, [some d], [.imm n]⟩) =
      .ok (PTX.next (setReg t d (w64 (m64 n)))) := by
  have hrule : (Op.move ⟨.scalar, .int .b 64, [some d], [.imm n]⟩).rule = some .threadMove := rfl
  have hbn : readValue L g t 64 (.imm n) = .ok (w64 (m64 n)) := by
    simp [readValue, readBits, bind, Except.bind, pure, Except.pure, w64, m64]
  simp only [execLocal, hrule, execMove, DType.width, hbn, bind, Except.bind,
    pure, Except.pure, Value.bytes, w64, ↓reduceIte, setReg, PTX.next]
  rfl

private theorem execLocal_mov_pred_imm {L : Launch} {g d : Nat} {n : Int} {t : TState} :
    execLocal L g t (.move ⟨.scalar, .pred, [some d], [.imm n]⟩) =
      .ok (PTX.next (setReg t d (.pred (n ≠ 0)))) := by
  have hrule : (Op.move ⟨.scalar, .pred, [some d], [.imm n]⟩).rule = some .threadMove := rfl
  have hbn : readPred L g t (.imm n) = .ok (n ≠ 0) := by
    simp [readPred, pure, Except.pure]
  simp only [execLocal, hrule, execMove, hbn, bind, Except.bind, pure, Except.pure,
    ↓reduceIte, setReg, PTX.next]

private theorem execLocal_mov_pred_reg {L : Launch} {g d s : Nat} {t : TState} {b : Bool}
    (hs : t.regs s = some (.pred b)) :
    execLocal L g t (.move ⟨.scalar, .pred, [some d], [.reg s]⟩) =
      .ok (PTX.next (setReg t d (.pred b))) := by
  have hrule : (Op.move ⟨.scalar, .pred, [some d], [.reg s]⟩).rule = some .threadMove := rfl
  have hbs : readPred L g t (.reg s) = .ok b := by
    simp [readPred, readReg, hs, bind, Except.bind, pure, Except.pure]
  simp only [execLocal, hrule, execMove, hbs, bind, Except.bind, pure, Except.pure,
    ↓reduceIte, setReg, PTX.next]

private theorem execPath_cons_bra_taken {L : Launch} {g pc tgt : Nat} {gd : Option (Nat × Bool)}
    {u : Bool} {rest : List (Nat × Instr)} {t t' : TState}
    (hpc : t.pc = pc) (hft : t.fault = none) (hlt : pc < 1907)
    (hgd : guardHolds t gd = .ok true)
    (hrest : execPath Assumptions.all L g rest { t with pc := tgt } = some t') :
    execPath Assumptions.all L g ((pc, ⟨gd, .bra tgt u⟩) :: rest) t = some t' := by
  rcases t with ⟨tpc, regs, cf, sub, acc, fault⟩
  simp only at hpc hft; subst hpc hft
  have hloc : execLocalA Assumptions.all L g ⟨tpc, regs, cf, sub, acc, none⟩ (.bra tgt u) =
      .ok ⟨tgt, regs, cf, sub, acc, none⟩ := by
    rw [execLocalA_loader hlt rfl]
    simp [execLocal, Op.rule, execBranch, pure, Except.pure]
  simp only [execPath, ↓reduceIte, execInstr, hgd, Op.isLocal, hloc, Option.bind]
  exact hrest

private theorem execPath_one_bra_taken {L : Launch} {g pc tgt : Nat} {gd : Option (Nat × Bool)}
    {u : Bool} {t : TState} (hpc : t.pc = pc) (hft : t.fault = none) (hlt : pc < 1907)
    (hgd : guardHolds t gd = .ok true) :
    execPath Assumptions.all L g [(pc, ⟨gd, .bra tgt u⟩)] t = some { t with pc := tgt } :=
  execPath_cons_bra_taken hpc hft hlt hgd rfl

private theorem execPath_cons_guard_false {L : Launch} {g pc : Nat} {ins : Instr}
    {rest : List (Nat × Instr)} {t t' : TState}
    (hpc : t.pc = pc) (hft : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hgd : guardHolds t ins.guard = .ok false)
    (hrest : execPath Assumptions.all L g rest (PTX.next t) = some t') :
    execPath Assumptions.all L g ((pc, ins) :: rest) t = some t' := by
  rcases t with ⟨tpc, regs, cf, sub, acc, fault⟩
  simp only at hpc hft hsub hacc; subst hpc hft hsub hacc
  simp only [execPath, ↓reduceIte, execInstr, hgd, PTX.skip, Option.bind]
  simpa [PTX.next] using hrest

private theorem ptAux_frame {p : Params} {L : Launch} {g w : Nat} {v : V} {per : Per} {half : Bool}
    {t t' : TState}
    (h : SetupRegs p L g v t ∧
      (half → SzReady (pk per false) (if per = .prime then lenPrime L g v else v.len) 16 t) ∧
      (per = .prime ∧ half → t.regs (dstRegAt 538) = some (.pred (not14 w)) ∧
        t.regs (dstRegAt 675) = some (w32 v.bq0)) ∧
      (per = .warm → WarmRegs L g w v t) ∧
      (per = .warm ∧ ¬ half → t.regs (dstRegAt 958) = some (w32 (add32 (sbW L) (shl v.slot 3)))) ∧
      (per = .warm ∧ half → t.regs (dstRegAt 1140) = some (w32 (nslot v.slot)) ∧
        t.regs (dstRegAt 1204) = some (w32 (add32 (sbW L) (shl (nslot v.slot) 3))) ∧
        t.regs (dstRegAt 1142) = some (w32 (npar v.slot v.par))) ∧
      (per = .steady → SteadyRegs p L g v t) ∧
      (per = .steady ∧ ¬ half →
        t.regs (dstRegAt 1428) = some (w32 (add32 (sbW L) (shl v.slot 3)))) ∧
      (per = .steady ∧ half → t.regs (dstRegAt 1605) = some (w32 (nslot v.slot)) ∧
        t.regs (dstRegAt 1609) = some (w32 (add32 (sbW L) (shl (nslot v.slot) 3))) ∧
        t.regs (dstRegAt 1607) = some (w32 (npar v.slot v.par)) ∧ SteadyRowRegs L g t))
    (hfix : ∀ r ∈ packetFixedRegs, t'.regs r = t.regs r)
    (hsz : half → ∀ j : Fin 16,
      t'.regs (cpAsyncSzAt (cpPc (pk per false) j)) =
      t.regs (cpAsyncSzAt (cpPc (pk per false) j))) :
    SetupRegs p L g v t' ∧
    (half → SzReady (pk per false) (if per = .prime then lenPrime L g v else v.len) 16 t') ∧
    (per = .prime ∧ half → t'.regs (dstRegAt 538) = some (.pred (not14 w)) ∧
      t'.regs (dstRegAt 675) = some (w32 v.bq0)) ∧
    (per = .warm → WarmRegs L g w v t') ∧
    (per = .warm ∧ ¬ half → t'.regs (dstRegAt 958) = some (w32 (add32 (sbW L) (shl v.slot 3)))) ∧
    (per = .warm ∧ half → t'.regs (dstRegAt 1140) = some (w32 (nslot v.slot)) ∧
      t'.regs (dstRegAt 1204) = some (w32 (add32 (sbW L) (shl (nslot v.slot) 3))) ∧
      t'.regs (dstRegAt 1142) = some (w32 (npar v.slot v.par))) ∧
    (per = .steady → SteadyRegs p L g v t') ∧
    (per = .steady ∧ ¬ half → t'.regs (dstRegAt 1428) = some (w32 (add32 (sbW L) (shl v.slot 3)))) ∧
    (per = .steady ∧ half → t'.regs (dstRegAt 1605) = some (w32 (nslot v.slot)) ∧
      t'.regs (dstRegAt 1609) = some (w32 (add32 (sbW L) (shl (nslot v.slot) 3))) ∧
      t'.regs (dstRegAt 1607) = some (w32 (npar v.slot v.par)) ∧ SteadyRowRegs L g t') := by
  refine ⟨setupRegs_frame h.1 (fun r hr => hfix r (by simp [packetFixedRegs, hr])),
    fun hh => szReady_frame (h.2.1 hh) (fun j _ => hsz hh j),
    fun hp => ⟨(hfix _ (by simp [packetFixedRegs])).trans (h.2.2.1 hp).1,
      (hfix _ (by simp [packetFixedRegs])).trans (h.2.2.1 hp).2⟩,
    fun hw => warmRegs_frame (h.2.2.2.1 hw) hfix,
    fun hw => (hfix _ (by simp [packetFixedRegs])).trans (h.2.2.2.2.1 hw),
    fun hw => ⟨(hfix _ (by simp [packetFixedRegs])).trans (h.2.2.2.2.2.1 hw).1,
      (hfix _ (by simp [packetFixedRegs])).trans (h.2.2.2.2.2.1 hw).2.1,
      (hfix _ (by simp [packetFixedRegs])).trans (h.2.2.2.2.2.1 hw).2.2⟩,
    fun hs => steadyRegs_frame (h.2.2.2.2.2.2.1 hs) hfix,
    fun hs => (hfix _ (by simp [packetFixedRegs])).trans (h.2.2.2.2.2.2.2.1 hs),
    fun hs => ⟨(hfix _ (by simp [packetFixedRegs])).trans (h.2.2.2.2.2.2.2.2 hs).1,
      (hfix _ (by simp [packetFixedRegs])).trans (h.2.2.2.2.2.2.2.2 hs).2.1,
      (hfix _ (by simp [packetFixedRegs])).trans (h.2.2.2.2.2.2.2.2 hs).2.2.1,
      steadyRowRegs_frame (h.2.2.2.2.2.2.2.2 hs).2.2.2 hfix⟩⟩




private theorem p72_ne_of_mem {l : List Nat} {r x : Nat} (hx : l.contains x = false) (hr : r ∈ l) :
    r ≠ x := fun h => not_mem_of_contains_false hx (h ▸ hr)

private theorem p72_ite_mem {c : Prop} [Decidable c] {a b : Nat} {l : List Nat} (ha : a ∈ l)
    (hb : b ∈ l) : (if c then a else b) ∈ l := by
  split
  · exact ha
  · exact hb

private theorem ptP_chk :
    (List.finRange 6).all (fun k =>
      let b := ptPPc k.val
      match s01Instr b, s01Instr (b + 1) with
      | some ⟨none, .mem a⟩,
        some ⟨none, .int ⟨.add, .int .s 64, false, [some dA], [.reg rLb, .reg rA]⟩⟩ =>
        a.rule == some .threadAccess &&
        a.kind == .load && a.space == some .local && a.sem == .weak && a.nc == false &&
        a.elem == .int .s 32 && a.vec == 1 && a.ext == .sign 64 && a.hints == {} &&
        a.addr == ⟨.reg (dstRegAt (b - 1)) 64, 0⟩ && a.dsts.length == 1 &&
        a.regs.length == 1 &&
        rLb == dstRegAt 22 && rA == dstRegAt (b - 2) && dA == dstRegAt (b + 1) &&
        decide (b + 2 < 1907) &&
        ([dstRegAt b, dA] : List Nat).all (fun r =>
          !packetFixedRegs.contains r &&
          r != dstRegAt (b - 5) && r != dstRegAt (b - 3) && r != dstRegAt (b - 2) &&
          r != dstRegAt (b - 1) &&
          (if k.val % 2 = 1 then
            (List.finRange 16).all (fun j => r != cpAsyncSzAt (cpPc (k.val - 1) j))
           else true)) &&
        dA != dstRegAt b
      | _, _ => false) = true := by
  decide +kernel

private theorem stepAt_ptP {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {per : Per} {half : Bool} {it : Fin 2} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.ptP per half it, v, k⟩ := by
  have hok := List.all_eq_true.mp ptP_chk (pkFin per half) (List.mem_finRange _)
  dsimp only at hok
  split at hok
  · rename_i a dA rLb rA hld hadd
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true',
      List.all_cons, List.all_nil, Bool.and_true] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrule, hak⟩, has⟩, hsem⟩, hnc⟩, helem⟩, hvec⟩, hext⟩, hhints⟩,
      haddr⟩, hdlen⟩, hrlen⟩, hrLb⟩, hrA⟩, hdA⟩, hlt⟩, ⟨hfr0, hfr1⟩⟩, hdA_ne⟩ := hok
    simp only [pkFin] at haddr hrA hdA hlt hfr0 hfr1 hdA_ne
    have hck : kernel.code[(Site.ptP per half it).pc]? = some ⟨none, .mem a⟩ := s01_code hld
    have hreg_a : a.regs = [dstRegAt (ptPPc (pk per half))] := by
      cases hr : a.regs with
      | nil => simp [hr] at hrlen
      | cons d tl =>
        cases tl with
        | cons _ _ => simp [hr] at hrlen
        | nil =>
          have hd : dstRegAt (ptPPc (pk per half)) = d := by
            unfold dstRegAt
            rw [show kernel.code[ptPPc (pk per half)]? = some ⟨none, .mem a⟩ from hck]
            cases hd0 : a.dsts with
            | nil => simp [hd0] at hdlen
            | cons x xs =>
              cases xs with
              | cons _ _ => simp [hd0] at hdlen
              | nil =>
                cases x with
                | none => simp [MemAccess.regs, hd0] at hr
                | some r0 =>
                  simp [MemAccess.regs, hd0] at hr
                  simp [hd0, hr]
          rw [hd]
    refine sAt_of_post (hcode := hck) (by simp [Op.isLocal, hak, has]) rfl
      fun {t e u} hat hinv hf => ?_
    have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
    have hsub : t.sub = 0 := by simpa [hk0] using hat.2.2.1
    have hacc : t.acc = [] := by simpa [hk0, accOf] using hat.2.2.2.1
    have hpt := hat.2.2.2.2.2.2.1
    have hloc_reg : t.regs (dstRegAt (ptPPc (pk per half) - 1)) =
        some (w64 (add64 (lb L 96) (shl64 (m64 it.val) 2))) := hpt.2.2.2.1
    have hloc : accessLoc L g t a =
        .ok ⟨.local, g, (add64 (lb L 96) (shl64 (m64 it.val) 2)).toNat⟩ := by
      rw [accessLoc_local_reg has (by rw [haddr]) (readBits_of_reg hloc_reg)]
      simp [haddr, wrapAddr, add64, r64, Core.truncBits_64]
    have hal : (add64 (lb L 96) (shl64 (m64 it.val) 2)).toNat % (a.elem.width / 8 * a.vec) = 0 := by
      rw [helem, hvec]; dsimp only [DType.width]
      have hlb := hp.localMemory.1
      have h0 : (shl64 (BitVec.ofInt 64 0) 2).toNat = 0 := by decide
      have h1 : (shl64 (BitVec.ofInt 64 1) 2).toNat = 4 := by decide
      fin_cases it
      · simp only [Nat.cast_zero, add64, lb, r64, Core.truncBits_64,
          BitVec.toNat_add, BitVec.toNat_ofNat, h0]; omega
      · simp only [Nat.cast_one, add64, lb, r64, Core.truncBits_64,
          BitVec.toNat_add, BitVec.toNat_ofNat, h1]; omega
    have htmpl := tmpl_load_local_ext (A := Assumptions.all) hck hck has
      hrule hak hsem hnc hloc
      (by rw [hhints, hvec, helem]; decide) (by simp [helem, DType.width]) hal
    rw [htmpl] at hf
    obtain ⟨bs, -, he, ho⟩ := hf
    simp only [afterAccessLoad, hsub, hacc, helem, hext, hreg_a, DType.width,
      List.length_singleton, Nat.zero_add, Nat.lt_irrefl, ↓reduceIte,
      Option.some.injEq] at ho
    cases hreb : rebuild 3 bs with
    | error err =>
      simp only [hreb, bind, Except.bind] at ho
      subst ho
      exact PostS.fault (by simp [code, succ, he, hreb]) rfl
    | ok val =>
      simp only [hreb, bind, Except.bind] at ho
      cases val with
      | bits bw x =>
        by_cases hbw : bw = 32
        · subst hbw
          have hext_eq : extendLoaded (.sign 64) 32 (Value.bits 32 x) = .ok (w64 (sx32 x)) := by
            simp [extendLoaded, MemExt.extendBits, sx32, w64, pure, Except.pure,
              Core.truncBits_64, Value.bitPattern]
          rw [hext_eq] at ho
          have hu_eq : u = PTX.next (setReg t (dstRegAt (ptPPc (pk per half))) (w64 (sx32 x))) := by
            rcases t with ⟨tpc, tregs, tcf, tsub, tacc, tfault⟩
            simp only at hsub hacc; have hft := hat.2.1; simp only at hft; subst hsub hacc hft
            simpa [setRegs, setReg, PTX.next] using ho
          subst hu_eq
          let dP := dstRegAt (ptPPc (pk per half))
          let t0 := PTX.next (setReg t dP (w64 (sx32 x)))
          let t1 := PTX.next (setReg t0 dA (w64 (add64 (lb L 64) (shl64 (m64 it.val) 2))))
          let insA : Instr := ⟨none, .int ⟨.add, .int .s 64, false, [some dA],
            [.reg rLb, .reg rA]⟩⟩
          have htbl : checkCodeTable kernel [(ptPPc (pk per half) + 1, insA)] :=
            checkCodeTable_cons (s01_code hadd) checkCodeTable_nil
          have ht0_lb : t0.regs rLb = some (w64 (lb L 64)) := by
            rw [next_regs, setReg_regs_ne (p72_ne_of_mem hfr0.1.1.1.1.1
              (by rw [hrLb]; decide +kernel))]
            rw [hrLb]; simpa [lb, b64, w64] using hat.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1
          have ht0_a : t0.regs rA = some (w64 (shl64 (m64 it.val) 2)) := by
            rw [next_regs, setReg_regs_ne (by rw [hrA]; exact hfr0.1.1.2.symm), hrA]
            exact hpt.2.2.1
          have hlt' : ptPPc (pk per half) + 2 < 1907 := of_decide_eq_true hlt
          have hexec : execPath Assumptions.all L g [(ptPPc (pk per half) + 1, insA)] t0 =
              some t1 :=
            execPath_one_local (by simp [t0, PTX.next, setReg, hat.1, Site.pc]) hat.2.1
              rfl rfl (by omega) (execLocal_add_s64 ht0_lb ht0_a)
          have hwr : ∀ r, r ≠ dP → r ≠ dA → t1.regs r = t.regs r := fun r h1 h2 => by
            simp only [t1, t0, next_regs, setReg_regs_ne h2, setReg_regs_ne h1]
          have hfix : ∀ r ∈ packetFixedRegs, t1.regs r = t.regs r := fun r hr =>
            hwr r (p72_ne_of_mem hfr0.1.1.1.1.1 hr)
              (p72_ne_of_mem hfr1.1.1.1.1.1 hr)
          have hsz : half → ∀ j : Fin 16,
              t1.regs (cpAsyncSzAt (cpPc (pk per false) j)) =
              t.regs (cpAsyncSzAt (cpPc (pk per false) j)) := by
            intro hh j
            have hodd : pk per half % 2 = 1 := by cases per <;> simp [pk, hh]
            have hpk_eq : pk per half - 1 = pk per false := by cases per <;> simp [pk, hh]
            simp only [hodd, ↓reduceIte, hpk_eq] at hfr0 hfr1
            have h0 := List.all_eq_true.mp hfr0.2 j (List.mem_finRange _)
            have h1 := List.all_eq_true.mp hfr1.2 j (List.mem_finRange _)
            simp only [bne_iff_ne] at h0 h1
            exact hwr _ h0.symm h1.symm
          have haux := ptAux_frame ⟨hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.2⟩ hfix hsz
          refine PostS.lands (d' := D.mk' (.ptR per half it) { v with lp := x })
            (by simp [code, succ, he, hreb, word32]) htbl ⟨t1, hexec, ?_, .inl rfl⟩
          refine ⟨by simp only [t1, t0, PTX.next, setReg, hat.1, Site.pc],
            hat.2.1, by simp [t1, t0, PTX.next, setReg, hsub],
            by simp [t1, t0, PTX.next, setReg, hacc, accOf],
            startRegs_frame hat.2.2.2.2.1
              (fun r hr => hfix r (by simp [packetFixedRegs, hr])),
            haux.1, ?_, haux.2⟩
          refine ⟨(hwr _ hfr0.1.1.1.1.2.symm hfr1.1.1.1.1.2.symm).trans hpt.1,
            (hwr _ hfr0.1.1.1.2.symm hfr1.1.1.1.2.symm).trans hpt.2.1,
            (hwr _ hfr0.1.1.2.symm hfr1.1.1.2.symm).trans hpt.2.2.1,
            (hwr _ hfr0.1.2.symm hfr1.1.2.symm).trans hpt.2.2.2.1,
            fun _ => ⟨by
              rw [next_regs, setReg_regs_ne hdA_ne.symm, next_regs, setReg_regs_eq],
              by rw [← hdA, next_regs, setReg_regs_eq]⟩,
            fun h2 => by omega⟩
        · exact PostS.stop (by simp [code, succ, he, hreb, word32, hbw])
      | _ => exact PostS.stop (by simp [code, succ, he, hreb, word32])
  · contradiction

private theorem ptR_chk :
    (List.finRange 6).all (fun k =>
      let b := ptPPc k.val
      let rPg := if k.val % 2 = 0 then dstRegAt 1 else dstRegAt 6
      let rRw := if k.val % 2 = 0 then dstRegAt 3 else dstRegAt 8
      let rBs := if k.val % 2 = 0 then dstRegAt 435 else dstRegAt 438
      let rDs := if k.val = 2 ∨ k.val = 4 then dstRegAt 21 else dstRegAt 20
      match s01Instr (b + 2), s01Instr (b + 3), s01Instr (b + 4), s01Instr (b + 5),
            s01Instr (b + 6), s01Instr (b + 7), s01Instr (b + 8) with
      | some ⟨none, .mem a⟩,
        some ⟨none, .int ⟨.mul .lo, .int .s 64, false, [some d1], [.reg r1a, .reg r1b]⟩⟩,
        some ⟨none, .int ⟨.mad .lo, .int .s 64, false, [some d2], [.reg r2a, .reg r2b, .reg r2c]⟩⟩,
        some ⟨none, .int ⟨.shl, .int .b 64, false, [some d3], [.reg r3a, .imm 1]⟩⟩,
        some ⟨none, .int ⟨.add, .int .s 64, false, [some d4], [.reg r4a, .reg r4b]⟩⟩,
        some ⟨none, .int ⟨.shl, .int .b 64, false, [some d5], [.reg r5a, .imm 3]⟩⟩,
        some ⟨none, .int ⟨.add, .int .s 64, false, [some d6], [.reg r6a, .reg r6b]⟩⟩ =>
        let dR := dstRegAt (b + 2)
        a.rule == some .threadAccess && a.kind == .load && a.space == some .local &&
        a.sem == .weak && a.nc == false &&
        a.elem == .int .s 32 && a.vec == 1 && a.ext == .sign 64 && a.hints == {} &&
        a.addr == ⟨.reg (dstRegAt (b + 1)) 64, 0⟩ && a.dsts.length == 1 &&
        a.regs.length == 1 &&
        r1a == rPg && r1b == dstRegAt b &&
        r2a == rRw && r2b == dR && r2c == d1 &&
        r3a == d2 && r4a == rBs && r4b == d3 && d4 == dstRegAt (b + 6) &&
        r5a == dstRegAt (b - 5) && r6a == rDs && r6b == d5 && d6 == dstRegAt (b + 8) &&
        decide (b + 9 < 1907) &&
        d1 != dR && d4 != dR && d5 != d4 && d6 != d4 && d6 != dR &&
        d2 != dR && d3 != dR && d5 != dR &&
        ([dR, d1, d2, d3, d4, d5, d6] : List Nat).all (fun r =>
          !packetFixedRegs.contains r &&
          r != dstRegAt (b - 5) && r != dstRegAt (b - 3) && r != dstRegAt (b - 2) &&
          r != dstRegAt (b - 1) && r != dstRegAt b && r != dstRegAt (b + 1) &&
          (if k.val % 2 = 1 then
            (List.finRange 16).all (fun j => r != cpAsyncSzAt (cpPc (k.val - 1) j))
           else true))
      | _, _, _, _, _, _, _ => false) = true := by
  decide +kernel

private theorem stepAt_ptR {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {per : Per} {half : Bool} {it : Fin 2} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.ptR per half it, v, k⟩ := by
  have hok := List.all_eq_true.mp ptR_chk (pkFin per half) (List.mem_finRange _)
  dsimp only at hok
  split at hok
  · rename_i a d1 r1a r1b d2 r2a r2b r2c d3 r3a d4 r4a r4b d5 r5a d6 r6a r6b
      hld hm1 hm2 hs1 ha1 hs2 ha2
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true',
      List.all_cons, List.all_nil, Bool.and_true] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrule, hak⟩, has⟩, hsem⟩, hnc⟩, helem⟩, hvec⟩, hext⟩,
      hhints⟩, haddr⟩, hdlen⟩, hrlen⟩, hr1a⟩, hr1b⟩, hr2a⟩, hr2b⟩, hr2c⟩, hr3a⟩, hr4a⟩, hr4b⟩,
      hd4⟩, hr5a⟩, hr6a⟩, hr6b⟩, hd6⟩, hlt⟩, hd1R⟩, hd4R⟩, hd54⟩, hd64⟩, hd6R⟩, hd2R⟩, hd3R⟩,
      hd5R⟩, ⟨hfrR, hfr1, hfr2, hfr3, hfr4, hfr5, hfr6⟩⟩ := hok
    simp only [pkFin] at haddr hr1a hr1b hr2a hr2b hr4a hd4 hr5a hr6a hd6 hlt hd1R hd4R hd54
    simp only [pkFin] at hd64 hd6R hd2R hd3R hd5R hfrR hfr1 hfr2 hfr3 hfr4 hfr5 hfr6
    have hck : kernel.code[(Site.ptR per half it).pc]? = some ⟨none, .mem a⟩ := s01_code hld
    have hreg_a : a.regs = [dstRegAt (ptPPc (pk per half) + 2)] := by
      cases hr : a.regs with
      | nil => simp [hr] at hrlen
      | cons d tl =>
        cases tl with
        | cons _ _ => simp [hr] at hrlen
        | nil =>
          have hd : dstRegAt (ptPPc (pk per half) + 2) = d := by
            unfold dstRegAt
            rw [show kernel.code[ptPPc (pk per half) + 2]? = some ⟨none, .mem a⟩ from hck]
            cases hd0 : a.dsts with
            | nil => simp [hd0] at hdlen
            | cons x xs =>
              cases xs with
              | cons _ _ => simp [hd0] at hdlen
              | nil =>
                cases x with
                | none => simp [MemAccess.regs, hd0] at hr
                | some r0 =>
                  simp [MemAccess.regs, hd0] at hr
                  simp [hd0, hr]
          rw [hd]
    refine sAt_of_post (hcode := hck) (by simp [Op.isLocal, hak, has]) rfl
      fun {t e u} hat hinv hf => ?_
    have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
    have hsub : t.sub = 0 := by simpa [hk0] using hat.2.2.1
    have hacc : t.acc = [] := by simpa [hk0, accOf] using hat.2.2.2.1
    have hpt := hat.2.2.2.2.2.2.1
    have hloc_reg : t.regs (dstRegAt (ptPPc (pk per half) + 1)) =
        some (w64 (add64 (lb L 64) (shl64 (m64 it.val) 2))) := (hpt.2.2.2.2.1 (by omega)).2
    have hloc : accessLoc L g t a =
        .ok ⟨.local, g, (add64 (lb L 64) (shl64 (m64 it.val) 2)).toNat⟩ := by
      rw [accessLoc_local_reg has (by rw [haddr]) (readBits_of_reg hloc_reg)]
      simp [haddr, wrapAddr, add64, r64, Core.truncBits_64]
    have hal : (add64 (lb L 64) (shl64 (m64 it.val) 2)).toNat % (a.elem.width / 8 * a.vec) = 0 := by
      rw [helem, hvec]; dsimp only [DType.width]
      have hlb := hp.localMemory.1
      have h0 : (shl64 (BitVec.ofInt 64 0) 2).toNat = 0 := by decide
      have h1 : (shl64 (BitVec.ofInt 64 1) 2).toNat = 4 := by decide
      fin_cases it
      · simp only [Nat.cast_zero, add64, lb, r64, Core.truncBits_64,
          BitVec.toNat_add, BitVec.toNat_ofNat, h0]; omega
      · simp only [Nat.cast_one, add64, lb, r64, Core.truncBits_64,
          BitVec.toNat_add, BitVec.toNat_ofNat, h1]; omega
    have htmpl := tmpl_load_local_ext (A := Assumptions.all) hck hck has
      hrule hak hsem hnc hloc
      (by rw [hhints, hvec, helem]; decide) (by simp [helem, DType.width]) hal
    rw [htmpl] at hf
    obtain ⟨bs, -, he, ho⟩ := hf
    simp only [afterAccessLoad, hsub, hacc, helem, hext, hreg_a, DType.width,
      List.length_singleton, Nat.zero_add, Nat.lt_irrefl, ↓reduceIte,
      Option.some.injEq] at ho
    cases hreb : rebuild 3 bs with
    | error err =>
      simp only [hreb, bind, Except.bind] at ho
      subst ho
      exact PostS.fault (by simp [code, succ, he, hreb]) rfl
    | ok val =>
      simp only [hreb, bind, Except.bind] at ho
      cases val with
      | bits bw x =>
        by_cases hbw : bw = 32
        · subst hbw
          have hext_eq : extendLoaded (.sign 64) 32 (Value.bits 32 x) = .ok (w64 (sx32 x)) := by
            simp [extendLoaded, MemExt.extendBits, sx32, w64, pure, Except.pure,
              Core.truncBits_64, Value.bitPattern]
          rw [hext_eq] at ho
          have hu_eq :
              u = PTX.next (setReg t (dstRegAt (ptPPc (pk per half) + 2)) (w64 (sx32 x))) := by
            rcases t with ⟨tpc, tregs, tcf, tsub, tacc, tfault⟩
            simp only at hsub hacc; have hft := hat.2.1; simp only at hft; subst hsub hacc hft
            simpa [setRegs, setReg, PTX.next] using ho
          subst hu_eq
          let b := ptPPc (pk per half)
          let dR := dstRegAt (b + 2)
          let lay := if pk per half % 2 = 0 then p.kLayout else p.vLayout
          let base := if pk per half % 2 = 0 then v.su.rd12 else v.su.rd13
          let dst := if pk per half = 2 ∨ pk per half = 4 then lb L 32 else lb L 0
          let v1 := mul64 (BitVec.ofNat 64 lay.pageStride) (sx32 v.lp)
          let v2 := mad64 (BitVec.ofNat 64 lay.rowStride) (sx32 x) v1
          let v3 := shl64 v2 1
          let v4 := add64 base v3
          let v5 := shl64 (m64 it.val) 3
          let v6 := add64 dst v5
          let t0 := PTX.next (setReg t dR (w64 (sx32 x)))
          let t1 := PTX.next (setReg t0 d1 (w64 v1))
          let t2 := PTX.next (setReg t1 d2 (w64 v2))
          let t3 := PTX.next (setReg t2 d3 (w64 v3))
          let t4 := PTX.next (setReg t3 d4 (w64 v4))
          let t5 := PTX.next (setReg t4 d5 (w64 v5))
          let t6 := PTX.next (setReg t5 d6 (w64 v6))
          let i1 : Instr := ⟨none, .int ⟨.mul .lo, .int .s 64, false, [some d1],
            [.reg r1a, .reg r1b]⟩⟩
          let i2 : Instr := ⟨none, .int ⟨.mad .lo, .int .s 64, false, [some d2],
            [.reg r2a, .reg r2b, .reg r2c]⟩⟩
          let i3 : Instr := ⟨none, .int ⟨.shl, .int .b 64, false, [some d3], [.reg r3a, .imm 1]⟩⟩
          let i4 : Instr := ⟨none, .int ⟨.add, .int .s 64, false, [some d4],
            [.reg r4a, .reg r4b]⟩⟩
          let i5 : Instr := ⟨none, .int ⟨.shl, .int .b 64, false, [some d5], [.reg r5a, .imm 3]⟩⟩
          let i6 : Instr := ⟨none, .int ⟨.add, .int .s 64, false, [some d6],
            [.reg r6a, .reg r6b]⟩⟩
          have htbl : checkCodeTable kernel
              [(b + 3, i1), (b + 4, i2), (b + 5, i3), (b + 6, i4), (b + 7, i5), (b + 8, i6)] :=
            checkCodeTable_cons (s01_code hm1)
              (checkCodeTable_cons (s01_code hm2)
                (checkCodeTable_cons (s01_code hs1)
                  (checkCodeTable_cons (s01_code ha1)
                    (checkCodeTable_cons (s01_code hs2)
                      (checkCodeTable_cons (s01_code ha2) checkCodeTable_nil)))))
          have hr1a_mem : r1a ∈ packetFixedRegs := by
            rw [hr1a]; exact p72_ite_mem (by decide +kernel) (by decide +kernel)
          have hr2a_mem : r2a ∈ packetFixedRegs := by
            rw [hr2a]; exact p72_ite_mem (by decide +kernel) (by decide +kernel)
          have hr4a_mem : r4a ∈ packetFixedRegs := by
            rw [hr4a]; exact p72_ite_mem (by decide +kernel) (by decide +kernel)
          have hr6a_mem : r6a ∈ packetFixedRegs := by
            rw [hr6a]; exact p72_ite_mem (by decide +kernel) (by decide +kernel)
          have hlt' : b + 9 < 1907 := of_decide_eq_true hlt
          have ht0_1a : t0.regs r1a = some (w64 (BitVec.ofNat 64 lay.pageStride)) := by
            rw [next_regs, setReg_regs_ne (p72_ne_of_mem hfrR.1.1.1.1.1.1.1 hr1a_mem), hr1a]
            by_cases hc : pk per half % 2 = 0
            · simp only [lay, hc, ↓reduceIte]
              simpa [lb, b64, w64] using
                hat.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            · simp only [lay, hc, ↓reduceIte]
              simpa [lb, b64, w64] using
                hat.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have ht0_1b : t0.regs r1b = some (w64 (sx32 v.lp)) := by
            rw [next_regs, setReg_regs_ne (by rw [hr1b]; exact hfrR.1.1.2.symm), hr1b]
            exact (hpt.2.2.2.2.1 (by omega)).1
          have ht1_2a : t1.regs r2a = some (w64 (BitVec.ofNat 64 lay.rowStride)) := by
            rw [next_regs, setReg_regs_ne (p72_ne_of_mem hfr1.1.1.1.1.1.1.1 hr2a_mem),
              next_regs, setReg_regs_ne
              (p72_ne_of_mem hfrR.1.1.1.1.1.1.1 hr2a_mem), hr2a]
            by_cases hc : pk per half % 2 = 0
            · simp only [lay, hc, ↓reduceIte]
              simpa [lb, b64, w64] using
                hat.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            · simp only [lay, hc, ↓reduceIte]
              simpa [lb, b64, w64] using
                hat.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have ht1_2b : t1.regs r2b = some (w64 (sx32 x)) := by
            rw [hr2b, next_regs, setReg_regs_ne hd1R.symm, next_regs, setReg_regs_eq]
          have ht1_2c : t1.regs r2c = some (w64 v1) := by
            rw [hr2c, next_regs, setReg_regs_eq]
          have ht2_3a : t2.regs r3a = some (w64 v2) := by
            rw [hr3a, next_regs, setReg_regs_eq]
          have ht3_4a : t3.regs r4a = some (w64 base) := by
            rw [next_regs, setReg_regs_ne (p72_ne_of_mem hfr3.1.1.1.1.1.1.1 hr4a_mem),
              next_regs, setReg_regs_ne
              (p72_ne_of_mem hfr2.1.1.1.1.1.1.1 hr4a_mem),
              next_regs, setReg_regs_ne (p72_ne_of_mem hfr1.1.1.1.1.1.1.1 hr4a_mem),
              next_regs, setReg_regs_ne (p72_ne_of_mem hfrR.1.1.1.1.1.1.1 hr4a_mem), hr4a]
            by_cases hc : pk per half % 2 = 0
            · simp only [base, hc, ↓reduceIte]
              simpa [lb, b64, w64] using
                hat.2.2.2.2.2.1.2.2.2.2.2.2.1
            · simp only [base, hc, ↓reduceIte]
              simpa [lb, b64, w64] using
                hat.2.2.2.2.2.1.2.2.2.2.2.2.2.1
          have ht3_4b : t3.regs r4b = some (w64 v3) := by
            rw [hr4b, next_regs, setReg_regs_eq]
          have ht4_5a : t4.regs r5a = some (w64 (m64 it.val)) := by
            rw [hr5a, next_regs, setReg_regs_ne hfr4.1.1.1.1.1.1.2.symm,
              next_regs, setReg_regs_ne hfr3.1.1.1.1.1.1.2.symm,
              next_regs, setReg_regs_ne hfr2.1.1.1.1.1.1.2.symm,
              next_regs, setReg_regs_ne hfr1.1.1.1.1.1.1.2.symm,
              next_regs, setReg_regs_ne hfrR.1.1.1.1.1.1.2.symm]
            exact hpt.1
          have ht5_6a : t5.regs r6a = some (w64 dst) := by
            rw [next_regs, setReg_regs_ne (p72_ne_of_mem hfr5.1.1.1.1.1.1.1 hr6a_mem),
              next_regs, setReg_regs_ne (p72_ne_of_mem hfr4.1.1.1.1.1.1.1 hr6a_mem),
              next_regs, setReg_regs_ne (p72_ne_of_mem hfr3.1.1.1.1.1.1.1 hr6a_mem),
              next_regs, setReg_regs_ne (p72_ne_of_mem hfr2.1.1.1.1.1.1.1 hr6a_mem),
              next_regs, setReg_regs_ne (p72_ne_of_mem hfr1.1.1.1.1.1.1.1 hr6a_mem),
              next_regs, setReg_regs_ne (p72_ne_of_mem hfrR.1.1.1.1.1.1.1 hr6a_mem), hr6a]
            by_cases hc : pk per half = 2 ∨ pk per half = 4
            · simp only [dst, hc, ↓reduceIte]
              simpa [lb, b64, w64] using
                hat.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1
            · simp only [dst, hc, ↓reduceIte]
              simpa [lb, b64, w64] using
                hat.2.2.2.2.1.2.2.2.2.2.2.2.2.1
          have ht5_6b : t5.regs r6b = some (w64 v5) := by
            rw [hr6b, next_regs, setReg_regs_eq]
          have hexec : execPath Assumptions.all L g
              [(b + 3, i1), (b + 4, i2), (b + 5, i3), (b + 6, i4), (b + 7, i5), (b + 8, i6)] t0 =
              some t6 :=
            execPath_cons_local (by simp [t0, b, PTX.next, setReg, hat.1, Site.pc]) hat.2.1
              rfl rfl (by omega) (execLocal_mul_lo_s64 ht0_1a ht0_1b)
              (execPath_cons_local (by simp [t0, b, PTX.next, setReg, hat.1, Site.pc]) hat.2.1
                rfl rfl (by omega) (execLocal_mad_lo_s64 ht1_2a ht1_2b ht1_2c)
                (execPath_cons_local (by simp [t0, b, PTX.next, setReg, hat.1, Site.pc])
                  hat.2.1 rfl rfl (by omega) (execLocal_shl_b64 (n := 1) ht2_3a)
                  (execPath_cons_local (by simp [t0, b, PTX.next, setReg, hat.1,
                    Site.pc]) hat.2.1 rfl rfl (by omega) (execLocal_add_s64 ht3_4a ht3_4b)
                    (execPath_cons_local (by simp [t0, b, PTX.next, setReg, hat.1,
                      Site.pc]) hat.2.1 rfl rfl (by omega) (execLocal_shl_b64 (n := 3) ht4_5a)
                      (execPath_one_local (by simp [t0, b, PTX.next, setReg,
                        hat.1, Site.pc]) hat.2.1 rfl rfl (by omega)
                        (execLocal_add_s64 ht5_6a ht5_6b))))))
          have hwr : ∀ r, r ≠ dR → r ≠ d1 → r ≠ d2 → r ≠ d3 → r ≠ d4 → r ≠ d5 → r ≠ d6 →
              t6.regs r = t.regs r := fun r h0 h1 h2 h3 h4 h5 h6 => by
            simp only [t6, t5, t4, t3, t2, t1, t0, next_regs, setReg_regs_ne h6, setReg_regs_ne h5,
              setReg_regs_ne h4, setReg_regs_ne h3, setReg_regs_ne h2, setReg_regs_ne h1,
              setReg_regs_ne h0]
          have hfix : ∀ r ∈ packetFixedRegs, t6.regs r = t.regs r := fun r hr =>
            hwr r (p72_ne_of_mem hfrR.1.1.1.1.1.1.1 hr)
              (p72_ne_of_mem hfr1.1.1.1.1.1.1.1 hr)
              (p72_ne_of_mem hfr2.1.1.1.1.1.1.1 hr)
              (p72_ne_of_mem hfr3.1.1.1.1.1.1.1 hr)
              (p72_ne_of_mem hfr4.1.1.1.1.1.1.1 hr)
              (p72_ne_of_mem hfr5.1.1.1.1.1.1.1 hr)
              (p72_ne_of_mem hfr6.1.1.1.1.1.1.1 hr)
          have hsz : half → ∀ j : Fin 16,
              t6.regs (cpAsyncSzAt (cpPc (pk per false) j)) =
              t.regs (cpAsyncSzAt (cpPc (pk per false) j)) := by
            intro hh j
            have hodd : pk per half % 2 = 1 := by cases per <;> simp [pk, hh]
            have hpk_eq : pk per half - 1 = pk per false := by cases per <;> simp [pk, hh]
            simp only [hodd, ↓reduceIte, hpk_eq] at hfrR hfr1 hfr2 hfr3 hfr4 hfr5 hfr6
            have h0 := List.all_eq_true.mp hfrR.2 j (List.mem_finRange _)
            have h1 := List.all_eq_true.mp hfr1.2 j (List.mem_finRange _)
            have h2 := List.all_eq_true.mp hfr2.2 j (List.mem_finRange _)
            have h3 := List.all_eq_true.mp hfr3.2 j (List.mem_finRange _)
            have h4 := List.all_eq_true.mp hfr4.2 j (List.mem_finRange _)
            have h5 := List.all_eq_true.mp hfr5.2 j (List.mem_finRange _)
            have h6 := List.all_eq_true.mp hfr6.2 j (List.mem_finRange _)
            simp only [bne_iff_ne] at h0 h1 h2 h3 h4 h5 h6
            exact hwr _ h0.symm h1.symm h2.symm h3.symm h4.symm h5.symm h6.symm
          have haux := ptAux_frame ⟨hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.2⟩ hfix hsz
          refine PostS.lands (d' := D.mk' (.ptS per half it) { v with lr := x })
            (by simp [code, succ, he, hreb, word32]) htbl ⟨t6, hexec, ?_, .inl rfl⟩
          refine ⟨by simp only [t6, t5, t4, t3, t2, t1, t0, PTX.next, setReg, hat.1, Site.pc],
            hat.2.1, by simp [t6, t5, t4, t3, t2, t1, t0, PTX.next, setReg, hsub],
            by simp [t6, t5, t4, t3, t2, t1, t0, PTX.next, setReg, hacc, accOf],
            startRegs_frame hat.2.2.2.2.1
              (fun r hr => hfix r (by simp [packetFixedRegs, hr])),
            haux.1, ?_, haux.2⟩
          refine ⟨(hwr _ hfrR.1.1.1.1.1.1.2.symm hfr1.1.1.1.1.1.1.2.symm hfr2.1.1.1.1.1.1.2.symm
              hfr3.1.1.1.1.1.1.2.symm hfr4.1.1.1.1.1.1.2.symm hfr5.1.1.1.1.1.1.2.symm
              hfr6.1.1.1.1.1.1.2.symm).trans hpt.1,
            (hwr _ hfrR.1.1.1.1.1.2.symm hfr1.1.1.1.1.1.2.symm hfr2.1.1.1.1.1.2.symm
              hfr3.1.1.1.1.1.2.symm hfr4.1.1.1.1.1.2.symm hfr5.1.1.1.1.1.2.symm
              hfr6.1.1.1.1.1.2.symm).trans hpt.2.1,
            (hwr _ hfrR.1.1.1.1.2.symm hfr1.1.1.1.1.2.symm hfr2.1.1.1.1.2.symm hfr3.1.1.1.1.2.symm
              hfr4.1.1.1.1.2.symm hfr5.1.1.1.1.2.symm hfr6.1.1.1.1.2.symm).trans hpt.2.2.1,
            (hwr _ hfrR.1.1.1.2.symm hfr1.1.1.1.2.symm hfr2.1.1.1.2.symm hfr3.1.1.1.2.symm
              hfr4.1.1.1.2.symm hfr5.1.1.1.2.symm hfr6.1.1.1.2.symm).trans hpt.2.2.2.1,
            fun _ => ⟨(hwr _ hfrR.1.1.2.symm hfr1.1.1.2.symm hfr2.1.1.2.symm hfr3.1.1.2.symm
                hfr4.1.1.2.symm hfr5.1.1.2.symm hfr6.1.1.2.symm).trans (hpt.2.2.2.2.1 (by omega)).1,
              (hwr _ hfrR.1.2.symm hfr1.1.2.symm hfr2.1.2.symm hfr3.1.2.symm hfr4.1.2.symm
                hfr5.1.2.symm hfr6.1.2.symm).trans (hpt.2.2.2.2.1 (by omega)).2⟩,
            fun _ => ⟨by
              simp only [t6, t5, t4, t3, t2, t1, t0, next_regs, setReg_regs_ne hd6R.symm,
                setReg_regs_ne hd5R.symm, setReg_regs_ne hd4R.symm, setReg_regs_ne hd3R.symm,
                setReg_regs_ne hd2R.symm, setReg_regs_ne hd1R.symm]
              exact setReg_regs_eq,
              by
                rw [← hd4]
                simp only [t6, t5, t4, next_regs, setReg_regs_ne hd64.symm,
                  setReg_regs_ne hd54.symm, setReg_regs_eq]
                rfl,
              by rw [← hd6]; exact setReg_regs_eq⟩⟩
        · exact PostS.stop (by simp [code, succ, he, hreb, word32, hbw])
      | _ => exact PostS.stop (by simp [code, succ, he, hreb, word32])
  · contradiction

private theorem slot_chk :
    (List.finRange 6).all (fun k =>
      let sp := slotPc k.val
      let b := ptPPc k.val
      match s01Instr sp, s01Instr (sp + 1), s01Instr (sp + 2), s01Instr (sp + 3),
            s01Instr (sp + 4), s01Instr (sp + 5), s01Instr (sp + 6), s01Instr (sp + 7) with
      | some ⟨none, .mbarWait pOk rAd 0 (.reg rPr) true .cta⟩,
        some ⟨some (pB, false), .bra tgt1 true⟩,
        some ⟨none, .bra tgt2 true⟩,
        some ⟨none, .move ⟨.scalar, .int .b 64, [some dIt], [.imm 0]⟩⟩,
        some ⟨none, .move ⟨.scalar, .pred, [some dTmp], [.imm (-1)]⟩⟩,
        some ⟨none, .move ⟨.scalar, .pred, [some dPr], [.reg rTmp]⟩⟩,
        some ⟨none, .int ⟨.shl, .int .b 64, false, [some dA], [.reg rIt, .imm 2]⟩⟩,
        some ⟨none, .int ⟨.add, .int .s 64, false, [some dAd], [.reg rLb, .reg rA]⟩⟩ =>
        b == sp + 8 && pB == pOk && tgt1 == sp + 3 && tgt2 == sp &&
        rAd == mbarAddrAt sp && rPr == mbarParAt sp &&
        rTmp == dTmp && rIt == dIt && rLb == dstRegAt 23 && rA == dA &&
        dIt == dstRegAt (b - 5) && dPr == dstRegAt (b - 3) &&
        dA == dstRegAt (b - 2) && dAd == dstRegAt (b - 1) &&
        decide (b < 1907) &&
        pOk != rAd && pOk != rPr &&
        dTmp != dIt && dPr != dIt && dA != dIt && dAd != dIt &&
        dA != dPr && dAd != dPr && dAd != dA &&
        ([pOk, dIt, dTmp, dPr, dA, dAd] : List Nat).all (fun r =>
          !packetFixedRegs.contains r &&
          (if k.val % 2 = 1 then
            (List.finRange 16).all (fun j => r != cpAsyncSzAt (cpPc (k.val - 1) j))
           else true))
      | _, _, _, _, _, _, _, _ => false) = true := by
  decide +kernel

private theorem stepAt_slot {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {per : Per} {half : Bool} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.slot per half, v, k⟩ := by
  have hok := List.all_eq_true.mp slot_chk (pkFin per half) (List.mem_finRange _)
  dsimp only at hok
  split at hok
  · rename_i pOk rAd rPr pB tgt1 tgt2 dIt dTmp dPr rTmp dA rIt dAd rLb rA
      hmb hb1 hb2 hm1 hm2 hm3 hs1 ha1
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true',
      List.all_cons, List.all_nil, Bool.and_true] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hb_eq, hpB⟩, htgt1⟩, htgt2⟩, hrAd⟩, hrPr⟩, hrTmp⟩, hrIt⟩,
      hrLb⟩, hrA⟩, hdIt⟩, hdPr⟩, hdA⟩, hdAd⟩, hlt⟩, hpAd⟩, hpPr⟩, hdTI⟩, hdPI⟩, hdAI⟩, hdAdI⟩,
      hdAP⟩, hdAdP⟩, hdAdA⟩, ⟨hfrP, hfrI, hfrT, hfrPr, hfrA, hfrAd⟩⟩ := hok
    simp only [pkFin] at hb_eq htgt1 htgt2 hrAd hrPr hdIt hdPr hdA hdAd hlt
    have hck : kernel.code[(Site.slot per half).pc]? =
        some ⟨none, .mbarWait pOk rAd 0 (.reg rPr) true .cta⟩ := s01_code hmb
    refine sAt_of_post (hcode := hck) rfl rfl fun {t e u} hat hinv hf => ?_
    have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
    have hsub : t.sub = 0 := by simpa [hk0] using hat.2.2.1
    have hacc : t.acc = [] := by simpa [hk0, accOf] using hat.2.2.2.1
    have hsb : (sbW L).toNat % 8 = 0 := sbW_mod8 hp.shared.1
    have hbar_par : ∃ addr parW,
        mbarLoc L g t rAd 0 = .ok (smLoc L g addr 0) ∧
        readBits L g t 32 (.reg rPr) = .ok (truncBits 32 parW) := by
      cases per <;> cases half
      · obtain ⟨ha, hpr⟩ := hat.2.2.2.2.2.2
        refine ⟨addi (sbW L) 56, i32 1, mbarLoc_mod8 (by rw [hrAd]; exact ha)
          (wrapAddr32_mod8 (addi_mod8 hsb (by decide)) (by decide)),
          readBits_of_reg (by rw [hrPr]; exact hpr)⟩
      · obtain ⟨-, -, -, ha, hpr⟩ := hat.2.2.2.2.2.2
        refine ⟨addi (sbW L) 64, i32 1, mbarLoc_mod8 (by rw [hrAd]; exact ha)
          (wrapAddr32_mod8 (addi_mod8 hsb (by decide)) (by decide)),
          readBits_of_reg (by rw [hrPr]; exact hpr)⟩
      · obtain ⟨hw, -, ha⟩ := hat.2.2.2.2.2.2
        have hpr_eq : rPr = dstRegAt 374 := by
          rw [hrPr]; change mbarParAt (slotPc 2) = dstRegAt 374; decide +kernel
        refine ⟨addi (add32 (sbW L) (shl v.slot 3)) 56, v.par,
          mbarLoc_mod8 (by rw [hrAd]; exact ha)
            (wrapAddr32_mod8 (addi_mod8 (add32_mod8 hsb (shl3_mod8 v.slot)) (by decide))
              (by decide)),
          readBits_of_reg (by rw [hpr_eq]; exact hw.2.2.2.1.2)⟩
      · obtain ⟨-, -, -, -, ha, hpr⟩ := hat.2.2.2.2.2.2
        refine ⟨addi (add32 (sbW L) (shl (nslot v.slot) 3)) 56, npar v.slot v.par,
          mbarLoc_mod8 (by rw [hrAd]; exact ha)
            (wrapAddr32_mod8 (addi_mod8 (add32_mod8 hsb (shl3_mod8 _)) (by decide)) (by decide)),
          readBits_of_reg (by rw [hrPr]; exact hpr)⟩
      · obtain ⟨hs, -, ha⟩ := hat.2.2.2.2.2.2
        have hpr_eq : rPr = dstRegAt 374 := by
          rw [hrPr]; change mbarParAt (slotPc 4) = dstRegAt 374; decide +kernel
        refine ⟨addi (add32 (sbW L) (shl v.slot 3)) 56, v.par,
          mbarLoc_mod8 (by rw [hrAd]; exact ha)
            (wrapAddr32_mod8 (addi_mod8 (add32_mod8 hsb (shl3_mod8 v.slot)) (by decide))
              (by decide)),
          readBits_of_reg (by rw [hpr_eq]; exact hs.2.1.2)⟩
      · obtain ⟨-, -, -, -, -, ha, hpr⟩ := hat.2.2.2.2.2.2
        refine ⟨addi (add32 (sbW L) (shl (nslot v.slot) 3)) 56, npar v.slot v.par,
          mbarLoc_mod8 (by rw [hrAd]; exact ha)
            (wrapAddr32_mod8 (addi_mod8 (add32_mod8 hsb (shl3_mod8 _)) (by decide)) (by decide)),
          readBits_of_reg (by rw [hrPr]; exact hpr)⟩
    obtain ⟨addr, parW, hml, hqp⟩ := hbar_par
    obtain ⟨ok, sc', he, ho⟩ := site_mbar_wait_at hck hck hml hqp hf
    obtain rfl := Option.some.inj ho.symm
    let sp := slotPc (pk per half)
    let b := ptPPc (pk per half)
    let t0 := PTX.next (setReg t pOk (.pred ok))
    let iB1 : Instr := ⟨some (pB, false), .bra tgt1 true⟩
    let iB2 : Instr := ⟨none, .bra tgt2 true⟩
    have hlt' : b < 1907 := of_decide_eq_true hlt
    have hlt_sp : sp + 8 < 1907 := by dsimp only [sp, b] at hb_eq hlt' ⊢; omega
    cases ok
    · -- ok = false: spin back to slotPc
      have htbl : checkCodeTable kernel [(sp + 1, iB1), (sp + 2, iB2)] :=
        checkCodeTable_cons (s01_code hb1) (checkCodeTable_cons (s01_code hb2) checkCodeTable_nil)
      have hgd1 : guardHolds t0 iB1.guard = .ok false := by
        simp [iB1, guardHolds, readReg, t0, next_regs, hpB, setReg_regs_eq,
          bind, Except.bind, pure, Except.pure]
      have hexec : execPath Assumptions.all L g [(sp + 1, iB1), (sp + 2, iB2)] t0 =
          some { PTX.next t0 with pc := sp } :=
        execPath_cons_guard_false (by simp [t0, sp, PTX.next, setReg, hat.1, Site.pc]) hat.2.1
          (by simp [t0, PTX.next, setReg, hsub]) (by simp [t0, PTX.next, setReg, hacc]) hgd1 (by
            have h := execPath_one_bra_taken (L := L) (g := g) (pc := sp + 2) (tgt := tgt2)
              (gd := none) (u := true) (t := PTX.next t0)
              (by simp [t0, sp, PTX.next, setReg, hat.1, Site.pc]) hat.2.1 (by omega)
              (by simp [guardHolds, pure, Except.pure])
            simpa [iB2, htgt2] using h)
      have hfix : ∀ r ∈ packetFixedRegs, ({ PTX.next t0 with pc := sp }).regs r = t.regs r := by
        intro r hr
        have hne : r ≠ pOk := fun h => not_mem_of_contains_false hfrP.1 (by rw [← h]; exact hr)
        simp only [t0, next_regs, setReg_regs_ne hne]
      refine PostS.lands (d' := D.mk' (.slot per half) v)
        (by simp [code, succ, he, hk0]) htbl ⟨{ PTX.next t0 with pc := sp }, hexec, ?_, .inl rfl⟩
      refine ⟨by simp [Site.pc, sp], by simp [t0, PTX.next, setReg, hat.2.1],
        by simp [t0, PTX.next, setReg, hsub],
        by simp [t0, PTX.next, setReg, hacc, accOf],
        startRegs_frame hat.2.2.2.2.1 (fun r hr => hfix r (by simp [packetFixedRegs, hr])),
        setupRegs_frame hat.2.2.2.2.2.1 (fun r hr => hfix r (by simp [packetFixedRegs, hr])), ?_⟩
      have hsz_p : half → ∀ j : Fin 16,
          ({ PTX.next t0 with pc := sp }).regs (cpAsyncSzAt (cpPc (pk per false) j)) =
          t.regs (cpAsyncSzAt (cpPc (pk per false) j)) := by
        intro hh j
        have hodd : pk per half % 2 = 1 := by cases per <;> simp [pk, hh]
        have hpk_eq : pk per half - 1 = pk per false := by cases per <;> simp [pk, hh]
        simp only [pkFin, hodd, ↓reduceIte, hpk_eq] at hfrP
        have h0 := List.all_eq_true.mp hfrP.2 j (List.mem_finRange _)
        simp only [bne_iff_ne] at h0
        simp only [t0, next_regs, setReg_regs_ne h0.symm]
      have hne_ad : mbarAddrAt (slotPc (pk per half)) ≠ pOk := by rw [← hrAd]; exact hpAd.symm
      have hne_pr : mbarParAt (slotPc (pk per half)) ≠ pOk := by rw [← hrPr]; exact hpPr.symm
      cases per <;> cases half
      · obtain ⟨ha, hpr⟩ := hat.2.2.2.2.2.2
        simp only [pk] at hne_ad hne_pr
        exact ⟨by simp [t0, next_regs, setReg_regs_ne hne_ad, ha],
          by simp [t0, next_regs, setReg_regs_ne hne_pr, hpr]⟩
      · obtain ⟨hsz0, h538, h675, ha, hpr⟩ := hat.2.2.2.2.2.2
        simp only [pk] at hne_ad hne_pr
        exact ⟨szReady_frame hsz0 (fun j _ => hsz_p rfl j),
          (hfix _ (by simp [packetFixedRegs])).trans h538,
          (hfix _ (by simp [packetFixedRegs])).trans h675,
          by simp [t0, next_regs, setReg_regs_ne hne_ad, ha],
          by simp [t0, next_regs, setReg_regs_ne hne_pr, hpr]⟩
      · obtain ⟨hw, h958, ha⟩ := hat.2.2.2.2.2.2
        simp only [pk] at hne_ad
        exact ⟨warmRegs_frame hw hfix, (hfix _ (by simp [packetFixedRegs])).trans h958,
          by simp [t0, next_regs, setReg_regs_ne hne_ad, ha]⟩
      · obtain ⟨hw, hsz2, h1140, h1204, ha, hpr⟩ := hat.2.2.2.2.2.2
        simp only [pk] at hne_ad hne_pr
        exact ⟨warmRegs_frame hw hfix, szReady_frame hsz2 (fun j _ => hsz_p rfl j),
          (hfix _ (by simp [packetFixedRegs])).trans h1140,
          (hfix _ (by simp [packetFixedRegs])).trans h1204,
          by simp [t0, next_regs, setReg_regs_ne hne_ad, ha],
          by simp [t0, next_regs, setReg_regs_ne hne_pr, hpr]⟩
      · obtain ⟨hs, h1428, ha⟩ := hat.2.2.2.2.2.2
        simp only [pk] at hne_ad
        exact ⟨steadyRegs_frame hs hfix, (hfix _ (by simp [packetFixedRegs])).trans h1428,
          by simp [t0, next_regs, setReg_regs_ne hne_ad, ha]⟩
      · obtain ⟨hs, hsz4, hrow, h1605, h1609, ha, hpr⟩ := hat.2.2.2.2.2.2
        simp only [pk] at hne_ad hne_pr
        exact ⟨steadyRegs_frame hs hfix, szReady_frame hsz4 (fun j _ => hsz_p rfl j),
          steadyRowRegs_frame hrow hfix,
          (hfix _ (by simp [packetFixedRegs])).trans h1605,
          (hfix _ (by simp [packetFixedRegs])).trans h1609,
          by simp [t0, next_regs, setReg_regs_ne hne_ad, ha],
          by simp [t0, next_regs, setReg_regs_ne hne_pr, hpr]⟩
    · -- ok = true: branch to sp+3 and enter ptP 0
      let iM1 : Instr := ⟨none, .move ⟨.scalar, .int .b 64, [some dIt], [.imm 0]⟩⟩
      let iM2 : Instr := ⟨none, .move ⟨.scalar, .pred, [some dTmp], [.imm (-1)]⟩⟩
      let iM3 : Instr := ⟨none, .move ⟨.scalar, .pred, [some dPr], [.reg rTmp]⟩⟩
      let iS1 : Instr := ⟨none, .int ⟨.shl, .int .b 64, false, [some dA], [.reg rIt, .imm 2]⟩⟩
      let iA1 : Instr := ⟨none, .int ⟨.add, .int .s 64, false, [some dAd], [.reg rLb, .reg rA]⟩⟩
      have htbl : checkCodeTable kernel
          [(sp + 1, iB1), (sp + 3, iM1), (sp + 4, iM2), (sp + 5, iM3),
           (sp + 6, iS1), (sp + 7, iA1)] :=
        checkCodeTable_cons (s01_code hb1)
          (checkCodeTable_cons (s01_code hm1)
            (checkCodeTable_cons (s01_code hm2)
              (checkCodeTable_cons (s01_code hm3)
                (checkCodeTable_cons (s01_code hs1)
                  (checkCodeTable_cons (s01_code ha1) checkCodeTable_nil)))))
      let tb := { t0 with pc := sp + 3 }
      let t1 := PTX.next (setReg tb dIt (w64 (m64 0)))
      let t2 := PTX.next (setReg t1 dTmp (.pred true))
      let t3 := PTX.next (setReg t2 dPr (.pred true))
      let t4 := PTX.next (setReg t3 dA (w64 (shl64 (m64 0) 2)))
      let t5 := PTX.next (setReg t4 dAd (w64 (add64 (lb L 96) (shl64 (m64 0) 2))))
      have hgd1 : guardHolds t0 iB1.guard = .ok true := by
        simp [iB1, guardHolds, readReg, t0, next_regs, hpB, setReg_regs_eq,
          bind, Except.bind, pure, Except.pure]
      have ht2_tmp : t2.regs rTmp = some (.pred true) := by
        rw [hrTmp, next_regs, setReg_regs_eq]
      have ht3_it : t3.regs rIt = some (w64 (m64 0)) := by
        simp only [t3, t2, t1, hrIt, next_regs, setReg_regs_ne hdPI.symm,
          setReg_regs_ne hdTI.symm, setReg_regs_eq]
      have hwr : ∀ r, r ≠ pOk → r ≠ dIt → r ≠ dTmp → r ≠ dPr → r ≠ dA → r ≠ dAd →
          t5.regs r = t.regs r := fun r h0 h1 h2 h3 h4 h5 => by
        simp only [t5, t4, t3, t2, t1, tb, t0, next_regs, setReg_regs_ne h5, setReg_regs_ne h4,
          setReg_regs_ne h3, setReg_regs_ne h2, setReg_regs_ne h1, setReg_regs_ne h0]
      have ht4_lb : t4.regs rLb = some (w64 (lb L 96)) := by
        have hmem : rLb ∈ packetFixedRegs := by rw [hrLb]; decide +kernel
        have hnA : rLb ≠ dA := p72_ne_of_mem hfrA.1 hmem
        have hnPr : rLb ≠ dPr := p72_ne_of_mem hfrPr.1 hmem
        have hnT : rLb ≠ dTmp := p72_ne_of_mem hfrT.1 hmem
        have hnI : rLb ≠ dIt := p72_ne_of_mem hfrI.1 hmem
        have hnP : rLb ≠ pOk := p72_ne_of_mem hfrP.1 hmem
        rw [show t4.regs rLb = t.regs rLb from by
          simp only [t4, t3, t2, t1, tb, t0, next_regs, setReg_regs_ne hnA, setReg_regs_ne hnPr,
            setReg_regs_ne hnT, setReg_regs_ne hnI, setReg_regs_ne hnP], hrLb]
        simpa [lb, b64, w64, Core.truncBits_64] using hat.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1
      have ht4_a : t4.regs rA = some (w64 (shl64 (m64 0) 2)) := by
        rw [hrA, next_regs, setReg_regs_eq]
      have hexec : execPath Assumptions.all L g
          [(sp + 1, iB1), (sp + 3, iM1), (sp + 4, iM2), (sp + 5, iM3),
           (sp + 6, iS1), (sp + 7, iA1)] t0 = some t5 :=
        execPath_cons_bra_taken (by simp [t0, sp, PTX.next, setReg, hat.1, Site.pc]) hat.2.1
          (by omega) hgd1 (by
            rw [htgt1]
            exact execPath_cons_local (t := tb) rfl hat.2.1 rfl rfl (by omega) execLocal_mov_b64_imm
              (execPath_cons_local (t := t1) (by simp only [t1, tb, PTX.next, setReg])
                hat.2.1 rfl rfl (by omega)
                (by simpa [decide_eq_true (show (-1 : Int) ≠ 0 by decide)] using
                  (execLocal_mov_pred_imm (L := L) (g := g) (d := dTmp) (n := -1) (t := t1)))
                (execPath_cons_local (t := t2) (by simp only [t2, t1, tb, PTX.next, setReg])
                  hat.2.1 rfl rfl (by omega) (execLocal_mov_pred_reg ht2_tmp)
                  (execPath_cons_local (t := t3)
                    (by simp only [t3, t2, t1, tb, PTX.next, setReg])
                    hat.2.1 rfl rfl (by omega) (execLocal_shl_b64 (n := 2) ht3_it)
                    (execPath_one_local (t := t4)
                      (by simp only [t4, t3, t2, t1, tb, PTX.next, setReg])
                      hat.2.1 rfl rfl (by omega) (execLocal_add_s64 ht4_lb ht4_a))))))
      have hfix : ∀ r ∈ packetFixedRegs, t5.regs r = t.regs r := fun r hr =>
        hwr r (fun h => not_mem_of_contains_false hfrP.1 (h ▸ hr))
          (fun h => not_mem_of_contains_false hfrI.1 (h ▸ hr))
          (fun h => not_mem_of_contains_false hfrT.1 (h ▸ hr))
          (fun h => not_mem_of_contains_false hfrPr.1 (h ▸ hr))
          (fun h => not_mem_of_contains_false hfrA.1 (h ▸ hr))
          (fun h => not_mem_of_contains_false hfrAd.1 (h ▸ hr))
      have hsz_p : half → ∀ j : Fin 16,
          t5.regs (cpAsyncSzAt (cpPc (pk per false) j)) =
          t.regs (cpAsyncSzAt (cpPc (pk per false) j)) := by
        intro hh j
        have hodd : pk per half % 2 = 1 := by cases per <;> simp [pk, hh]
        have hpk_eq : pk per half - 1 = pk per false := by cases per <;> simp [pk, hh]
        simp only [pkFin, hodd, ↓reduceIte, hpk_eq] at hfrP hfrI hfrT hfrPr hfrA hfrAd
        have h0 := List.all_eq_true.mp hfrP.2 j (List.mem_finRange _)
        have h1 := List.all_eq_true.mp hfrI.2 j (List.mem_finRange _)
        have h2 := List.all_eq_true.mp hfrT.2 j (List.mem_finRange _)
        have h3 := List.all_eq_true.mp hfrPr.2 j (List.mem_finRange _)
        have h4 := List.all_eq_true.mp hfrA.2 j (List.mem_finRange _)
        have h5 := List.all_eq_true.mp hfrAd.2 j (List.mem_finRange _)
        simp only [bne_iff_ne] at h0 h1 h2 h3 h4 h5
        exact hwr _ h0.symm h1.symm h2.symm h3.symm h4.symm h5.symm
      refine PostS.lands (d' := D.mk' (.ptP per half 0) v)
        (by simp [code, succ, he]) htbl ⟨t5, hexec, ?_, .inl rfl⟩
      refine ⟨by simp only [t5, t4, t3, t2, t1, tb, PTX.next, setReg, Site.pc]; omega,
        hat.2.1, by simp [t5, t4, t3, t2, t1, tb, t0, PTX.next, setReg, hsub],
        by simp [t5, t4, t3, t2, t1, tb, t0, PTX.next, setReg, hacc, accOf],
        startRegs_frame hat.2.2.2.2.1 (fun r hr => hfix r (by simp [packetFixedRegs, hr])),
        setupRegs_frame hat.2.2.2.2.2.1 (fun r hr => hfix r (by simp [packetFixedRegs, hr])),
        ?_, ?_⟩
      · refine ⟨by
            rw [← hdIt]
            simp only [t5, t4, t3, t2, t1, next_regs, setReg_regs_ne hdAdI.symm,
              setReg_regs_ne hdAI.symm, setReg_regs_ne hdPI.symm, setReg_regs_ne hdTI.symm,
              setReg_regs_eq]; rfl,
          by
            rw [← hdPr]
            simp only [t5, t4, t3, next_regs, setReg_regs_ne hdAdP.symm, setReg_regs_ne hdAP.symm,
              setReg_regs_eq]; rfl,
          by
            rw [← hdA]
            simp only [t5, t4, next_regs, setReg_regs_ne hdAdA.symm, setReg_regs_eq]; rfl,
          by rw [← hdAd]; simp only [t5, next_regs, setReg_regs_eq]; rfl,
          fun h1 => by omega, fun h2 => by omega⟩
      · refine ⟨fun hh => by
            cases per
            · cases hh; exact szReady_frame hat.2.2.2.2.2.2.1 (fun j _ => hsz_p rfl j)
            · cases hh; exact szReady_frame hat.2.2.2.2.2.2.2.1 (fun j _ => hsz_p rfl j)
            · cases hh; exact szReady_frame hat.2.2.2.2.2.2.2.1 (fun j _ => hsz_p rfl j),
          fun ⟨hp', hh⟩ => by
            subst hp'; subst hh
            exact ⟨(hfix _ (by simp [packetFixedRegs])).trans hat.2.2.2.2.2.2.2.1,
              (hfix _ (by simp [packetFixedRegs])).trans hat.2.2.2.2.2.2.2.2.1⟩,
          fun hw => by
            subst hw; cases half
            · exact warmRegs_frame hat.2.2.2.2.2.2.1 hfix
            · exact warmRegs_frame hat.2.2.2.2.2.2.1 hfix,
          fun ⟨hw, hnh⟩ => by
            subst hw; cases half
            · exact (hfix _ (by simp [packetFixedRegs])).trans hat.2.2.2.2.2.2.2.1
            · exact (hnh rfl).elim,
          fun ⟨hw, hh⟩ => by
            subst hw; subst hh
            exact ⟨(hfix _ (by simp [packetFixedRegs])).trans hat.2.2.2.2.2.2.2.2.1,
              (hfix _ (by simp [packetFixedRegs])).trans hat.2.2.2.2.2.2.2.2.2.1,
              (hfix _ (by simp [packetFixedRegs])).trans (by
                rw [show dstRegAt 1142 = mbarParAt (slotPc 3) by decide +kernel]
                exact hat.2.2.2.2.2.2.2.2.2.2.2)⟩,
          fun hs => by
            subst hs; cases half
            · exact steadyRegs_frame hat.2.2.2.2.2.2.1 hfix
            · exact steadyRegs_frame hat.2.2.2.2.2.2.1 hfix,
          fun ⟨hs, hnh⟩ => by
            subst hs; cases half
            · exact (hfix _ (by simp [packetFixedRegs])).trans hat.2.2.2.2.2.2.2.1
            · exact (hnh rfl).elim,
          fun ⟨hs, hh⟩ => by
            subst hs; subst hh
            exact ⟨(hfix _ (by simp [packetFixedRegs])).trans hat.2.2.2.2.2.2.2.2.2.1,
              (hfix _ (by simp [packetFixedRegs])).trans hat.2.2.2.2.2.2.2.2.2.2.1,
              (hfix _ (by simp [packetFixedRegs])).trans (by
                rw [show dstRegAt 1607 = mbarParAt (slotPc 5) by decide +kernel]
                exact hat.2.2.2.2.2.2.2.2.2.2.2.2),
              steadyRowRegs_frame hat.2.2.2.2.2.2.2.2.1 hfix⟩⟩
  · contradiction

private theorem stepAt_exit_site {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.exit, v, k⟩ := by
  have hex : kernel.code[9205]? = some ⟨none, .ret⟩ := by
    simpa [Cert.Shard6.pc_exit_0, Cert.Shard6.instr_exit_0] using Cert.Shard6.code_exit_0
  exact sAt_of_post (hcode := hex) rfl rfl fun {t e u} _ _ hf =>
    (site_ret_succ hex hex hf).elim




private theorem sA_regs0 :
    dstRegAt 180 = 1073 ∧ dstRegAt 178 = 7170 ∧ dstRegAt 193 = 64 ∧ dstRegAt 185 = 7511 ∧
    dstRegAt 205 = 7136 ∧ dstRegAt 231 = 1075 ∧ dstRegAt 239 = 1077 ∧ dstRegAt 233 = 7160 ∧
    dstRegAt 229 = 7165 ∧ dstRegAt 244 = 7513 ∧ dstRegAt 1744 = 7145 ∧ dstRegAt 1749 = 7858 ∧
    dstRegAt 1765 = 7137 ∧ dstRegAt 1791 = 1173 ∧ dstRegAt 1799 = 1175 ∧ dstRegAt 1793 = 7185 ∧
    dstRegAt 1789 = 7190 ∧ dstRegAt 1804 = 7860 := by
  decide +kernel

private theorem sA_regs1 :
    dstRegAt 182 = 7159 ∧ dstRegAt 241 = 7161 ∧ dstRegAt 246 = 76 ∧ dstRegAt 1746 = 7184 ∧
    dstRegAt 1801 = 7186 ∧ dstRegAt 1806 = 243 ∧ dstRegAt 192 = 7162 ∧ dstRegAt 209 = 1716 ∧
    dstRegAt 213 = 1719 ∧ dstRegAt 217 = 1722 ∧ dstRegAt 221 = 1725 ∧ dstRegAt 225 = 7163 ∧
    dstRegAt 263 = 82 ∧ dstRegAt 264 = 83 ∧ dstRegAt 265 = 84 ∧ dstRegAt 266 = 85 ∧
    dstRegAt 267 = 86 ∧ dstRegAt 270 = 1737 := by
  decide +kernel

private theorem sA_regs2 :
    dstRegAt 273 = 1740 ∧ dstRegAt 276 = 1743 ∧ dstRegAt 279 = 1746 ∧ dstRegAt 1766 = 235 ∧
    dstRegAt 1767 = 236 ∧ dstRegAt 1768 = 237 ∧ dstRegAt 1769 = 238 ∧ dstRegAt 1770 = 239 ∧
    dstRegAt 1753 = 7187 ∧ dstRegAt 1773 = 2248 ∧ dstRegAt 1776 = 2251 ∧ dstRegAt 1779 = 2254 ∧
    dstRegAt 1782 = 2257 ∧ dstRegAt 1785 = 7188 ∧ dstRegAt 1823 = 249 ∧ dstRegAt 1824 = 250 ∧
    dstRegAt 1825 = 251 ∧ dstRegAt 1826 = 252 := by
  decide +kernel

private theorem sA_regs3 :
    dstRegAt 1827 = 253 ∧ dstRegAt 1830 = 2269 ∧ dstRegAt 1833 = 2272 ∧ dstRegAt 1836 = 2275 ∧
    dstRegAt 1839 = 2278 ∧ dstRegAt 371 = 7179 ∧ dstRegAt 374 = 7180 ∧ dstRegAt 296 = 89 ∧
    dstRegAt 294 = 1079 ∧ dstRegAt 372 = 7192 ∧ dstRegAt 1854 = 256 ∧ dstRegAt 1862 = 258 ∧
    mbarAddrAt 1866 = 2288 := by
  decide +kernel

private theorem sA_execPath_next_setReg {L : Launch} {g r : Nat} {v : Value}
    {path : List (Nat × Instr)} {t : TState} (hf : t.fault = none) :
    execPath Assumptions.all L g path (PTX.next (setReg t r v)) =
      execPath Assumptions.all L g path
        ⟨t.pc + 1, toRegsOver [(r, v)] t.regs, t.cf, t.sub, t.acc, none⟩ := by
  congr 1; cases t; cases hf
  simp only [PTX.next, setReg, TState.mk.injEq, true_and, and_true]
  funext k; by_cases hk : k = r
  · subst hk; simp [toRegsOver_cons, Function.update]
  · simp [toRegsOver_cons, toRegsOver_nil, Function.update, hk, beq_false_of_ne hk]

/-- Generic full-mask `shfl.sync.b32` scan site with immediate lane/clamp operands. -/
private theorem sA_shfl_site {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {s : Site} {v : V} {k : Fin 2} {pc d r : Nat} {mode : ShflMode} {b c : Nat}
    {val : BitVec 64} {F : BitVec 64 → D}
    (hpc : s.pc = pc) (hmid : ¬ s.midOk k)
    (hcode : kernel.code[pc]? = some ⟨none, .warp ⟨.shfl mode, some (.int .b 32), [some d],
      [.reg r, .imm (b : Int), .imm (c : Int)], some (.imm (-1))⟩⟩)
    (hb : b < 2 ^ 32) (hc : c < 2 ^ 32)
    (hr : ∀ t, AtD p L g w ⟨s, v, k⟩ t → t.regs r = some (w32 val))
    (hnext : ∀ (a : Value) (bb cc : Nat) (recv : Value) (ok : Bool),
      (code p L g w).next ⟨s, v, k⟩ ⟨pc, .shfl mode a bb cc recv ok⟩ = word32 recv F)
    (hpost : ∀ t (x : BitVec 64), AtD p L g w ⟨s, v, k⟩ t → k = 0 → t.sub = 0 → t.acc = [] →
      ∃ path, checkCodeTable kernel path ∧ Lands (code p L g w) path (F x)
        ⟨t.pc + 1, toRegsOver [(d, w32 x)] t.regs, t.cf, t.sub, t.acc, none⟩) :
    SAt (code p L g w) ⟨s, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hck : kernel.code[(code p L g w).pc ⟨s, v, k⟩]? = some ⟨none, .warp ⟨.shfl mode,
      some (.int .b 32), [some d], [.reg r, .imm (b : Int), .imm (c : Int)],
      some (.imm (-1))⟩⟩ := by simpa [code, hpc] using hcode
  refine sAt_of_post (hcode := hck) rfl rfl fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv hmid
  have hsub : t.sub = 0 := by simpa [hk0] using hat.2.2.1
  have hacc : t.acc = [] := by simpa [hk0, accOf] using hat.2.2.2.1
  have ha : readValue L g t 32 (.reg r) = .ok (w32 val) := by
    simp [readValue, readReg, hr t hat, pure, Except.pure]
  have hmask : readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := by
    pcc_close [readBits, truncBits, pure, Except.pure]
  obtain ⟨recv, ok, he, hu⟩ := site_shfl (p := none) hck hck hmask (by decide) hb32 ha rfl
    (readBits_imm hb) (readBits_imm hc) hf
  obtain rfl := Option.some.inj hu
  have hn := hnext (w32 val) (BitVec.ofNat 64 b).toNat (BitVec.ofNat 64 c).toNat recv ok
  rw [← hpc] at hn
  cases recv with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      obtain ⟨path, ht, t', hx, hat', hinv'⟩ := hpost t x hat hk0 hsub hacc
      refine PostS.lands (path := path) (d' := F x) (by rw [he]; exact hn) ht ⟨t', ?_, hat',
          hinv'⟩
      simp only [sA_execPath_next_setReg hat.2.1]
      exact hx
    · exact PostS.stop (by rw [he, hn]; simp [word32, hbw])
  | _ => exact PostS.stop (by rw [he, hn]; simp [word32])


private theorem sA_execInstr_selp_b32 {L : Launch} {g d p : Nat} {a b : Opnd} {t : TState}
    {c : Bool} {va vb : BitVec 64}
    (hf : t.fault = none)
    (hloc : (Op.int ⟨.selp, .int .b 32, false, [some d], [a, b, .reg p]⟩).isLocal = true)
    (hp : readReg t p = .ok (.pred c))
    (ha : readValue L g t 32 a = .ok (.bits 32 va))
    (hb : readValue L g t 32 b = .ok (.bits 32 vb)) :
    execInstr [] L g ⟨none, .int ⟨.selp, .int .b 32, false, [some d], [a, b, .reg p]⟩⟩ t =
      some (PTX.next (setReg t d (.bits 32 (if c = true then va else vb)))) := by
  apply execInstr_unguarded hf hloc
  rw [execLocalA_nil, execLocal_selp (by rfl)]
  simp only [execMove, hp, bind, Except.bind]
  cases c <;> simp [DType.width, ha, hb, Value.bytes, pure, Except.pure]

private theorem sA_execInstr_selp_b32_mk {L : Launch} {g pc sub d p : Nat} {a b : Opnd}
    {m : List (Nat × Value)} {regs : Nat → Option Value} {cf : Option Bool} {acc : List Value}
    {c : Bool} {va vb : BitVec 64}
    (hloc : (Op.int ⟨.selp, .int .b 32, false, [some d], [a, b, .reg p]⟩).isLocal = true)
    (hp : readReg ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ p = .ok (.pred c))
    (ha : readValue L g ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ 32 a = .ok (.bits 32 va))
    (hb : readValue L g ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ 32 b = .ok (.bits 32 vb)) :
    execInstr [] L g ⟨none, .int ⟨.selp, .int .b 32, false, [some d], [a, b, .reg p]⟩⟩
      ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ =
      some ⟨pc + 1, toRegsOver (insReg d (.bits 32 (if c = true then va else vb)) m) regs,
        cf, sub, acc, none⟩ := by
  rw [sA_execInstr_selp_b32 rfl hloc hp ha hb]
  simp only [PTX.next, setReg_mk_toRegsOver]

private theorem sA_execPath_cons_selp {L : Launch} {g pc pc0 sub d p : Nat} {a b : Opnd}
    {rest : List (Nat × Instr)} {m : List (Nat × Value)} {regs : Nat → Option Value}
    {cf : Option Bool} {acc : List Value} {t' : TState} {c : Bool} {va vb : BitVec 64}
    (hpc : pc = pc0)
    (hloc : (Op.int ⟨.selp, .int .b 32, false, [some d], [a, b, .reg p]⟩).isLocal = true)
    (hp : readReg ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ p = .ok (.pred c))
    (ha : readValue L g ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ 32 a = .ok (.bits 32 va))
    (hb : readValue L g ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ 32 b = .ok (.bits 32 vb))
    (hrest : execPath [] L g rest
      ⟨pc + 1, toRegsOver (insReg d (.bits 32 (if c = true then va else vb)) m) regs,
        cf, sub, acc, none⟩ = some t') :
    execPath [] L g
      ((pc0, ⟨none, .int ⟨.selp, .int .b 32, false, [some d], [a, b, .reg p]⟩⟩) :: rest)
      ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ = some t' :=
  (execPath_cons_some hpc (sA_execInstr_selp_b32_mk hloc hp ha hb)).trans hrest

private theorem sA_if_pos {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by split_ifs; rfl

private theorem sA_if_neg {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by split_ifs; rfl

private theorem sA_natCast_ne (a b : Nat) : ((a : Int) ≠ (b : Int)) ↔ (a ≠ b) :=
  not_congr Int.ofNat_inj

private theorem sA_mod32_mod64 (n : Nat) :
    n % 4294967296 % 18446744073709551616 = n % 4294967296 :=
  Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))

private theorem sA_trunc32_idem (x : BitVec 64) :
    truncBits 32 (truncBits 32 x) = truncBits 32 x := by
  simp [truncBits]

private theorem sA_execPath_ite_true {A : List Assumption} {L : Launch} {g : Nat}
    {path : List (Nat × Instr)} {c : Prop} [Decidable c] {t1 t2 : TState} {r : Option TState}
    (hc : c) (h : execPath A L g path t1 = r) :
    execPath A L g path (if c then t1 else t2) = r := by
  rw [sA_if_pos hc]; exact h

private theorem sA_execPath_ite_false {A : List Assumption} {L : Launch} {g : Nat}
    {path : List (Nat × Instr)} {c : Prop} [Decidable c] {t1 t2 : TState} {r : Option TState}
    (hc : ¬c) (h : execPath A L g path t2 = r) :
    execPath A L g path (if c then t1 else t2) = r := by
  rw [sA_if_neg hc]; exact h

private theorem sA_toSigned32_mod (n : Nat) :
    toSigned 32 (BitVec.ofNat 64 (n % 4294967296)) = toSigned 32 (BitVec.ofNat 64 n) := by
  simp only [toSigned, BitVec.toNat_ofNat, Nat.reducePow, sA_mod32_mod64]
  have h : n % 18446744073709551616 % 4294967296 = n % 4294967296 := by
    rw [Nat.mod_mod_of_dvd _ (by decide)]
  simp only [Nat.mod_mod, h]

private theorem sA_toSigned32_trunc (x : BitVec 64) :
    toSigned 32 (truncBits 32 x) = toSigned 32 x := by
  simp only [toSigned, truncBits, BitVec.toNat_ofNat, Nat.reducePow, sA_mod32_mod64, Nat.mod_mod]

private theorem sA_not_le_32_24 : ¬(32 ≤ 24) := by decide
private theorem sA_not_ge_24_32 : ¬(24 ≥ 32) := by decide
private theorem sA_min_3_32 : min 3 32 = 3 := rfl
private theorem sA_min_4_32 : min 4 32 = 4 := rfl
private theorem sA_min_5_32 : min 5 32 = 5 := rfl
private theorem sA_min_6_32 : min 6 32 = 6 := rfl
private theorem sA_min_31_32 : min 31 32 = 31 := rfl
private theorem sA_min_8_32 : min 8 32 = 8 := rfl
private theorem sA_min_beq_max : (IntOp.min false == IntOp.max false) = false := rfl
private theorem sA_trunc32_ite (c : Prop) [Decidable c] (a b : BitVec 64) :
    truncBits 32 (if c then a else b) = if c then truncBits 32 a else truncBits 32 b := by
  split_ifs <;> rfl

private theorem sA_execPath_cons_ldparam {L : Launch} {g pc pc0 sub d : Nat} {a : MemAccess}
    {name : String} {rest : List (Nat × Instr)} {m : List (Nat × Value)}
    {regs : Nat → Option Value} {cf : Option Bool} {acc : List Value} {t' : TState}
    {x : BitVec 64} (hpc : pc = pc0) (hloc : (Op.mem a).isLocal = true)
    (hrule : (Op.mem a).rule = some .threadMove) (hbase : a.addr.base = .param name false)
    (hregs : a.regs = [d]) (hext : a.ext = .same) (hw : a.elem.width = 32)
    (hx : L.params name = some x)
    (hrest : execPath [] L g rest
      ⟨pc + 1, toRegsOver (insReg d (.bits 32 (truncBits 32 x)) m) regs, cf, sub, acc, none⟩ =
        some t') :
    execPath [] L g ((pc0, ⟨none, .mem a⟩) :: rest) ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ =
      some t' := by
  have hx1 : execInstr [] L g ⟨none, .mem a⟩ ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ =
      some ⟨pc + 1, toRegsOver (insReg d (.bits 32 (truncBits 32 x)) m) regs, cf, sub, acc,
        none⟩ := by
    apply execInstr_unguarded rfl hloc
    rw [execLocalA_nil]
    simp only [execLocal, hrule, execMove, hbase, hregs, hx, hw, hext, MemExt.extendBits,
      pure, Except.pure, PTX.next, setReg_mk_toRegsOver]
  exact (execPath_cons_some hpc hx1).trans hrest

local macro "sA_ep_step" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    first
      | (pcc_unroll_step [Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
           Int.ofNat_eq_natCast, $ts,*]
         try simp only [Bool.bne_false, Bool.bne_true, Bool.false_eq_true, Bool.not_false,
           Bool.not_true, ↓reduceIte, Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow,
           Nat.reduceMod, Int.ofNat_eq_natCast, $ts,*]
         try (first
           | (apply sA_execPath_ite_true; on_goal 1 =>
               (simp_all [sA_mod32_mod64, sA_trunc32_idem, sA_toSigned32_mod, sA_toSigned32_trunc,
                  ge_iff_le, sA_natCast_ne, Int.ofNat_inj, Bool.not_eq_true', Bool.not_eq_false',
                  Bool.and_eq_true, Bool.and_eq_false_iff, Bool.or_eq_true, Bool.or_eq_false_iff,
                  Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
                  decide_eq_false_iff_not, Int.not_lt, Int.not_le]
                (try grind)
                done))
           | (apply sA_execPath_ite_false; on_goal 1 =>
               (simp_all [sA_mod32_mod64, sA_trunc32_idem, sA_toSigned32_mod, sA_toSigned32_trunc,
                  ge_iff_le, sA_natCast_ne, Int.ofNat_inj, Bool.not_eq_true', Bool.not_eq_false',
                  Bool.and_eq_true, Bool.and_eq_false_iff, Bool.or_eq_true, Bool.or_eq_false_iff,
                  Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
                  decide_eq_false_iff_not, Int.not_lt, Int.not_le]
                (try grind)
                done))))
      | (apply sA_execPath_cons_selp
         (on_goal 1 => first | rfl | omega)
         (on_goal 1 => rfl)
         (on_goal 1 =>
           simp only [PTX.readReg, PTX.V5.Tactics.reduceToRegsOver, PTX.V5.Cert.toRegsOver_nil,
             Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
             Int.ofNat_eq_natCast, $ts,*]; rfl)
         (on_goal 1 =>
           simp only [PTX.readValue, PTX.readBits, PTX.readReg, PTX.V5.Tactics.reduceToRegsOver,
             PTX.V5.Cert.toRegsOver_nil, bind, Except.bind, pure, Except.pure, Nat.mod_mod,
             BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Int.ofNat_eq_natCast, $ts,*]; rfl)
         (on_goal 1 =>
           simp only [PTX.readValue, PTX.readBits, PTX.readReg, PTX.V5.Tactics.reduceToRegsOver,
             PTX.V5.Cert.toRegsOver_nil, bind, Except.bind, pure, Except.pure, Nat.mod_mod,
             BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Int.ofNat_eq_natCast, $ts,*]; rfl)
         (try simp only [PTX.V5.Tactics.reduceInsReg]))
      | (apply sA_execPath_cons_ldparam
         (on_goal 1 => first | rfl | omega)
         (on_goal 1 => rfl)
         (on_goal 1 => rfl)
         (on_goal 1 => rfl)
         (on_goal 1 => rfl)
         (on_goal 1 => rfl)
         (on_goal 1 => rfl)
         (on_goal 1 => first | assumption | (simp only [$ts,*]; done))
         (try simp only [PTX.V5.Tactics.reduceInsReg]))))

local macro "sA_ep" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    try simp only [Site.pc,
      Fin.val_mk, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMul] at *
    try simp only [skipFirst, skipLoop, reqOf, batchOf, scmp, scmpi, PTX.compare, addi, add32,
      laneW, paramW, ctaW, headsW, r32, i32, b32, w32, pcc_arith, BitVec.toNat_ofNat,
      Nat.mod_mod, Nat.reducePow, Nat.reduceMod, Int.ofNat_eq_natCast] at *
    try rw [execPath_core_eq (by decide +kernel)]
    try rw [PTX.V5.Cert.init_tstate_toRegs]
    try pcc_over_init
    (repeat sA_ep_step [$ts,*])
    try rfl))


local macro "sA_run" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    try rw [execPath_core_eq (by decide +kernel)]
    (repeat sA_ep_step [$ts,*])
    try rfl))

/-- Close the `SiteRegs` residue of a scan postcondition. -/
local macro "sA_post" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    pcc_post [pcc_arith, Nat.mod_mod, Nat.reducePow, Nat.reduceMod, Nat.reduceMul, Int.reduceSub,
      sA_not_le_32_24, sA_not_ge_24_32, sA_min_31_32, sA_min_8_32, sA_min_beq_max,
      sA_trunc32_idem, Nat.cast_inj, Int.ofNat_inj, sA_natCast_ne, Int.ofNat_lt,
      Int.ofNat_le, Bool.false_eq_true, ↓reduceIte,
      b32, b64, w32, ctaW, laneW, paramW, headsW, addrU, addrS,
      r32, i32, add32, addi, sub32, mul32, mad32, min32, shrs, shru, shl, andi, xor32,
      not32, popc, scmp, scmpi, sel, ps1, psk, prefixOf, prefixD, partialAt,
      tilesOf, skipFirst, reqOf, skipLoop, tlOf, batchOf, chosen, votePred, $ts,*]
    all_goals (first
      | rfl
      | (simp_all [Option.some.injEq, Value.pred.injEq, skipFirst, skipLoop, scmp, scmpi,
           PTX.compare, laneW, paramW, ctaW, headsW, addi, reqOf, batchOf, r32, i32, pcc_arith,
           BitVec.toNat_ofNat, Nat.mod_mod, sA_mod32_mod64, sA_trunc32_idem, sA_toSigned32_mod,
           sA_toSigned32_trunc, ge_iff_le, Nat.reducePow, Nat.reduceMod, Int.ofNat_eq_natCast,
           sA_natCast_ne, Int.ofNat_inj, Bool.not_eq_true', Bool.not_eq_false', Bool.and_eq_true,
           Bool.and_eq_false_iff, Bool.or_eq_true, Bool.or_eq_false_iff, Bool.false_eq_true,
           ↓reduceIte, decide_eq_true_eq, decide_eq_false_iff_not, Int.not_lt]
         (try grind)
         done))))

local macro "sA_regs" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [WordAddrRegs, sA_regs0, sA_regs1, sA_regs2, sA_regs3] $[$loc]?)


/-- Close a `tl` register goal after a `tilesOf` computation over an abstracted difference. -/
local macro "sA_tl" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    simp only [PTX.V5.Tactics.reduceToRegsOver, tlOf, sel, tilesOf, Bool.false_eq_true,
      ↓reduceIte, Fin.val_zero, Fin.isValue, $ts,*]
    simp only [w32, add32, shrs, shru, andi, scmpi, scmp, PTX.compare, r32, i32,
      PTX.V5.Core.truncBits_idem, ge_iff_le, gt_iff_lt]
    rfl))

/-- Close a `tl` register goal on the skip branch (`tl = 0`). -/
local macro "sA_tl0" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    simp only [PTX.V5.Tactics.reduceToRegsOver, tlOf, sel, ↓reduceIte, Fin.val_zero, Fin.isValue,
      $ts,*]))

private theorem sA_param17 : param 17 =
    "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
    ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensor\
    ptrbf16gmemalign16o1i64div8_0_param_17" := by
  have h : toString (17 : Nat) = "17" := by
    rw [Nat.toString_eq_repr, Nat.repr_eq_repr_append_repr (by decide)]
    simp only [show (17 / 10 : Nat) = 1 by decide, show (17 % 10 : Nat) = 7 by decide,
      Nat.repr_of_lt (n := 1) (by decide), Nat.repr_of_lt (n := 7) (by decide),
      Nat.digitChar_eq_one.mpr rfl, Nat.digitChar_eq_seven.mpr rfl]
    rfl
  unfold param; rw [h]; rfl

private theorem sA_lParam17 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) :
    L.params "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
      ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensor\
      ptrbf16gmemalign16o1i64div8_0_param_17" = some (BitVec.ofNat 64 p.heads) := by
  rw [← sA_param17]; exact (hp.values (17, p.heads) (by simp [Params.scalarWords])).2
private theorem sA_fires_load32_cont {L : Launch} {g pc d r bw : Nat} {off : Int} {a : MemAccess}
    {t u : TState} {e : Event} {bv : BitVec 64}
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem a)) e (some u))
    (hsub : t.sub = 0) (hacc : t.acc = []) (hr : t.regs r = some (.bits 64 bv))
    (hrule : a.rule = some .threadAccess := by rfl)
    (hsp : a.locSpace? = some .global := by rfl)
    (hbase : a.addr.base = .reg r bw := by rfl)
    (hkind : a.kind = .load := by rfl)
    (hsem : a.sem = .weak := by rfl)
    (hnc : a.nc = false := by rfl)
    (hoff : a.addr.off = off := by rfl)
    (hd : a.regs = [d] := by rfl)
    (hw : a.elem.width = 32 := by rfl) :
    ∃ bs, e.kind = .rd (wordAcc (truncBits 64 bv + BitVec.ofInt 64 off).toNat) bs ∧
      (match rebuild 3 bs with
       | .ok v => u = PTX.next (setReg t d v)
       | .error f => u = { t with fault := some f }) := by
  simp only [eventTmpl] at hf
  rw [memTmpl_direct_weakLoad hrule hsp hbase hkind hsem, hnc, hoff, hd] at hf
  simp only [loadTmpl, hsub, bind, Except.bind, pure, Except.pure,
    effAddr, elemAcc, readBits, readReg, hr, hw, Nat.reduceDiv, List.length_singleton,
    Nat.mul_zero, Nat.mul_one, Bool.false_eq_true, ↓reduceIte,
    show ¬((4 : Nat) = 0) by decide, false_or] at hf
  by_cases hal : (truncBits 64 bv + BitVec.ofInt 64 off).toNat % 4 ≠ 0
  · rw [sA_if_pos hal] at hf
    simp only [Fires] at hf
    cases hf.2
  · rw [sA_if_neg hal] at hf
    simp only [Fires] at hf
    obtain ⟨bs, -, he, hu⟩ := hf
    refine ⟨bs, by rw [he]; rfl, ?_⟩
    cases hrb : rebuild 3 bs with
    | ok v =>
      simp only [afterLoad, hrb, hsub, hacc, List.nil_append, List.length_singleton,
        Nat.zero_add, Nat.lt_irrefl, ↓reduceIte, setRegs, setReg, Option.some.injEq] at hu
      rcases t with ⟨tpc, tregs, tcf, tsub, tacc, tflt⟩
      simp only at hsub hacc hu ⊢; subst hsub; subst hacc; exact hu
    | error f =>
      simp only [afterLoad, hrb, Option.some.injEq] at hu
      exact hu

private theorem sA_execPath_next {L : Launch} {g : Nat} {path : List (Nat × Instr)} {t : TState}
    (hf : t.fault = none) :
    execPath Assumptions.all L g path (PTX.next t) =
      execPath Assumptions.all L g path
        ⟨t.pc + 1, toRegsOver [] t.regs, t.cf, t.sub, t.acc, none⟩ := by
  cases t; cases hf; rfl

private theorem sA_start_over {p : Params} {L : Launch} {g w pc' sub : Nat} {t : TState}
    {cf : Option Bool} {acc : List Value} {m : List (Nat × Value)}
    (h : StartRegs p L g w t)
    (hf : startRegList.all (freshFrom (m.map Prod.fst)) = true := by
      simp only [List.map_cons, List.map_nil]; decide +kernel) :
    StartRegs p L g w ⟨pc', toRegsOver m t.regs, cf, sub, acc, none⟩ :=
  startRegs_frame h fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp hf r hr)


private theorem sA_skipFirst_eq {p : Params} {L : Launch} {g : Nat} : skipFirst p L g =
    !(decide (((truncBits 32 (BitVec.ofNat 64 (laneOf L g))).toNat : Int) ≠
        ((truncBits 32 (BitVec.ofInt 64 31)).toNat : Int)) &&
      decide (toSigned 32 (truncBits 32 (BitVec.ofNat 64 (laneOf L g))) <
        toSigned 32 (truncBits 32 (BitVec.ofNat 64 p.batch)))) := by
  simp only [skipFirst, scmpi, scmp, PTX.compare, laneW, r32, i32, PTX.V5.Core.truncBits_idem]

private theorem sA_skipLoop_eq {p : Params} {L : Launch} {g : Nat} {late : Bool} {grp : BitVec 64} :
    skipLoop p L g late grp =
      (decide (((truncBits 32 (BitVec.ofNat 64 (laneOf L g))).toNat : Int) =
          ((i32 31).toNat : Int)) ||
        decide (toSigned 32 (truncBits 32 (BitVec.ofNat 64 p.batch)) ≤
          toSigned 32 (truncBits 32 (truncBits 32 (r32 grp + i32 31) +
            truncBits 32 (BitVec.ofNat 64 (laneOf L g)))))) := by
  cases late <;>
  simp only [skipLoop, scmpi, scmp, PTX.compare, laneW, reqOf, batchOf, paramW, add32, addi, r32,
    PTX.V5.Core.truncBits_idem, ge_iff_le, Bool.false_eq_true, ↓reduceIte]

private theorem stepAt_setmax {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.setmax, v, k⟩ := by
  refine sAt_of_post Shard0.code_setMaxReg_0 rfl rfl ?_
  intro t e u hat hinv hf
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  subst hk0
  obtain ⟨hpc, hflt, hsub, hacc, hst, h178⟩ := hat
  simp only [SiteRegs] at h178
  sA_regs at h178
  simp only [Site.pc] at hpc
  simp only [accOf] at hacc
  obtain ⟨inst, he, hu⟩ := site_set_max_reg Shard0.code_setMaxReg_0 Shard0.code_setMaxReg_0
    (by decide) hf
  obtain rfl := Option.some.inj hu
  by_cases hgt : scmp .gt .s (laneW L g) (BitVec.ofNat 64 p.batch) = true
  · refine .lands (C := code p L g w)
      (d' := D.mk' (.down .first) { v with sc := { v.sc with w := i32 0 } })
      (by simp [code, succ, passStart, hgt]) Paths0.path_entry_47_ok ?_
    dsimp only [Lands]
    rw [sA_execPath_next hflt]
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · dsimp only [Paths0.path_entry_47]
      sA_ep [hpc, hsub, hacc, h178, hgt, sregValue]
    · refine ⟨rfl, rfl, rfl, rfl, sA_start_over hst, ?_⟩
      refine ⟨⟨?_, ?_⟩, fun h => absurd h (by decide), ?_⟩
      all_goals sA_regs
      all_goals sA_post [h178]
  · have hgt' : scmp .gt .s (laneW L g) (BitVec.ofNat 64 p.batch) = false := by simpa using hgt
    have h19 := hst.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    simp only [rStart_eq] at h19
    refine .lands (C := code p L g w) (d' := D.mk' (.word .first) v)
      (by simp [code, succ, passStart, hgt'])
      (Step.checkCodeTable_append Paths0.path_entry_47_ok Paths0.path_entry_48_ok) ?_
    dsimp only [Lands]
    rw [sA_execPath_next hflt]
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · dsimp only [Paths0.path_entry_47, Paths0.path_entry_48, List.append]
      sA_ep [hpc, hsub, hacc, h178, hgt', h19, sregValue]
    · refine ⟨rfl, rfl, rfl, rfl, sA_start_over hst, ?_⟩
      refine ⟨⟨?_, ?_⟩, fun h => absurd h (by decide), ?_⟩
      all_goals sA_regs
      all_goals sA_post [h178, h19]

private theorem sA_word_first {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.word .first, v, k⟩ := by
  refine sAt_of_post Shard0.code_load_0 rfl rfl ?_
  intro t e u hat hinv hf
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  subst hk0
  obtain ⟨hpc, hflt, hsub, hacc, hst, ⟨hlane, h178⟩, -, haddr⟩ := hat
  simp only [WordAddrRegs] at haddr
  sA_regs at hlane h178 haddr
  simp only [accOf] at hacc
  dsimp only [Shard0.instr_load_0] at hf
  obtain ⟨bs, he, hcont⟩ := sA_fires_load32_cont hf (by simpa using hsub) hacc haddr
  cases hrb : rebuild 3 bs with
  | error f =>
    rw [hrb] at hcont
    exact .fault (by simp [code, succ, he, hrb]) (by rw [hcont])
  | ok val =>
    rw [hrb] at hcont; subst hcont
    cases val with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        refine .here (C := code p L g w)
          (d' := D.mk' (.down .first) { v with sc := { v.sc with w := x } })
          (by simp [code, succ, he, hrb, word32]) ?_ (.inl rfl)
        refine ⟨by simp only [PTX.next, setReg, hpc, Site.pc],
          by simp [PTX.next, setReg, hflt], by simp [PTX.next, setReg, hsub],
          by simp [PTX.next, setReg, hacc, accOf],
          startRegs_frame hst (fun r hr => by
            simp only [PTX.next, setReg, Function.update]
            have : r ≠ 7159 := by revert hr r; decide +kernel
            simp [this]), ?_⟩
        refine ⟨⟨?_, ?_⟩, fun h => absurd h (by decide), ?_⟩
        all_goals sA_regs
        all_goals sA_post [hlane, h178, PTX.next, setReg, Function.update]
      · exact .stop (by simp [code, succ, he, hrb, word32, hbw])
    | _ => exact .stop (by simp [code, succ, he, hrb, word32])

private theorem sA_word_second {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.word .second, v, k⟩ := by
  refine sAt_of_post Shard1.code_load_32 rfl rfl ?_
  intro t e u hat hinv hf
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  subst hk0
  obtain ⟨hpc, hflt, hsub, hacc, hst, ⟨hlane, h1744, h193⟩, hring, haddr⟩ := hat
  obtain ⟨hslot, hpar⟩ := hring rfl
  simp only [WordAddrRegs] at haddr
  sA_regs at hlane h1744 h193 haddr hslot hpar
  simp only [accOf] at hacc
  dsimp only [Shard1.instr_load_32] at hf
  obtain ⟨bs, he, hcont⟩ := sA_fires_load32_cont hf (by simpa using hsub) hacc haddr
  cases hrb : rebuild 3 bs with
  | error f =>
    rw [hrb] at hcont
    exact .fault (by simp [code, succ, he, hrb]) (by rw [hcont])
  | ok val =>
    rw [hrb] at hcont; subst hcont
    cases val with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        refine .here (C := code p L g w)
          (d' := D.mk' (.down .second) { v with sc := { v.sc with w := x } })
          (by simp [code, succ, he, hrb, word32]) ?_ (.inl rfl)
        refine ⟨by simp only [PTX.next, setReg, hpc, Site.pc],
          by simp [PTX.next, setReg, hflt], by simp [PTX.next, setReg, hsub],
          by simp [PTX.next, setReg, hacc, accOf],
          startRegs_frame hst (fun r hr => by
            simp only [PTX.next, setReg, Function.update]
            have : r ≠ 7184 := by revert hr r; decide +kernel
            simp [this]), ?_⟩
        refine ⟨⟨?_, ?_, ?_⟩, fun _ => ⟨?_, ?_⟩, ?_⟩
        all_goals sA_regs
        all_goals sA_post [hlane, h1744, h193, hslot, hpar, PTX.next, setReg, Function.update]
      · exact .stop (by simp [code, succ, he, hrb, word32, hbw])
    | _ => exact .stop (by simp [code, succ, he, hrb, word32])

private theorem sA_word_loop {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.word .loop, v, k⟩ := by
  refine sAt_of_post Shard1.code_load_1 rfl rfl ?_
  intro t e u hat hinv hf
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  subst hk0
  obtain ⟨hpc, hflt, hsub, hacc, hst, ⟨hlane, h178, h205, h231, h239, h233, h229, h193⟩, -,
    haddr⟩ := hat
  simp only [WordAddrRegs] at haddr
  sA_regs at hlane h178 h205 h231 h239 h233 h229 h193 haddr
  simp only [Site.pc] at hpc
  simp only [accOf] at hacc
  dsimp only [Shard1.instr_load_1] at hf
  obtain ⟨bs, he, hcont⟩ := sA_fires_load32_cont hf (by simpa using hsub) hacc haddr
  cases hrb : rebuild 3 bs with
  | error f =>
    rw [hrb] at hcont
    exact .fault (by simp [code, succ, he, hrb]) (by rw [hcont])
  | ok val =>
    rw [hrb] at hcont; subst hcont
    cases val with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        refine .lands (C := code p L g w)
          (d' := D.mk' (.down .loop) { v with sc := { v.sc with w := x } })
          (by simp [code, succ, he, hrb, word32]) Paths1.path_entry_62_ok ?_
        dsimp only [Lands]
        rw [sA_execPath_next_setReg hflt]
        apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
        · dsimp only [Paths1.path_entry_62]
          sA_run [hpc, hsub, hacc, hlane]
        · refine ⟨rfl, rfl, rfl, rfl, sA_start_over hst, ?_⟩
          refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun h => absurd h (by decide), ?_, ?_⟩
          all_goals sA_regs
          all_goals sA_post [hlane, h178, h205, h231, h239, h233, h229, h193]
      · exact .stop (by simp [code, succ, he, hrb, word32, hbw])
    | _ => exact .stop (by simp [code, succ, he, hrb, word32])

private theorem sA_word_loop2 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.word .loop2, v, k⟩ := by
  refine sAt_of_post Shard1.code_load_33 rfl rfl ?_
  intro t e u hat hinv hf
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  subst hk0
  obtain ⟨hpc, hflt, hsub, hacc, hst, ⟨hlane, h1744, h1765, h1791, h1799, h1793, h1789⟩, hring,
    haddr⟩ := hat
  obtain ⟨hslot, hpar⟩ := hring rfl
  simp only [WordAddrRegs] at haddr
  sA_regs at hlane h1744 h1765 h1791 h1799 h1793 h1789 haddr hslot hpar
  simp only [Site.pc] at hpc
  simp only [accOf] at hacc
  dsimp only [Shard1.instr_load_33] at hf
  obtain ⟨bs, he, hcont⟩ := sA_fires_load32_cont hf (by simpa using hsub) hacc haddr
  cases hrb : rebuild 3 bs with
  | error f =>
    rw [hrb] at hcont
    exact .fault (by simp [code, succ, he, hrb]) (by rw [hcont])
  | ok val =>
    rw [hrb] at hcont; subst hcont
    cases val with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        refine .lands (C := code p L g w)
          (d' := D.mk' (.down .loop2) { v with sc := { v.sc with w := x } })
          (by simp [code, succ, he, hrb, word32]) Paths1.path_entry_393_ok ?_
        dsimp only [Lands]
        rw [sA_execPath_next_setReg hflt]
        apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
        · dsimp only [Paths1.path_entry_393]
          sA_run [hpc, hsub, hacc, hlane]
        · refine ⟨rfl, rfl, rfl, rfl, sA_start_over hst, ?_⟩
          refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ => ⟨?_, ?_⟩, ?_, ?_⟩
          all_goals sA_regs
          all_goals sA_post [hlane, h1744, h1765, h1791, h1799, h1793, h1789, hslot, hpar]
      · exact .stop (by simp [code, succ, he, hrb, word32, hbw])
    | _ => exact .stop (by simp [code, succ, he, hrb, word32])

private theorem stepAt_word {p : Params} {L : Launch} {g w : Nat} {sc : Scan} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.word sc, v, k⟩ := by
  cases sc
  · exact sA_word_first
  · exact sA_word_loop
  · exact sA_word_second
  · exact sA_word_loop2

private theorem sA_down_first_sk {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hst : StartRegs p L g w ⟨187, regs, cf, 0, [], none⟩)
    (hp17 : L.params
      "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
      ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensor\
      ptrbf16gmemalign16o1i64div8_0_param_17" = some (BitVec.ofNat 64 p.heads))
    (hlane : regs 1073 = some (w32 (laneW L g)))
    (h178 : regs 7170 = some (b32 p.batch))
    (hw : regs 7159 = some (w32 v.sc.w))
    (hsk : skipFirst p L g = true) :
    ∃ path, checkCodeTable kernel path ∧ Lands (code p L g w) path
      (D.mk' (.up .first 0)
        { v with sc := { v.sc with dn := x, tl := tlOf p L g .first v.sc x } })
      ⟨187 + 1, toRegsOver [(1707, w32 x)] regs, cf, 0, [], none⟩ := by
  have hsk' := hsk
  rw [sA_skipFirst_eq] at hsk'
  refine ⟨Paths0.path_entry_49 ++ Paths1.path_entry_51,
    Step.checkCodeTable_append Paths0.path_entry_49_ok Paths1.path_entry_51_ok, ?_⟩
  apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
  · dsimp only [Paths0.path_entry_49, Paths1.path_entry_51, List.append]
    sA_run [hw, hlane, h178, hsk', hp17]
  · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
    clear hst
    refine ⟨⟨?_, ?_⟩, fun h => absurd h (by decide),
      ?_, ?_, ?_, ?_⟩
    all_goals sA_regs
    · sA_post [hlane]
    · sA_post [h178]
    · sA_post [hp17]
    · sA_tl0 [hsk]
    · sA_tl0 [hsk]
    · sA_post [hsk]

private theorem sA_down_first_ns1 {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hst : StartRegs p L g w ⟨187, regs, cf, 0, [], none⟩)
    (hlane : regs 1073 = some (w32 (laneW L g)))
    (h178 : regs 7170 = some (b32 p.batch))
    (hw : regs 7159 = some (w32 v.sc.w))
    (hsk : skipFirst p L g = false) :
    ∃ t1, execPath Assumptions.all L g Paths0.path_entry_49
      ⟨187 + 1, toRegsOver [(1707, w32 x)] regs, cf, 0, [], none⟩ = some t1 ∧
      t1.pc = 195 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      StartRegs p L g w t1 ∧
      t1.regs 1073 = some (w32 (laneW L g)) ∧
      t1.regs 7170 = some (b32 p.batch) ∧
      t1.regs 64 = some (.pred false) ∧
      t1.regs 1074 = some (w32 (sub32 x v.sc.w)) := by
  have hsk' := hsk
  rw [sA_skipFirst_eq] at hsk'
  apply Exists.intro; constructor
  · dsimp only [Paths0.path_entry_49]
    sA_run [hw, hlane, h178, hsk']
  refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_, ?_, ?_, ?_⟩
  · sA_post [hlane]
  · sA_post [h178]
  · sA_post [hsk']
  · sA_post [hw]

private theorem sA_down_first_ns2 {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {t1 : TState}
    (hp17 : L.params
      "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
      ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensor\
      ptrbf16gmemalign16o1i64div8_0_param_17" = some (BitVec.ofNat 64 p.heads))
    (hpc : t1.pc = 195) (hflt : t1.fault = none) (hsub : t1.sub = 0) (hacc : t1.acc = [])
    (hst : StartRegs p L g w t1)
    (hlane : t1.regs 1073 = some (w32 (laneW L g)))
    (h178 : t1.regs 7170 = some (b32 p.batch))
    (h64 : t1.regs 64 = some (.pred false))
    (hr : t1.regs 1074 = some (w32 (sub32 x v.sc.w)))
    (hsk : skipFirst p L g = false) :
    Lands (code p L g w) (Paths1.path_entry_50 ++ Paths1.path_entry_51)
      (D.mk' (.up .first 0)
        { v with sc := { v.sc with dn := x, tl := tlOf p L g .first v.sc x } }) t1 := by
  rcases t1 with ⟨tpc, regs, cf, sub, acc, fault⟩
  simp only at hpc hflt hsub hacc hlane h178 h64 hr
  subst hpc hflt hsub hacc
  generalize hrr : sub32 x v.sc.w = r at hr
  apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
  · dsimp only [Paths1.path_entry_50, Paths1.path_entry_51, List.append]
    rw [← toRegsOver_nil_eq regs]
    sA_run [hr, hlane, hp17]
  · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
    clear hst
    refine ⟨⟨?_, ?_⟩, fun h => absurd h (by decide),
      ?_, ?_, ?_, ?_⟩
    all_goals sA_regs
    · sA_post [hlane]
    · sA_post [h178]
    · sA_post [hp17]
    · sA_tl [hsk, hrr]
    · sA_tl [hsk, hrr]
    · sA_post [h64, hsk]

private theorem sA_down_first_ns {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hst : StartRegs p L g w ⟨187, regs, cf, 0, [], none⟩)
    (hp17 : L.params
      "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
      ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensor\
      ptrbf16gmemalign16o1i64div8_0_param_17" = some (BitVec.ofNat 64 p.heads))
    (hlane : regs 1073 = some (w32 (laneW L g)))
    (h178 : regs 7170 = some (b32 p.batch))
    (hw : regs 7159 = some (w32 v.sc.w))
    (hsk : skipFirst p L g = false) :
    ∃ path, checkCodeTable kernel path ∧ Lands (code p L g w) path
      (D.mk' (.up .first 0)
        { v with sc := { v.sc with dn := x, tl := tlOf p L g .first v.sc x } })
      ⟨187 + 1, toRegsOver [(1707, w32 x)] regs, cf, 0, [], none⟩ := by
  obtain ⟨t1, hx1, hpc1, hflt1, hsub1, hacc1, hst1,
    hlane, h178, h64, hr⟩ :=
    sA_down_first_ns1 (x := x) hst hlane h178 hw hsk
  obtain ⟨t2, hx2, hat2, hinv2⟩ :=
    sA_down_first_ns2 hp17 hpc1 hflt1 hsub1 hacc1 hst1
      hlane h178 h64 hr hsk
  refine ⟨Paths0.path_entry_49 ++ (Paths1.path_entry_50 ++ Paths1.path_entry_51),
    Step.checkCodeTable_append Paths0.path_entry_49_ok
      (Step.checkCodeTable_append Paths1.path_entry_50_ok Paths1.path_entry_51_ok),
    t2, ?_, hat2, hinv2⟩
  rw [execPath_append, hx1, Option.bind_some]; exact hx2

private theorem sA_down_loop_sk {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hst : StartRegs p L g w ⟨247, regs, cf, 0, [], none⟩)
    (hlane : regs 1073 = some (w32 (laneW L g)))
    (h178 : regs 7170 = some (b32 p.batch))
    (h205 : regs 7136 = some (w32 (headsW p)))
    (h231 : regs 1075 = some (w32 (addi (ctaW L g) 1)))
    (h239 : regs 1077 = some (w32 (reqOf L g v.sc.grp)))
    (h233 : regs 7160 = some (w32 v.sc.acc))
    (h229 : regs 7165 = some (w32 (min32 (addi v.sc.grp 31) (batchOf p false))))
    (h193 : regs 64 = some (.pred (skipFirst p L g)))
    (hw : regs 7161 = some (w32 v.sc.w))
    (h31 : regs 76 = some (.pred (scmpi .eq .b (laneW L g) 31)))
    (hsk : skipLoop p L g false v.sc.grp = true) :
    ∃ path, checkCodeTable kernel path ∧ Lands (code p L g w) path
      (D.mk' (.up .loop 0)
        { v with sc := { v.sc with dn := x, tl := tlOf p L g .loop v.sc x } })
      ⟨247 + 1, toRegsOver [(1728, w32 x)] regs, cf, 0, [], none⟩ := by
  have hsk' := hsk
  rw [sA_skipLoop_eq] at hsk'
  refine ⟨Paths1.path_entry_63 ++ Paths1.path_entry_65,
    Step.checkCodeTable_append Paths1.path_entry_63_ok Paths1.path_entry_65_ok, ?_⟩
  apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
  · dsimp only [Paths1.path_entry_63, Paths1.path_entry_65, List.append]
    sA_run [hw, hlane, h178, h239, h31, hsk']
  · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
    clear hst
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun h => absurd h (by decide),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals sA_regs
    · sA_post [hlane]
    · sA_post [h178]
    · sA_post [h205]
    · sA_post [h231]
    · sA_post [h239]
    · sA_post [h233]
    · sA_post [h229]
    · sA_post [h193]
    · sA_post [hlane]
    · sA_post [hlane]
    · sA_post [hlane]
    · sA_post [hlane]
    · sA_post [hlane]
    · sA_tl0 [hsk]
    · sA_tl0 [hsk]

private theorem sA_down_loop_ns1 {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hst : StartRegs p L g w ⟨247, regs, cf, 0, [], none⟩)
    (hlane : regs 1073 = some (w32 (laneW L g)))
    (h178 : regs 7170 = some (b32 p.batch))
    (h205 : regs 7136 = some (w32 (headsW p)))
    (h231 : regs 1075 = some (w32 (addi (ctaW L g) 1)))
    (h239 : regs 1077 = some (w32 (reqOf L g v.sc.grp)))
    (h233 : regs 7160 = some (w32 v.sc.acc))
    (h229 : regs 7165 = some (w32 (min32 (addi v.sc.grp 31) (batchOf p false))))
    (h193 : regs 64 = some (.pred (skipFirst p L g)))
    (hw : regs 7161 = some (w32 v.sc.w))
    (h31 : regs 76 = some (.pred (scmpi .eq .b (laneW L g) 31)))
    (hsk : skipLoop p L g false v.sc.grp = false) :
    ∃ t1, execPath Assumptions.all L g Paths1.path_entry_63
      ⟨247 + 1, toRegsOver [(1728, w32 x)] regs, cf, 0, [], none⟩ = some t1 ∧
      t1.pc = 253 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      StartRegs p L g w t1 ∧
      t1.regs 1073 = some (w32 (laneW L g)) ∧
      t1.regs 7170 = some (b32 p.batch) ∧
      t1.regs 7136 = some (w32 (headsW p)) ∧
      t1.regs 1075 = some (w32 (addi (ctaW L g) 1)) ∧
      t1.regs 1077 = some (w32 (reqOf L g v.sc.grp)) ∧
      t1.regs 7160 = some (w32 v.sc.acc) ∧
      t1.regs 7165 = some (w32 (min32 (addi v.sc.grp 31) (batchOf p false))) ∧
      t1.regs 64 = some (.pred (skipFirst p L g)) ∧
      t1.regs 1078 = some (w32 (sub32 x v.sc.w)) := by
  have hsk' := hsk
  rw [sA_skipLoop_eq] at hsk'
  apply Exists.intro; constructor
  · dsimp only [Paths1.path_entry_63]
    sA_run [hw, hlane, h178, h239, h31, hsk']
  refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · sA_post [hlane]
  · sA_post [h178]
  · sA_post [h205]
  · sA_post [h231]
  · sA_post [h239]
  · sA_post [h233]
  · sA_post [h229]
  · sA_post [h193]
  · sA_post [hw]

private theorem sA_down_loop_ns2 {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {t1 : TState}
    (hpc : t1.pc = 253) (hflt : t1.fault = none) (hsub : t1.sub = 0) (hacc : t1.acc = [])
    (hst : StartRegs p L g w t1)
    (hlane : t1.regs 1073 = some (w32 (laneW L g)))
    (h178 : t1.regs 7170 = some (b32 p.batch))
    (h205 : t1.regs 7136 = some (w32 (headsW p)))
    (h231 : t1.regs 1075 = some (w32 (addi (ctaW L g) 1)))
    (h239 : t1.regs 1077 = some (w32 (reqOf L g v.sc.grp)))
    (h233 : t1.regs 7160 = some (w32 v.sc.acc))
    (h229 : t1.regs 7165 = some (w32 (min32 (addi v.sc.grp 31) (batchOf p false))))
    (h193 : t1.regs 64 = some (.pred (skipFirst p L g)))
    (hr : t1.regs 1078 = some (w32 (sub32 x v.sc.w)))
    (hsk : skipLoop p L g false v.sc.grp = false) :
    Lands (code p L g w) (Paths1.path_entry_64 ++ Paths1.path_entry_65)
      (D.mk' (.up .loop 0)
        { v with sc := { v.sc with dn := x, tl := tlOf p L g .loop v.sc x } }) t1 := by
  rcases t1 with ⟨tpc, regs, cf, sub, acc, fault⟩
  simp only at hpc hflt hsub hacc hlane h178 h205 h231 h239 h233 h229 h193 hr
  subst hpc hflt hsub hacc
  generalize hrr : sub32 x v.sc.w = r at hr
  apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
  · dsimp only [Paths1.path_entry_64, Paths1.path_entry_65, List.append]
    rw [← toRegsOver_nil_eq regs]
    sA_run [hr, hlane]
  · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
    clear hst
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun h => absurd h (by decide),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals sA_regs
    · sA_post [hlane]
    · sA_post [h178]
    · sA_post [h205]
    · sA_post [h231]
    · sA_post [h239]
    · sA_post [h233]
    · sA_post [h229]
    · sA_post [h193]
    · sA_post [hlane]
    · sA_post [hlane]
    · sA_post [hlane]
    · sA_post [hlane]
    · sA_post [hlane]
    · sA_tl [hsk, hrr]
    · sA_tl [hsk, hrr]

private theorem sA_down_loop_ns {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hst : StartRegs p L g w ⟨247, regs, cf, 0, [], none⟩)
    (hlane : regs 1073 = some (w32 (laneW L g)))
    (h178 : regs 7170 = some (b32 p.batch))
    (h205 : regs 7136 = some (w32 (headsW p)))
    (h231 : regs 1075 = some (w32 (addi (ctaW L g) 1)))
    (h239 : regs 1077 = some (w32 (reqOf L g v.sc.grp)))
    (h233 : regs 7160 = some (w32 v.sc.acc))
    (h229 : regs 7165 = some (w32 (min32 (addi v.sc.grp 31) (batchOf p false))))
    (h193 : regs 64 = some (.pred (skipFirst p L g)))
    (hw : regs 7161 = some (w32 v.sc.w))
    (h31 : regs 76 = some (.pred (scmpi .eq .b (laneW L g) 31)))
    (hsk : skipLoop p L g false v.sc.grp = false) :
    ∃ path, checkCodeTable kernel path ∧ Lands (code p L g w) path
      (D.mk' (.up .loop 0)
        { v with sc := { v.sc with dn := x, tl := tlOf p L g .loop v.sc x } })
      ⟨247 + 1, toRegsOver [(1728, w32 x)] regs, cf, 0, [], none⟩ := by
  obtain ⟨t1, hx1, hpc1, hflt1, hsub1, hacc1, hst1,
    hlane, h178, h205, h231, h239, h233, h229, h193, hr⟩ :=
    sA_down_loop_ns1 (x := x) hst hlane h178 h205 h231 h239 h233 h229 h193 hw h31 hsk
  obtain ⟨t2, hx2, hat2, hinv2⟩ :=
    sA_down_loop_ns2 hpc1 hflt1 hsub1 hacc1 hst1
      hlane h178 h205 h231 h239 h233 h229 h193 hr hsk
  refine ⟨Paths1.path_entry_63 ++ (Paths1.path_entry_64 ++ Paths1.path_entry_65),
    Step.checkCodeTable_append Paths1.path_entry_63_ok
      (Step.checkCodeTable_append Paths1.path_entry_64_ok Paths1.path_entry_65_ok),
    t2, ?_, hat2, hinv2⟩
  rw [execPath_append, hx1, Option.bind_some]; exact hx2

private theorem sA_down_second_sk {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hst : StartRegs p L g w ⟨1751, regs, cf, 0, [], none⟩)
    (hp17 : L.params
      "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
      ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensor\
      ptrbf16gmemalign16o1i64div8_0_param_17" = some (BitVec.ofNat 64 p.heads))
    (hlane : regs 1073 = some (w32 (laneW L g)))
    (h1744 : regs 7145 = some (w32 (paramW p.batch)))
    (h193 : regs 64 = some (.pred (skipFirst p L g)))
    (hslot : regs 7179 = some (w32 v.slot))
    (hpar : regs 7180 = some (w32 v.par))
    (hw : regs 7184 = some (w32 v.sc.w))
    (hsk : skipFirst p L g = true) :
    ∃ path, checkCodeTable kernel path ∧ Lands (code p L g w) path
      (D.mk' (.up .second 0)
        { v with sc := { v.sc with dn := x, tl := tlOf p L g .second v.sc x } })
      ⟨1751 + 1, toRegsOver [(2239, w32 x)] regs, cf, 0, [], none⟩ := by
  have hsk' := hsk
  rw [sA_skipFirst_eq] at hsk'
  refine ⟨Paths1.path_entry_380 ++ Paths1.path_entry_382,
    Step.checkCodeTable_append Paths1.path_entry_380_ok Paths1.path_entry_382_ok, ?_⟩
  apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
  · dsimp only [Paths1.path_entry_380, Paths1.path_entry_382, List.append]
    sA_run [hw, hlane, h193, hsk', hp17]
  · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
    clear hst
    refine ⟨⟨?_, ?_, ?_⟩, fun _ => ⟨?_, ?_⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals sA_regs
    · sA_post [hlane]
    · sA_post [h1744]
    · sA_post [h193]
    · sA_post [hslot]
    · sA_post [hpar]
    · sA_post [hp17]
    · sA_post [hlane]
    · sA_post [hlane]
    · sA_post [hlane]
    · sA_post [hlane]
    · sA_post [hlane]
    · sA_tl0 [hsk]
    · sA_tl0 [hsk]

private theorem sA_down_second_ns1 {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hst : StartRegs p L g w ⟨1751, regs, cf, 0, [], none⟩)
    (hlane : regs 1073 = some (w32 (laneW L g)))
    (h1744 : regs 7145 = some (w32 (paramW p.batch)))
    (h193 : regs 64 = some (.pred (skipFirst p L g)))
    (hslot : regs 7179 = some (w32 v.slot))
    (hpar : regs 7180 = some (w32 v.par))
    (hw : regs 7184 = some (w32 v.sc.w))
    (hsk : skipFirst p L g = false) :
    ∃ t1, execPath Assumptions.all L g Paths1.path_entry_380
      ⟨1751 + 1, toRegsOver [(2239, w32 x)] regs, cf, 0, [], none⟩ = some t1 ∧
      t1.pc = 1755 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      StartRegs p L g w t1 ∧
      t1.regs 1073 = some (w32 (laneW L g)) ∧
      t1.regs 7145 = some (w32 (paramW p.batch)) ∧
      t1.regs 64 = some (.pred (skipFirst p L g)) ∧
      t1.regs 7179 = some (w32 v.slot) ∧
      t1.regs 7180 = some (w32 v.par) ∧
      t1.regs 1172 = some (w32 (sub32 x v.sc.w)) := by
  have hsk' := hsk
  rw [sA_skipFirst_eq] at hsk'
  apply Exists.intro; constructor
  · dsimp only [Paths1.path_entry_380]
    sA_run [hw, hlane, h193, hsk']
  refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · sA_post [hlane]
  · sA_post [h1744]
  · sA_post [h193]
  · sA_post [hslot]
  · sA_post [hpar]
  · sA_post [hw]

private theorem sA_down_second_ns2 {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {t1 : TState}
    (hp17 : L.params
      "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
      ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensor\
      ptrbf16gmemalign16o1i64div8_0_param_17" = some (BitVec.ofNat 64 p.heads))
    (hpc : t1.pc = 1755) (hflt : t1.fault = none) (hsub : t1.sub = 0) (hacc : t1.acc = [])
    (hst : StartRegs p L g w t1)
    (hlane : t1.regs 1073 = some (w32 (laneW L g)))
    (h1744 : t1.regs 7145 = some (w32 (paramW p.batch)))
    (h193 : t1.regs 64 = some (.pred (skipFirst p L g)))
    (hslot : t1.regs 7179 = some (w32 v.slot))
    (hpar : t1.regs 7180 = some (w32 v.par))
    (hr : t1.regs 1172 = some (w32 (sub32 x v.sc.w)))
    (hsk : skipFirst p L g = false) :
    Lands (code p L g w) (Paths1.path_entry_381 ++ Paths1.path_entry_382)
      (D.mk' (.up .second 0)
        { v with sc := { v.sc with dn := x, tl := tlOf p L g .second v.sc x } }) t1 := by
  rcases t1 with ⟨tpc, regs, cf, sub, acc, fault⟩
  simp only at hpc hflt hsub hacc hlane h1744 h193 hslot hpar hr
  subst hpc hflt hsub hacc
  generalize hrr : sub32 x v.sc.w = r at hr
  apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
  · dsimp only [Paths1.path_entry_381, Paths1.path_entry_382, List.append]
    rw [← toRegsOver_nil_eq regs]
    sA_run [hr, hlane, hp17]
  · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
    clear hst
    refine ⟨⟨?_, ?_, ?_⟩, fun _ => ⟨?_, ?_⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals sA_regs
    · sA_post [hlane]
    · sA_post [h1744]
    · sA_post [h193]
    · sA_post [hslot]
    · sA_post [hpar]
    · sA_post [hp17]
    · sA_post [hlane]
    · sA_post [hlane]
    · sA_post [hlane]
    · sA_post [hlane]
    · sA_post [hlane]
    · sA_tl [hsk, hrr]
    · sA_tl [hsk, hrr]

private theorem sA_down_second_ns {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hst : StartRegs p L g w ⟨1751, regs, cf, 0, [], none⟩)
    (hp17 : L.params
      "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
      ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensor\
      ptrbf16gmemalign16o1i64div8_0_param_17" = some (BitVec.ofNat 64 p.heads))
    (hlane : regs 1073 = some (w32 (laneW L g)))
    (h1744 : regs 7145 = some (w32 (paramW p.batch)))
    (h193 : regs 64 = some (.pred (skipFirst p L g)))
    (hslot : regs 7179 = some (w32 v.slot))
    (hpar : regs 7180 = some (w32 v.par))
    (hw : regs 7184 = some (w32 v.sc.w))
    (hsk : skipFirst p L g = false) :
    ∃ path, checkCodeTable kernel path ∧ Lands (code p L g w) path
      (D.mk' (.up .second 0)
        { v with sc := { v.sc with dn := x, tl := tlOf p L g .second v.sc x } })
      ⟨1751 + 1, toRegsOver [(2239, w32 x)] regs, cf, 0, [], none⟩ := by
  obtain ⟨t1, hx1, hpc1, hflt1, hsub1, hacc1, hst1,
    hlane, h1744, h193, hslot, hpar, hr⟩ :=
    sA_down_second_ns1 (x := x) hst hlane h1744 h193 hslot hpar hw hsk
  obtain ⟨t2, hx2, hat2, hinv2⟩ :=
    sA_down_second_ns2 hp17 hpc1 hflt1 hsub1 hacc1 hst1
      hlane h1744 h193 hslot hpar hr hsk
  refine ⟨Paths1.path_entry_380 ++ (Paths1.path_entry_381 ++ Paths1.path_entry_382),
    Step.checkCodeTable_append Paths1.path_entry_380_ok
      (Step.checkCodeTable_append Paths1.path_entry_381_ok Paths1.path_entry_382_ok),
    t2, ?_, hat2, hinv2⟩
  rw [execPath_append, hx1, Option.bind_some]; exact hx2

private theorem sA_down_loop2_sk {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hst : StartRegs p L g w ⟨1807, regs, cf, 0, [], none⟩)
    (hlane : regs 1073 = some (w32 (laneW L g)))
    (h1744 : regs 7145 = some (w32 (paramW p.batch)))
    (h1765 : regs 7137 = some (w32 (headsW p)))
    (h1791 : regs 1173 = some (w32 (addi (ctaW L g) 1)))
    (h1799 : regs 1175 = some (w32 (reqOf L g v.sc.grp)))
    (h1793 : regs 7185 = some (w32 v.sc.acc))
    (h1789 : regs 7190 = some (w32 (min32 (addi v.sc.grp 31) (batchOf p true))))
    (hslot : regs 7179 = some (w32 v.slot))
    (hpar : regs 7180 = some (w32 v.par))
    (hw : regs 7186 = some (w32 v.sc.w))
    (h31 : regs 243 = some (.pred (scmpi .eq .b (laneW L g) 31)))
    (hsk : skipLoop p L g true v.sc.grp = true) :
    ∃ path, checkCodeTable kernel path ∧ Lands (code p L g w) path
      (D.mk' (.up .loop2 0)
        { v with sc := { v.sc with dn := x, tl := tlOf p L g .loop2 v.sc x } })
      ⟨1807 + 1, toRegsOver [(2260, w32 x)] regs, cf, 0, [], none⟩ := by
  have hsk' := hsk
  rw [sA_skipLoop_eq] at hsk'
  refine ⟨Paths1.path_entry_394 ++ Paths1.path_entry_396,
    Step.checkCodeTable_append Paths1.path_entry_394_ok Paths1.path_entry_396_ok, ?_⟩
  apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
  · dsimp only [Paths1.path_entry_394, Paths1.path_entry_396, List.append]
    sA_run [hw, hlane, h1744, h1799, h31, hsk']
  · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
    clear hst
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ => ⟨?_, ?_⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals sA_regs
    · sA_post [hlane]
    · sA_post [h1744]
    · sA_post [h1765]
    · sA_post [h1791]
    · sA_post [h1799]
    · sA_post [h1793]
    · sA_post [h1789]
    · sA_post [hslot]
    · sA_post [hpar]
    · sA_post [hlane]
    · sA_post [hlane]
    · sA_post [hlane]
    · sA_post [hlane]
    · sA_post [hlane]
    · sA_tl0 [hsk]
    · sA_tl0 [hsk]

private theorem sA_down_loop2_ns1 {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hst : StartRegs p L g w ⟨1807, regs, cf, 0, [], none⟩)
    (hlane : regs 1073 = some (w32 (laneW L g)))
    (h1744 : regs 7145 = some (w32 (paramW p.batch)))
    (h1765 : regs 7137 = some (w32 (headsW p)))
    (h1791 : regs 1173 = some (w32 (addi (ctaW L g) 1)))
    (h1799 : regs 1175 = some (w32 (reqOf L g v.sc.grp)))
    (h1793 : regs 7185 = some (w32 v.sc.acc))
    (h1789 : regs 7190 = some (w32 (min32 (addi v.sc.grp 31) (batchOf p true))))
    (hslot : regs 7179 = some (w32 v.slot))
    (hpar : regs 7180 = some (w32 v.par))
    (hw : regs 7186 = some (w32 v.sc.w))
    (h31 : regs 243 = some (.pred (scmpi .eq .b (laneW L g) 31)))
    (hsk : skipLoop p L g true v.sc.grp = false) :
    ∃ t1, execPath Assumptions.all L g Paths1.path_entry_394
      ⟨1807 + 1, toRegsOver [(2260, w32 x)] regs, cf, 0, [], none⟩ = some t1 ∧
      t1.pc = 1813 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      StartRegs p L g w t1 ∧
      t1.regs 1073 = some (w32 (laneW L g)) ∧
      t1.regs 7145 = some (w32 (paramW p.batch)) ∧
      t1.regs 7137 = some (w32 (headsW p)) ∧
      t1.regs 1173 = some (w32 (addi (ctaW L g) 1)) ∧
      t1.regs 1175 = some (w32 (reqOf L g v.sc.grp)) ∧
      t1.regs 7185 = some (w32 v.sc.acc) ∧
      t1.regs 7190 = some (w32 (min32 (addi v.sc.grp 31) (batchOf p true))) ∧
      t1.regs 7179 = some (w32 v.slot) ∧
      t1.regs 7180 = some (w32 v.par) ∧
      t1.regs 1176 = some (w32 (sub32 x v.sc.w)) := by
  have hsk' := hsk
  rw [sA_skipLoop_eq] at hsk'
  apply Exists.intro; constructor
  · dsimp only [Paths1.path_entry_394]
    sA_run [hw, hlane, h1744, h1799, h31, hsk']
  refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · sA_post [hlane]
  · sA_post [h1744]
  · sA_post [h1765]
  · sA_post [h1791]
  · sA_post [h1799]
  · sA_post [h1793]
  · sA_post [h1789]
  · sA_post [hslot]
  · sA_post [hpar]
  · sA_post [hw]

private theorem sA_down_loop2_ns2 {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {t1 : TState}
    (hpc : t1.pc = 1813) (hflt : t1.fault = none) (hsub : t1.sub = 0) (hacc : t1.acc = [])
    (hst : StartRegs p L g w t1)
    (hlane : t1.regs 1073 = some (w32 (laneW L g)))
    (h1744 : t1.regs 7145 = some (w32 (paramW p.batch)))
    (h1765 : t1.regs 7137 = some (w32 (headsW p)))
    (h1791 : t1.regs 1173 = some (w32 (addi (ctaW L g) 1)))
    (h1799 : t1.regs 1175 = some (w32 (reqOf L g v.sc.grp)))
    (h1793 : t1.regs 7185 = some (w32 v.sc.acc))
    (h1789 : t1.regs 7190 = some (w32 (min32 (addi v.sc.grp 31) (batchOf p true))))
    (hslot : t1.regs 7179 = some (w32 v.slot))
    (hpar : t1.regs 7180 = some (w32 v.par))
    (hr : t1.regs 1176 = some (w32 (sub32 x v.sc.w)))
    (hsk : skipLoop p L g true v.sc.grp = false) :
    Lands (code p L g w) (Paths1.path_entry_395 ++ Paths1.path_entry_396)
      (D.mk' (.up .loop2 0)
        { v with sc := { v.sc with dn := x, tl := tlOf p L g .loop2 v.sc x } }) t1 := by
  rcases t1 with ⟨tpc, regs, cf, sub, acc, fault⟩
  simp only at hpc hflt hsub hacc hlane h1744 h1765 h1791 h1799 h1793 h1789 hslot hpar hr
  subst hpc hflt hsub hacc
  generalize hrr : sub32 x v.sc.w = r at hr
  apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
  · dsimp only [Paths1.path_entry_395, Paths1.path_entry_396, List.append]
    rw [← toRegsOver_nil_eq regs]
    sA_run [hr, hlane]
  · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
    clear hst
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ => ⟨?_, ?_⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals sA_regs
    · sA_post [hlane]
    · sA_post [h1744]
    · sA_post [h1765]
    · sA_post [h1791]
    · sA_post [h1799]
    · sA_post [h1793]
    · sA_post [h1789]
    · sA_post [hslot]
    · sA_post [hpar]
    · sA_post [hlane]
    · sA_post [hlane]
    · sA_post [hlane]
    · sA_post [hlane]
    · sA_post [hlane]
    · sA_tl [hsk, hrr]
    · sA_tl [hsk, hrr]

private theorem sA_down_loop2_ns {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hst : StartRegs p L g w ⟨1807, regs, cf, 0, [], none⟩)
    (hlane : regs 1073 = some (w32 (laneW L g)))
    (h1744 : regs 7145 = some (w32 (paramW p.batch)))
    (h1765 : regs 7137 = some (w32 (headsW p)))
    (h1791 : regs 1173 = some (w32 (addi (ctaW L g) 1)))
    (h1799 : regs 1175 = some (w32 (reqOf L g v.sc.grp)))
    (h1793 : regs 7185 = some (w32 v.sc.acc))
    (h1789 : regs 7190 = some (w32 (min32 (addi v.sc.grp 31) (batchOf p true))))
    (hslot : regs 7179 = some (w32 v.slot))
    (hpar : regs 7180 = some (w32 v.par))
    (hw : regs 7186 = some (w32 v.sc.w))
    (h31 : regs 243 = some (.pred (scmpi .eq .b (laneW L g) 31)))
    (hsk : skipLoop p L g true v.sc.grp = false) :
    ∃ path, checkCodeTable kernel path ∧ Lands (code p L g w) path
      (D.mk' (.up .loop2 0)
        { v with sc := { v.sc with dn := x, tl := tlOf p L g .loop2 v.sc x } })
      ⟨1807 + 1, toRegsOver [(2260, w32 x)] regs, cf, 0, [], none⟩ := by
  obtain ⟨t1, hx1, hpc1, hflt1, hsub1, hacc1, hst1,
    hlane, h1744, h1765, h1791, h1799, h1793, h1789, hslot, hpar, hr⟩ :=
    sA_down_loop2_ns1 (x := x) hst hlane h1744 h1765 h1791 h1799 h1793 h1789 hslot hpar hw h31 hsk
  obtain ⟨t2, hx2, hat2, hinv2⟩ :=
    sA_down_loop2_ns2 hpc1 hflt1 hsub1 hacc1 hst1
      hlane h1744 h1765 h1791 h1799 h1793 h1789 hslot hpar hr hsk
  refine ⟨Paths1.path_entry_394 ++ (Paths1.path_entry_395 ++ Paths1.path_entry_396),
    Step.checkCodeTable_append Paths1.path_entry_394_ok
      (Step.checkCodeTable_append Paths1.path_entry_395_ok Paths1.path_entry_396_ok),
    t2, ?_, hat2, hinv2⟩
  rw [execPath_append, hx1, Option.bind_some]; exact hx2

private theorem sA_down_first {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.down .first, v, k⟩ := by
  have hp17 := sA_lParam17 hp
  have hc : kernel.code[187]? = some ⟨none, .warp ⟨.shfl .down, some (.int .b 32), [some 1707],
      [.reg 7159, .imm ((1 : Nat) : Int), .imm ((31 : Nat) : Int)], some (.imm (-1))⟩⟩ :=
    Shard0.code_shfl_3
  have hn : ∀ (a : Value) (bb cc : Nat) (recv : Value) (ok : Bool),
      (code p L g w).next ⟨.down .first, v, k⟩ ⟨187, .shfl .down a bb cc recv ok⟩ =
      word32 recv (fun x => D.mk' (.up .first 0)
        { v with sc := { v.sc with dn := x, tl := tlOf p L g .first v.sc x } }) := by
    intros; rfl
  refine sA_shfl_site hp (val := v.sc.w) rfl (by simp [Site.midOk]) hc
    (by decide) (by decide) ?_ hn ?_
  · intro t hat
    obtain ⟨-, -, -, -, -, -, -, hu⟩ := hat
    sA_regs at hu; exact hu
  · intro t x hat _ hsub hacc
    obtain ⟨hpc, hflt, -, -, hst, ⟨hlane, h178⟩, -, hw⟩ := hat
    sA_regs at hlane h178 hw
    rcases t with ⟨tpc, regs, cf, sub, acc, fault⟩
    simp only at hpc hflt hsub hacc hlane h178 hw
    subst hflt hsub hacc
    have hpc : tpc = 187 := hpc
    subst hpc
    cases hsk : skipFirst p L g
    · exact sA_down_first_ns hst hp17 hlane h178 hw hsk
    · exact sA_down_first_sk hst hp17 hlane h178 hw hsk

private theorem sA_down_loop {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.down .loop, v, k⟩ := by
  have hc : kernel.code[247]? = some ⟨none, .warp ⟨.shfl .down, some (.int .b 32), [some 1728],
      [.reg 7161, .imm ((1 : Nat) : Int), .imm ((31 : Nat) : Int)], some (.imm (-1))⟩⟩ :=
    Shard1.code_shfl_10
  have hn : ∀ (a : Value) (bb cc : Nat) (recv : Value) (ok : Bool),
      (code p L g w).next ⟨.down .loop, v, k⟩ ⟨247, .shfl .down a bb cc recv ok⟩ =
      word32 recv (fun x => D.mk' (.up .loop 0)
        { v with sc := { v.sc with dn := x, tl := tlOf p L g .loop v.sc x } }) := by
    intros; rfl
  refine sA_shfl_site hp (val := v.sc.w) rfl (by simp [Site.midOk]) hc
    (by decide) (by decide) ?_ hn ?_
  · intro t hat
    obtain ⟨-, -, -, -, -, -, -, hu, -⟩ := hat
    sA_regs at hu; exact hu
  · intro t x hat _ hsub hacc
    obtain ⟨hpc, hflt, -, -, hst, ⟨hlane, h178, h205, h231, h239, h233, h229, h193⟩, -,
      hw, h31⟩ := hat
    sA_regs at hlane h178 h205 h231 h239 h233 h229 h193 hw h31
    rcases t with ⟨tpc, regs, cf, sub, acc, fault⟩
    simp only at hpc hflt hsub hacc hlane h178 h205 h231 h239 h233 h229 h193 hw h31
    subst hflt hsub hacc
    have hpc : tpc = 247 := hpc
    subst hpc
    cases hsk : skipLoop p L g false v.sc.grp
    · exact sA_down_loop_ns hst hlane h178 h205 h231 h239 h233 h229 h193 hw h31 hsk
    · exact sA_down_loop_sk hst hlane h178 h205 h231 h239 h233 h229 h193 hw h31 hsk

private theorem sA_down_second {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.down .second, v, k⟩ := by
  have hp17 := sA_lParam17 hp
  have hc : kernel.code[1751]? = some ⟨none, .warp ⟨.shfl .down, some (.int .b 32), [some 2239],
      [.reg 7184, .imm ((1 : Nat) : Int), .imm ((31 : Nat) : Int)], some (.imm (-1))⟩⟩ :=
    Shard1.code_shfl_211
  have hn : ∀ (a : Value) (bb cc : Nat) (recv : Value) (ok : Bool),
      (code p L g w).next ⟨.down .second, v, k⟩ ⟨1751, .shfl .down a bb cc recv ok⟩ =
      word32 recv (fun x => D.mk' (.up .second 0)
        { v with sc := { v.sc with dn := x, tl := tlOf p L g .second v.sc x } }) := by
    intros; rfl
  refine sA_shfl_site hp (val := v.sc.w) rfl (by simp [Site.midOk]) hc
    (by decide) (by decide) ?_ hn ?_
  · intro t hat
    obtain ⟨-, -, -, -, -, -, -, hu⟩ := hat
    sA_regs at hu; exact hu
  · intro t x hat _ hsub hacc
    obtain ⟨hpc, hflt, -, -, hst, ⟨hlane, h1744, h193⟩, hring, hw⟩ := hat
    obtain ⟨hslot, hpar⟩ := hring rfl
    sA_regs at hlane h1744 h193 hslot hpar hw
    rcases t with ⟨tpc, regs, cf, sub, acc, fault⟩
    simp only at hpc hflt hsub hacc hlane h1744 h193 hslot hpar hw
    subst hflt hsub hacc
    have hpc : tpc = 1751 := hpc
    subst hpc
    cases hsk : skipFirst p L g
    · exact sA_down_second_ns hst hp17 hlane h1744 h193 hslot hpar hw hsk
    · exact sA_down_second_sk hst hp17 hlane h1744 h193 hslot hpar hw hsk

private theorem sA_down_loop2 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.down .loop2, v, k⟩ := by
  have hc : kernel.code[1807]? = some ⟨none, .warp ⟨.shfl .down, some (.int .b 32), [some 2260],
      [.reg 7186, .imm ((1 : Nat) : Int), .imm ((31 : Nat) : Int)], some (.imm (-1))⟩⟩ :=
    Shard1.code_shfl_218
  have hn : ∀ (a : Value) (bb cc : Nat) (recv : Value) (ok : Bool),
      (code p L g w).next ⟨.down .loop2, v, k⟩ ⟨1807, .shfl .down a bb cc recv ok⟩ =
      word32 recv (fun x => D.mk' (.up .loop2 0)
        { v with sc := { v.sc with dn := x, tl := tlOf p L g .loop2 v.sc x } }) := by
    intros; rfl
  refine sA_shfl_site hp (val := v.sc.w) rfl (by simp [Site.midOk]) hc
    (by decide) (by decide) ?_ hn ?_
  · intro t hat
    obtain ⟨-, -, -, -, -, -, -, hu, -⟩ := hat
    sA_regs at hu; exact hu
  · intro t x hat _ hsub hacc
    obtain ⟨hpc, hflt, -, -, hst, ⟨hlane, h1744, h1765, h1791, h1799, h1793, h1789⟩, hring,
      hw, h31⟩ := hat
    obtain ⟨hslot, hpar⟩ := hring rfl
    sA_regs at hlane h1744 h1765 h1791 h1799 h1793 h1789 hslot hpar hw h31
    rcases t with ⟨tpc, regs, cf, sub, acc, fault⟩
    simp only at hpc hflt hsub hacc hlane h1744 h1765 h1791 h1799 h1793 h1789 hslot hpar hw h31
    subst hflt hsub hacc
    have hpc : tpc = 1807 := hpc
    subst hpc
    cases hsk : skipLoop p L g true v.sc.grp
    · exact sA_down_loop2_ns hst hlane h1744 h1765 h1791 h1799 h1793 h1789 hslot hpar hw h31 hsk
    · exact sA_down_loop2_sk hst hlane h1744 h1765 h1791 h1799 h1793 h1789 hslot hpar hw h31 hsk

private theorem stepAt_down {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {sc : Scan} {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.down sc, v, k⟩ := by
  cases sc
  · exact sA_down_first hp
  · exact sA_down_loop hp
  · exact sA_down_second hp
  · exact sA_down_loop2 hp



/-! ### scan `up` / `total` -/

private theorem sB_regs0 :
    dstRegAt 180 = 1073 ∧ dstRegAt 178 = 7170 ∧ dstRegAt 193 = 64 ∧ dstRegAt 185 = 7511 ∧
    dstRegAt 205 = 7136 ∧ dstRegAt 231 = 1075 ∧ dstRegAt 239 = 1077 ∧ dstRegAt 233 = 7160 ∧
    dstRegAt 229 = 7165 ∧ dstRegAt 244 = 7513 ∧ dstRegAt 1744 = 7145 ∧ dstRegAt 1749 = 7858 ∧
    dstRegAt 1765 = 7137 ∧ dstRegAt 1791 = 1173 ∧ dstRegAt 1799 = 1175 ∧ dstRegAt 1793 = 7185 ∧
    dstRegAt 1789 = 7190 ∧ dstRegAt 1804 = 7860 := by
  decide +kernel

private theorem sB_regs1 :
    dstRegAt 182 = 7159 ∧ dstRegAt 241 = 7161 ∧ dstRegAt 246 = 76 ∧ dstRegAt 1746 = 7184 ∧
    dstRegAt 1801 = 7186 ∧ dstRegAt 1806 = 243 ∧ dstRegAt 192 = 7162 ∧ dstRegAt 209 = 1716 ∧
    dstRegAt 213 = 1719 ∧ dstRegAt 217 = 1722 ∧ dstRegAt 221 = 1725 ∧ dstRegAt 225 = 7163 ∧
    dstRegAt 263 = 82 ∧ dstRegAt 264 = 83 ∧ dstRegAt 265 = 84 ∧ dstRegAt 266 = 85 ∧
    dstRegAt 267 = 86 ∧ dstRegAt 270 = 1737 := by
  decide +kernel

private theorem sB_regs2 :
    dstRegAt 273 = 1740 ∧ dstRegAt 276 = 1743 ∧ dstRegAt 279 = 1746 ∧ dstRegAt 1766 = 235 ∧
    dstRegAt 1767 = 236 ∧ dstRegAt 1768 = 237 ∧ dstRegAt 1769 = 238 ∧ dstRegAt 1770 = 239 ∧
    dstRegAt 1753 = 7187 ∧ dstRegAt 1773 = 2248 ∧ dstRegAt 1776 = 2251 ∧ dstRegAt 1779 = 2254 ∧
    dstRegAt 1782 = 2257 ∧ dstRegAt 1785 = 7188 ∧ dstRegAt 1823 = 249 ∧ dstRegAt 1824 = 250 ∧
    dstRegAt 1825 = 251 ∧ dstRegAt 1826 = 252 := by
  decide +kernel

private theorem sB_regs3 :
    dstRegAt 1827 = 253 ∧ dstRegAt 1830 = 2269 ∧ dstRegAt 1833 = 2272 ∧ dstRegAt 1836 = 2275 ∧
    dstRegAt 1839 = 2278 ∧ dstRegAt 371 = 7179 ∧ dstRegAt 374 = 7180 ∧ dstRegAt 296 = 89 ∧
    dstRegAt 294 = 1079 ∧ dstRegAt 372 = 7192 ∧ dstRegAt 1854 = 256 ∧ dstRegAt 1862 = 258 ∧
    mbarAddrAt 1866 = 2288 := by
  decide +kernel

private theorem sB_execPath_next_setReg {L : Launch} {g r : Nat} {v : Value}
    {path : List (Nat × Instr)} {t : TState} (hf : t.fault = none) :
    execPath Assumptions.all L g path (PTX.next (setReg t r v)) =
      execPath Assumptions.all L g path
        ⟨t.pc + 1, toRegsOver [(r, v)] t.regs, t.cf, t.sub, t.acc, none⟩ := by
  congr 1; cases t; cases hf
  simp only [PTX.next, setReg, TState.mk.injEq, true_and, and_true]
  funext k; by_cases hk : k = r
  · subst hk; simp [toRegsOver_cons, Function.update]
  · simp [toRegsOver_cons, toRegsOver_nil, Function.update, hk, beq_false_of_ne hk]

/-- Generic full-mask `shfl.sync.b32` scan site with immediate lane/clamp operands. -/
private theorem sB_shfl_site {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {s : Site} {v : V} {k : Fin 2} {pc d r : Nat} {mode : ShflMode} {b c : Nat}
    {val : BitVec 64} {F : BitVec 64 → D}
    (hpc : s.pc = pc) (hmid : ¬ s.midOk k)
    (hcode : kernel.code[pc]? = some ⟨none, .warp ⟨.shfl mode, some (.int .b 32), [some d],
      [.reg r, .imm (b : Int), .imm (c : Int)], some (.imm (-1))⟩⟩)
    (hb : b < 2 ^ 32) (hc : c < 2 ^ 32)
    (hr : ∀ t, AtD p L g w ⟨s, v, k⟩ t → t.regs r = some (w32 val))
    (hnext : ∀ (a : Value) (bb cc : Nat) (recv : Value) (ok : Bool),
      (code p L g w).next ⟨s, v, k⟩ ⟨pc, .shfl mode a bb cc recv ok⟩ = word32 recv F)
    (hpost : ∀ t (x : BitVec 64), AtD p L g w ⟨s, v, k⟩ t → k = 0 → t.sub = 0 → t.acc = [] →
      ∃ path, checkCodeTable kernel path ∧ Lands (code p L g w) path (F x)
        ⟨t.pc + 1, toRegsOver [(d, w32 x)] t.regs, t.cf, t.sub, t.acc, none⟩) :
    SAt (code p L g w) ⟨s, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hck : kernel.code[(code p L g w).pc ⟨s, v, k⟩]? = some ⟨none, .warp ⟨.shfl mode,
      some (.int .b 32), [some d], [.reg r, .imm (b : Int), .imm (c : Int)],
      some (.imm (-1))⟩⟩ := by simpa [code, hpc] using hcode
  refine sAt_of_post (hcode := hck) rfl rfl fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv hmid
  have hsub : t.sub = 0 := by simpa [hk0] using hat.2.2.1
  have hacc : t.acc = [] := by simpa [hk0, accOf] using hat.2.2.2.1
  have ha : readValue L g t 32 (.reg r) = .ok (w32 val) := by
    simp [readValue, readReg, hr t hat, pure, Except.pure]
  have hmask : readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := by
    pcc_close [readBits, truncBits, pure, Except.pure]
  obtain ⟨recv, ok, he, hu⟩ := site_shfl (p := none) hck hck hmask (by decide) hb32 ha rfl
    (readBits_imm hb) (readBits_imm hc) hf
  obtain rfl := Option.some.inj hu
  have hn := hnext (w32 val) (BitVec.ofNat 64 b).toNat (BitVec.ofNat 64 c).toNat recv ok
  rw [← hpc] at hn
  cases recv with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      obtain ⟨path, ht, t', hx, hat', hinv'⟩ := hpost t x hat hk0 hsub hacc
      refine PostS.lands (path := path) (d' := F x) (by rw [he]; exact hn) ht ⟨t', ?_, hat',
          hinv'⟩
      simp only [sB_execPath_next_setReg hat.2.1]
      exact hx
    · exact PostS.stop (by rw [he, hn]; simp [word32, hbw])
  | _ => exact PostS.stop (by rw [he, hn]; simp [word32])


private theorem sB_execInstr_selp_b32 {L : Launch} {g d p : Nat} {a b : Opnd} {t : TState}
    {c : Bool} {va vb : BitVec 64}
    (hf : t.fault = none)
    (hloc : (Op.int ⟨.selp, .int .b 32, false, [some d], [a, b, .reg p]⟩).isLocal = true)
    (hp : readReg t p = .ok (.pred c))
    (ha : readValue L g t 32 a = .ok (.bits 32 va))
    (hb : readValue L g t 32 b = .ok (.bits 32 vb)) :
    execInstr [] L g ⟨none, .int ⟨.selp, .int .b 32, false, [some d], [a, b, .reg p]⟩⟩ t =
      some (PTX.next (setReg t d (.bits 32 (if c = true then va else vb)))) := by
  apply execInstr_unguarded hf hloc
  rw [execLocalA_nil, execLocal_selp (by rfl)]
  simp only [execMove, hp, bind, Except.bind]
  cases c <;> simp [DType.width, ha, hb, Value.bytes, pure, Except.pure]

private theorem sB_execInstr_selp_b32_mk {L : Launch} {g pc sub d p : Nat} {a b : Opnd}
    {m : List (Nat × Value)} {regs : Nat → Option Value} {cf : Option Bool} {acc : List Value}
    {c : Bool} {va vb : BitVec 64}
    (hloc : (Op.int ⟨.selp, .int .b 32, false, [some d], [a, b, .reg p]⟩).isLocal = true)
    (hp : readReg ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ p = .ok (.pred c))
    (ha : readValue L g ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ 32 a = .ok (.bits 32 va))
    (hb : readValue L g ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ 32 b = .ok (.bits 32 vb)) :
    execInstr [] L g ⟨none, .int ⟨.selp, .int .b 32, false, [some d], [a, b, .reg p]⟩⟩
      ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ =
      some ⟨pc + 1, toRegsOver (insReg d (.bits 32 (if c = true then va else vb)) m) regs,
        cf, sub, acc, none⟩ := by
  rw [sB_execInstr_selp_b32 rfl hloc hp ha hb]
  simp only [PTX.next, setReg_mk_toRegsOver]

private theorem sB_execPath_cons_selp {L : Launch} {g pc pc0 sub d p : Nat} {a b : Opnd}
    {rest : List (Nat × Instr)} {m : List (Nat × Value)} {regs : Nat → Option Value}
    {cf : Option Bool} {acc : List Value} {t' : TState} {c : Bool} {va vb : BitVec 64}
    (hpc : pc = pc0)
    (hloc : (Op.int ⟨.selp, .int .b 32, false, [some d], [a, b, .reg p]⟩).isLocal = true)
    (hp : readReg ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ p = .ok (.pred c))
    (ha : readValue L g ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ 32 a = .ok (.bits 32 va))
    (hb : readValue L g ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ 32 b = .ok (.bits 32 vb))
    (hrest : execPath [] L g rest
      ⟨pc + 1, toRegsOver (insReg d (.bits 32 (if c = true then va else vb)) m) regs,
        cf, sub, acc, none⟩ = some t') :
    execPath [] L g
      ((pc0, ⟨none, .int ⟨.selp, .int .b 32, false, [some d], [a, b, .reg p]⟩⟩) :: rest)
      ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ = some t' :=
  (execPath_cons_some hpc (sB_execInstr_selp_b32_mk hloc hp ha hb)).trans hrest

private theorem sB_if_pos {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by split_ifs; rfl

private theorem sB_if_neg {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by split_ifs; rfl

private theorem sB_natCast_ne (a b : Nat) : ((a : Int) ≠ (b : Int)) ↔ (a ≠ b) :=
  not_congr Int.ofNat_inj

private theorem sB_mod32_mod64 (n : Nat) :
    n % 4294967296 % 18446744073709551616 = n % 4294967296 :=
  Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))

private theorem sB_trunc32_idem (x : BitVec 64) :
    truncBits 32 (truncBits 32 x) = truncBits 32 x := by
  simp [truncBits]

private theorem sB_execPath_ite_true {A : List Assumption} {L : Launch} {g : Nat}
    {path : List (Nat × Instr)} {c : Prop} [Decidable c] {t1 t2 : TState} {r : Option TState}
    (hc : c) (h : execPath A L g path t1 = r) :
    execPath A L g path (if c then t1 else t2) = r := by
  rw [sB_if_pos hc]; exact h

private theorem sB_execPath_ite_false {A : List Assumption} {L : Launch} {g : Nat}
    {path : List (Nat × Instr)} {c : Prop} [Decidable c] {t1 t2 : TState} {r : Option TState}
    (hc : ¬c) (h : execPath A L g path t2 = r) :
    execPath A L g path (if c then t1 else t2) = r := by
  rw [sB_if_neg hc]; exact h

private theorem sB_toSigned32_mod (n : Nat) :
    toSigned 32 (BitVec.ofNat 64 (n % 4294967296)) = toSigned 32 (BitVec.ofNat 64 n) := by
  simp only [toSigned, BitVec.toNat_ofNat, Nat.reducePow, sB_mod32_mod64]
  have h : n % 18446744073709551616 % 4294967296 = n % 4294967296 := by
    rw [Nat.mod_mod_of_dvd _ (by decide)]
  simp only [Nat.mod_mod, h]

private theorem sB_toSigned32_trunc (x : BitVec 64) :
    toSigned 32 (truncBits 32 x) = toSigned 32 x := by
  simp only [toSigned, truncBits, BitVec.toNat_ofNat, Nat.reducePow, sB_mod32_mod64, Nat.mod_mod]

private theorem sB_not_le_32_24 : ¬(32 ≤ 24) := by decide
private theorem sB_not_ge_24_32 : ¬(24 ≥ 32) := by decide
private theorem sB_min_3_32 : min 3 32 = 3 := rfl
private theorem sB_min_4_32 : min 4 32 = 4 := rfl
private theorem sB_min_5_32 : min 5 32 = 5 := rfl
private theorem sB_min_6_32 : min 6 32 = 6 := rfl
private theorem sB_min_31_32 : min 31 32 = 31 := rfl
private theorem sB_min_8_32 : min 8 32 = 8 := rfl
private theorem sB_min_beq_max : (IntOp.min false == IntOp.max false) = false := rfl
private theorem sB_trunc32_ite (c : Prop) [Decidable c] (a b : BitVec 64) :
    truncBits 32 (if c then a else b) = if c then truncBits 32 a else truncBits 32 b := by
  split_ifs <;> rfl

local macro "sB_ep_step" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    first
      | (pcc_unroll_step [Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
           Int.ofNat_eq_natCast, $ts,*]
         try simp only [Bool.bne_false, Bool.bne_true, Bool.false_eq_true, Bool.not_false,
           Bool.not_true, ↓reduceIte, Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow,
           Nat.reduceMod, Int.ofNat_eq_natCast, $ts,*]
         try (first
           | (apply sB_execPath_ite_true; on_goal 1 =>
               (simp_all [sB_mod32_mod64, sB_trunc32_idem, sB_toSigned32_mod, sB_toSigned32_trunc,
                  ge_iff_le, sB_natCast_ne, Int.ofNat_inj, Bool.not_eq_true', Bool.not_eq_false',
                  Bool.and_eq_true, Bool.and_eq_false_iff, Bool.or_eq_true, Bool.or_eq_false_iff,
                  Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
                  decide_eq_false_iff_not, Int.not_lt, Int.not_le]
                (try grind)
                done))
           | (apply sB_execPath_ite_false; on_goal 1 =>
               (simp_all [sB_mod32_mod64, sB_trunc32_idem, sB_toSigned32_mod, sB_toSigned32_trunc,
                  ge_iff_le, sB_natCast_ne, Int.ofNat_inj, Bool.not_eq_true', Bool.not_eq_false',
                  Bool.and_eq_true, Bool.and_eq_false_iff, Bool.or_eq_true, Bool.or_eq_false_iff,
                  Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
                  decide_eq_false_iff_not, Int.not_lt, Int.not_le]
                (try grind)
                done))))
      | (apply sB_execPath_cons_selp
         (on_goal 1 => first | rfl | omega)
         (on_goal 1 => rfl)
         (on_goal 1 =>
           simp only [PTX.readReg, PTX.V5.Tactics.reduceToRegsOver, PTX.V5.Cert.toRegsOver_nil,
             Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
             Int.ofNat_eq_natCast, $ts,*]; rfl)
         (on_goal 1 =>
           simp only [PTX.readValue, PTX.readBits, PTX.readReg, PTX.V5.Tactics.reduceToRegsOver,
             PTX.V5.Cert.toRegsOver_nil, bind, Except.bind, pure, Except.pure, Nat.mod_mod,
             BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Int.ofNat_eq_natCast, $ts,*]; rfl)
         (on_goal 1 =>
           simp only [PTX.readValue, PTX.readBits, PTX.readReg, PTX.V5.Tactics.reduceToRegsOver,
             PTX.V5.Cert.toRegsOver_nil, bind, Except.bind, pure, Except.pure, Nat.mod_mod,
             BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Int.ofNat_eq_natCast, $ts,*]; rfl)
         (try simp only [PTX.V5.Tactics.reduceInsReg]))))

local macro "sB_ep" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    try simp only [Site.pc,
      Fin.val_mk, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMul] at *
    try simp only [skipFirst, skipLoop, reqOf, batchOf, scmp, scmpi, PTX.compare, addi, add32,
      laneW, paramW, ctaW, headsW, r32, i32, b32, w32, pcc_arith, BitVec.toNat_ofNat,
      Nat.mod_mod, Nat.reducePow, Nat.reduceMod, Int.ofNat_eq_natCast] at *
    try rw [execPath_core_eq (by decide +kernel)]
    try rw [PTX.V5.Cert.init_tstate_toRegs]
    try pcc_over_init
    (repeat sB_ep_step [$ts,*])
    try rfl))


local macro "sB_run" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    try rw [execPath_core_eq (by decide +kernel)]
    (repeat sB_ep_step [$ts,*])
    try rfl))

/-- Close the `SiteRegs` residue of a scan postcondition. -/
local macro "sB_post" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    pcc_post [pcc_arith, Nat.mod_mod, Nat.reducePow, Nat.reduceMod, Nat.reduceMul, Int.reduceSub,
      sB_not_le_32_24, sB_not_ge_24_32, sB_min_31_32, sB_min_8_32, sB_min_beq_max,
      sB_trunc32_idem, Nat.cast_inj, Int.ofNat_inj, sB_natCast_ne, Int.ofNat_lt,
      Int.ofNat_le, Bool.false_eq_true, ↓reduceIte,
      b32, b64, w32, ctaW, laneW, paramW, headsW, addrU, addrS,
      r32, i32, add32, addi, sub32, mul32, mad32, min32, shrs, shru, shl, andi, xor32,
      not32, popc, scmp, scmpi, sel, ps1, psk, prefixOf, prefixD, partialAt,
      tilesOf, skipFirst, reqOf, skipLoop, tlOf, batchOf, chosen, votePred, $ts,*]
    all_goals (first
      | rfl
      | (simp_all [Option.some.injEq, Value.pred.injEq, skipFirst, skipLoop, scmp, scmpi,
           PTX.compare, laneW, paramW, ctaW, headsW, addi, reqOf, batchOf, r32, i32, pcc_arith,
           BitVec.toNat_ofNat, Nat.mod_mod, sB_mod32_mod64, sB_trunc32_idem, sB_toSigned32_mod,
           sB_toSigned32_trunc, ge_iff_le, Nat.reducePow, Nat.reduceMod, Int.ofNat_eq_natCast,
           sB_natCast_ne, Int.ofNat_inj, Bool.not_eq_true', Bool.not_eq_false', Bool.and_eq_true,
           Bool.and_eq_false_iff, Bool.or_eq_true, Bool.or_eq_false_iff, Bool.false_eq_true,
           ↓reduceIte, decide_eq_true_eq, decide_eq_false_iff_not, Int.not_lt]
         (try grind)
         done))))

local macro "sB_regs" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [sB_regs0, sB_regs1, sB_regs2, sB_regs3] $[$loc]?)



private theorem sB_cta_succ_le {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (hg : g < L.threads) :
    scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false := by
  have hb := hp.block
  have hgr := hp.grid
  have hc : g / L.block < 2 ^ 31 - 1 := by
    have hth : g < L.grid * L.block := hg
    have : g / L.block < L.grid := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hth)
    omega
  simp only [scmp, addi, r32, i32, ctaW, truncBits, PTX.compare, toSigned, BitVec.toNat_ofNat,
    BitVec.toNat_add, BitVec.toNat_ofInt, Launch.oneDim_ctaidOf hp.cluster.2.2, Dim3.get]
  generalize g / L.block = c at hc ⊢
  have h1 : (1 % ((2 ^ 64 : ℕ) : ℤ)).toNat = 1 := by norm_num
  rw [h1]
  have hc' : c < 2 ^ 31 := by omega
  simp only [Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show c < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show c + 1 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show c + 1 < 2 ^ 32 by omega),
    show (1 : Nat) % 2 ^ 32 = 1 from rfl, show (1 : Nat) % 2 ^ 64 = 1 from rfl,
    show 2 ^ (32 - 1) = 2 ^ 31 from rfl, show c < 2 ^ 31 from hc', show c + 1 < 2 ^ 31 by omega,
    ite_true]
  simp

private theorem sB_regs4 :
    dstRegAt 226 = 7164 ∧ dstRegAt 283 = 7164 ∧ dstRegAt 1786 = 7189 ∧ dstRegAt 1843 = 7189 ∧
    dstRegAt 35 = 1062 ∧ dstRegAt 174 = 1072 ∧ dstRegAt 25 = 2535 ∧ dstRegAt 19 = 7506 ∧
    dstRegAt 1856 = 1177 ∧ mbarAddrAt 1866 = 2288 ∧ dstRegAt 26 = 1061 ∧ dstRegAt 4 = 1663 := by
  decide +kernel

local macro "sB_norm" " at " h:ident : tactic =>
  `(tactic| simp only [scmp, PTX.compare, mul32, mad32, r32, headsW, paramW, ctaW, i32, addi,
    min32, reqOf, laneW] at $h:ident)

local macro "sB_D" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [afterTotal, scanLate, scanExit, loopHead, loopOf, D.ite, batchOf,
    Bool.false_eq_true, ↓reduceIte, $ts,*])

local macro "sB_normr" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [batchOf, Bool.false_eq_true, ↓reduceIte, mul32, mad32, r32, headsW,
    paramW, ctaW, i32, addi, min32, reqOf, laneW] $[$loc]?)

local macro "sB_ep_step2" "[" ts:Lean.Parser.Tactic.simpLemma,* "]"
    "[" cs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    first
      | (pcc_unroll_step [Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
           Int.ofNat_eq_natCast, $ts,*]
         try simp only [Bool.bne_false, Bool.bne_true, Bool.false_eq_true, Bool.not_false,
           Bool.not_true, ↓reduceIte, Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow,
           Nat.reduceMod, Int.ofNat_eq_natCast, $ts,*]
         try (first
           | (apply sB_execPath_ite_true; on_goal 1 =>
               (simp only [sB_mod32_mod64, sB_trunc32_idem, sB_toSigned32_mod,
               sB_toSigned32_trunc, ge_iff_le, sB_natCast_ne, Int.ofNat_inj, Bool.not_eq_true',
               Bool.not_eq_false', Bool.and_eq_true, Bool.and_eq_false_iff, Bool.or_eq_true,
               Bool.or_eq_false_iff, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
               decide_eq_false_iff_not, Int.not_lt, Int.not_le, $cs,*]; done))
           | (apply sB_execPath_ite_false; on_goal 1 =>
               (simp only [sB_mod32_mod64, sB_trunc32_idem, sB_toSigned32_mod,
               sB_toSigned32_trunc, ge_iff_le, sB_natCast_ne, Int.ofNat_inj, Bool.not_eq_true',
               Bool.not_eq_false', Bool.and_eq_true, Bool.and_eq_false_iff, Bool.or_eq_true,
               Bool.or_eq_false_iff, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
               decide_eq_false_iff_not, Int.not_lt, Int.not_le, $cs,*]; done))
           | (apply sB_execPath_ite_true; on_goal 1 =>
               (simp_all [sB_mod32_mod64, sB_trunc32_idem, sB_toSigned32_mod,
               sB_toSigned32_trunc, ge_iff_le, sB_natCast_ne, Int.ofNat_inj, Bool.not_eq_true',
               Bool.not_eq_false', Bool.and_eq_true, Bool.and_eq_false_iff, Bool.or_eq_true,
               Bool.or_eq_false_iff, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
               decide_eq_false_iff_not, Int.not_lt, Int.not_le]
                (try grind)
                done))
           | (apply sB_execPath_ite_false; on_goal 1 =>
               (simp_all [sB_mod32_mod64, sB_trunc32_idem, sB_toSigned32_mod,
               sB_toSigned32_trunc, ge_iff_le, sB_natCast_ne, Int.ofNat_inj, Bool.not_eq_true',
               Bool.not_eq_false', Bool.and_eq_true, Bool.and_eq_false_iff, Bool.or_eq_true,
               Bool.or_eq_false_iff, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
               decide_eq_false_iff_not, Int.not_lt, Int.not_le]
                (try grind)
                done))))
      | (apply sB_execPath_cons_selp
         (on_goal 1 => first | rfl | omega)
         (on_goal 1 => rfl)
         (on_goal 1 =>
           simp only [PTX.readReg, PTX.V5.Tactics.reduceToRegsOver, PTX.V5.Cert.toRegsOver_nil,
             Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
             Int.ofNat_eq_natCast, $ts,*]; rfl)
         (on_goal 1 =>
           simp only [PTX.readValue, PTX.readBits, PTX.readReg, PTX.V5.Tactics.reduceToRegsOver,
             PTX.V5.Cert.toRegsOver_nil, bind, Except.bind, pure, Except.pure, Nat.mod_mod,
             BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Int.ofNat_eq_natCast, $ts,*]; rfl)
         (on_goal 1 =>
           simp only [PTX.readValue, PTX.readBits, PTX.readReg, PTX.V5.Tactics.reduceToRegsOver,
             PTX.V5.Cert.toRegsOver_nil, bind, Except.bind, pure, Except.pure, Nat.mod_mod,
             BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Int.ofNat_eq_natCast, $ts,*]; rfl)
         (try simp only [PTX.V5.Tactics.reduceInsReg]))))


local macro "sB_run2" "[" ts:Lean.Parser.Tactic.simpLemma,* "]"
    "[" cs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    try rw [execPath_core_eq (by decide +kernel)]
    (repeat sB_ep_step2 [$ts,*] [$cs,*])
    try rfl))

local macro "sB_cnorm" " at " h:ident : tactic =>
  `(tactic| (
    simp only [scmp, PTX.compare, mul32, mad32, r32, headsW, paramW, ctaW, i32, addi,
      min32, reqOf, laneW] at $h:ident
    try simp only [sB_mod32_mod64, sB_trunc32_idem, sB_toSigned32_mod,
      sB_toSigned32_trunc, ge_iff_le, sB_natCast_ne, Int.ofNat_inj, Bool.not_eq_true',
      Bool.not_eq_false', Bool.and_eq_true, Bool.and_eq_false_iff, Bool.or_eq_true,
      Bool.or_eq_false_iff, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
      decide_eq_false_iff_not, Int.not_lt, Int.not_le] at $h:ident))


private theorem sB_comp {p : Params} {L : Launch} {g w : Nat} {P1 : List (Nat × Instr)} {d : D}
    {u t1 : TState} (hc1 : checkCodeTable kernel P1)
    (hx1 : execPath Assumptions.all L g P1 u = some t1)
    (h2 : ∃ P2, checkCodeTable kernel P2 ∧ Lands (code p L g w) P2 d t1) :
    ∃ P, checkCodeTable kernel P ∧ Lands (code p L g w) P d u := by
  obtain ⟨P2, hc2, t', hx2, ha, hi⟩ := h2
  refine ⟨P1 ++ P2, Step.checkCodeTable_append hc1 hc2, t', ?_, ha, hi⟩
  rw [execPath_append, hx1, Option.bind_some, hx2]

/-- Registers live at the first-pass scan exit point (pc 288). -/
private abbrev sB_At288 (p : Params) (L : Launch) (g w : Nat) (gx cur tot pre tl : BitVec 64)
    (regs : Nat → Option Value) (cf : Option Bool) : Prop :=
  StartRegs p L g w ⟨288, regs, cf, 0, [], none⟩ ∧
  regs 7165 = some (w32 gx) ∧ regs 7166 = some (w32 cur) ∧ regs 7164 = some (w32 tot) ∧
  regs 7163 = some (w32 pre) ∧ regs 7162 = some (w32 tl) ∧
  regs 7136 = some (w32 (headsW p)) ∧ regs 1073 = some (w32 (laneW L g)) ∧
  regs 64 = some (.pred (skipFirst p L g)) ∧ regs 7170 = some (b32 p.batch)

/-- Registers live at the first-pass loop head (pc 234). -/
private abbrev sB_At234 (p : Params) (L : Launch) (g w : Nat) (grp acc tot pre tl : BitVec 64)
    (regs : Nat → Option Value) (cf : Option Bool) : Prop :=
  StartRegs p L g w ⟨234, regs, cf, 0, [], none⟩ ∧
  regs 7165 = some (w32 grp) ∧ regs 7160 = some (w32 acc) ∧ regs 7164 = some (w32 tot) ∧
  regs 7163 = some (w32 pre) ∧ regs 7162 = some (w32 tl) ∧
  regs 7136 = some (w32 (headsW p)) ∧ regs 1073 = some (w32 (laneW L g)) ∧
  regs 64 = some (.pred (skipFirst p L g)) ∧ regs 7170 = some (b32 p.batch) ∧
  regs 1075 = some (w32 (addi (ctaW L g) 1))

/-- Registers live at the second-pass scan exit point (pc 1848). -/
private abbrev sB_At1848 (p : Params) (L : Launch) (g w : Nat) (gx cur tot pre tl s q : BitVec 64)
    (regs : Nat → Option Value) (cf : Option Bool) : Prop :=
  StartRegs p L g w ⟨1848, regs, cf, 0, [], none⟩ ∧
  regs 7190 = some (w32 gx) ∧ regs 7191 = some (w32 cur) ∧ regs 7189 = some (w32 tot) ∧
  regs 7188 = some (w32 pre) ∧ regs 7187 = some (w32 tl) ∧
  regs 7137 = some (w32 (headsW p)) ∧ regs 1073 = some (w32 (laneW L g)) ∧
  regs 7145 = some (w32 (paramW p.batch)) ∧ regs 7179 = some (w32 s) ∧ regs 7180 = some (w32 q)

/-- Registers live at the second-pass loop head (pc 1794). -/
private abbrev sB_At1794 (p : Params) (L : Launch) (g w : Nat) (grp acc tot pre tl s q : BitVec 64)
    (regs : Nat → Option Value) (cf : Option Bool) : Prop :=
  StartRegs p L g w ⟨1794, regs, cf, 0, [], none⟩ ∧
  regs 7190 = some (w32 grp) ∧ regs 7185 = some (w32 acc) ∧ regs 7189 = some (w32 tot) ∧
  regs 7188 = some (w32 pre) ∧ regs 7187 = some (w32 tl) ∧
  regs 7137 = some (w32 (headsW p)) ∧ regs 1073 = some (w32 (laneW L g)) ∧
  regs 7145 = some (w32 (paramW p.batch)) ∧ regs 7179 = some (w32 s) ∧
  regs 7180 = some (w32 q) ∧ regs 1173 = some (w32 (addi (ctaW L g) 1))

/-- Hide a hypothesis from `simp_all`. -/
private def sB_Keep (P : Prop) : Prop := P

private theorem sB_exec_app {L : Launch} {g : Nat} {A B : List (Nat × Instr)} {u t1 t2 : TState}
    (h1 : execPath Assumptions.all L g A u = some t1)
    (h2 : execPath Assumptions.all L g B t1 = some t2) :
    execPath Assumptions.all L g (A ++ B) u = some t2 := by
  rw [execPath_append, h1, Option.bind_some, h2]

private theorem sB_up_first0 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.up .first 0, v, k⟩ := by
  have hc : kernel.code[206]? = some ⟨none, .warp ⟨.shfl .up, some (.int .b 32), [some 1714],
      [.reg 7162, .imm ((1 : Nat) : Int), .imm ((0 : Nat) : Int)], some (.imm (-1))⟩⟩ :=
    Shard1.code_shfl_4
  have hn : ∀ (a : Value) (bb cc : Nat) (recv : Value) (ok : Bool),
      (code p L g w).next ⟨.up .first 0, v, k⟩ ⟨206, .shfl .up a bb cc recv ok⟩ =
      word32 recv (fun x => D.mk' (.up .first 1) { v with sc := { v.sc with u1 := x } }) := by
    intros; rfl
  refine sB_shfl_site hp (val := partialAt L g v.sc 0) rfl (by simp [Site.midOk]) hc
    (by decide) (by decide) ?_ hn ?_
  · intro t hat
    obtain ⟨-, -, -, -, -, -, -, -, hu, -, -⟩ := hat
    sB_regs at hu; exact hu
  · intro t x hat _ hsub hacc
    obtain ⟨hpc, hflt, -, -, hst, ⟨hlane, h178⟩, -, h205, hval, htl, h193⟩ := hat
    sB_regs at hlane h178 h205 htl h193 hval
    rcases t with ⟨tpc, regs, cf, sub, acc, fault⟩
    simp only at hpc hflt hsub hacc hlane h178 h205 htl h193 hval
    subst hflt hsub hacc
    have hpc : tpc = 206 := hpc
    have hval : regs 7162 = some (w32 (partialAt L g v.sc 0)) := hval
    subst hpc
    refine ⟨Paths1.path_entry_52, Paths1.path_entry_52_ok, ?_⟩
    apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
    · dsimp only [Paths1.path_entry_52]
      sB_run [hval, hlane, h178, h205, htl, h193]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
      refine ⟨⟨?_, ?_⟩, fun h => absurd h (by decide), ?_, ?_, ?_, ?_⟩
      all_goals sB_regs
      all_goals sB_post [hval, hlane, h178, h205, htl, h193]

private theorem sB_up_first1 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.up .first 1, v, k⟩ := by
  have hc : kernel.code[210]? = some ⟨none, .warp ⟨.shfl .up, some (.int .b 32), [some 1717],
      [.reg 1716, .imm ((2 : Nat) : Int), .imm ((0 : Nat) : Int)], some (.imm (-1))⟩⟩ :=
    Shard1.code_shfl_5
  have hn : ∀ (a : Value) (bb cc : Nat) (recv : Value) (ok : Bool),
      (code p L g w).next ⟨.up .first 1, v, k⟩ ⟨210, .shfl .up a bb cc recv ok⟩ =
      word32 recv (fun x => D.mk' (.up .first 2) { v with sc := { v.sc with u2 := x } }) := by
    intros; rfl
  refine sB_shfl_site hp (val := partialAt L g v.sc 1) rfl (by simp [Site.midOk]) hc
    (by decide) (by decide) ?_ hn ?_
  · intro t hat
    obtain ⟨-, -, -, -, -, -, -, -, hu, -, -⟩ := hat
    sB_regs at hu; exact hu
  · intro t x hat _ hsub hacc
    obtain ⟨hpc, hflt, -, -, hst, ⟨hlane, h178⟩, -, h205, hval, htl, h193⟩ := hat
    sB_regs at hlane h178 h205 htl h193 hval
    rcases t with ⟨tpc, regs, cf, sub, acc, fault⟩
    simp only at hpc hflt hsub hacc hlane h178 h205 htl h193 hval
    subst hflt hsub hacc
    have hpc : tpc = 210 := hpc
    have hval : regs 1716 = some (w32 (partialAt L g v.sc 1)) := hval
    subst hpc
    refine ⟨Paths1.path_entry_53, Paths1.path_entry_53_ok, ?_⟩
    apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
    · dsimp only [Paths1.path_entry_53]
      sB_run [hval, hlane, h178, h205, htl, h193]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
      refine ⟨⟨?_, ?_⟩, fun h => absurd h (by decide), ?_, ?_, ?_, ?_⟩
      all_goals sB_regs
      all_goals sB_post [hval, hlane, h178, h205, htl, h193]

private theorem sB_up_first2 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.up .first 2, v, k⟩ := by
  have hc : kernel.code[214]? = some ⟨none, .warp ⟨.shfl .up, some (.int .b 32), [some 1720],
      [.reg 1719, .imm ((4 : Nat) : Int), .imm ((0 : Nat) : Int)], some (.imm (-1))⟩⟩ :=
    Shard1.code_shfl_6
  have hn : ∀ (a : Value) (bb cc : Nat) (recv : Value) (ok : Bool),
      (code p L g w).next ⟨.up .first 2, v, k⟩ ⟨214, .shfl .up a bb cc recv ok⟩ =
      word32 recv (fun x => D.mk' (.up .first 3) { v with sc := { v.sc with u4 := x } }) := by
    intros; rfl
  refine sB_shfl_site hp (val := partialAt L g v.sc 2) rfl (by simp [Site.midOk]) hc
    (by decide) (by decide) ?_ hn ?_
  · intro t hat
    obtain ⟨-, -, -, -, -, -, -, -, hu, -, -⟩ := hat
    sB_regs at hu; exact hu
  · intro t x hat _ hsub hacc
    obtain ⟨hpc, hflt, -, -, hst, ⟨hlane, h178⟩, -, h205, hval, htl, h193⟩ := hat
    sB_regs at hlane h178 h205 htl h193 hval
    rcases t with ⟨tpc, regs, cf, sub, acc, fault⟩
    simp only at hpc hflt hsub hacc hlane h178 h205 htl h193 hval
    subst hflt hsub hacc
    have hpc : tpc = 214 := hpc
    have hval : regs 1719 = some (w32 (partialAt L g v.sc 2)) := hval
    subst hpc
    refine ⟨Paths1.path_entry_54, Paths1.path_entry_54_ok, ?_⟩
    apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
    · dsimp only [Paths1.path_entry_54]
      sB_run [hval, hlane, h178, h205, htl, h193]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
      refine ⟨⟨?_, ?_⟩, fun h => absurd h (by decide), ?_, ?_, ?_, ?_⟩
      all_goals sB_regs
      all_goals sB_post [hval, hlane, h178, h205, htl, h193]

private theorem sB_up_first3 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.up .first 3, v, k⟩ := by
  have hc : kernel.code[218]? = some ⟨none, .warp ⟨.shfl .up, some (.int .b 32), [some 1723],
      [.reg 1722, .imm ((8 : Nat) : Int), .imm ((0 : Nat) : Int)], some (.imm (-1))⟩⟩ :=
    Shard1.code_shfl_7
  have hn : ∀ (a : Value) (bb cc : Nat) (recv : Value) (ok : Bool),
      (code p L g w).next ⟨.up .first 3, v, k⟩ ⟨218, .shfl .up a bb cc recv ok⟩ =
      word32 recv (fun x => D.mk' (.up .first 4) { v with sc := { v.sc with u8 := x } }) := by
    intros; rfl
  refine sB_shfl_site hp (val := partialAt L g v.sc 3) rfl (by simp [Site.midOk]) hc
    (by decide) (by decide) ?_ hn ?_
  · intro t hat
    obtain ⟨-, -, -, -, -, -, -, -, hu, -, -⟩ := hat
    sB_regs at hu; exact hu
  · intro t x hat _ hsub hacc
    obtain ⟨hpc, hflt, -, -, hst, ⟨hlane, h178⟩, -, h205, hval, htl, h193⟩ := hat
    sB_regs at hlane h178 h205 htl h193 hval
    rcases t with ⟨tpc, regs, cf, sub, acc, fault⟩
    simp only at hpc hflt hsub hacc hlane h178 h205 htl h193 hval
    subst hflt hsub hacc
    have hpc : tpc = 218 := hpc
    have hval : regs 1722 = some (w32 (partialAt L g v.sc 3)) := hval
    subst hpc
    refine ⟨Paths1.path_entry_55, Paths1.path_entry_55_ok, ?_⟩
    apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
    · dsimp only [Paths1.path_entry_55]
      sB_run [hval, hlane, h178, h205, htl, h193]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
      refine ⟨⟨?_, ?_⟩, fun h => absurd h (by decide), ?_, ?_, ?_, ?_⟩
      all_goals sB_regs
      all_goals sB_post [hval, hlane, h178, h205, htl, h193]

private theorem sB_up_first4 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.up .first 4, v, k⟩ := by
  have hc : kernel.code[222]? = some ⟨none, .warp ⟨.shfl .up, some (.int .b 32), [some 1726],
      [.reg 1725, .imm ((16 : Nat) : Int), .imm ((0 : Nat) : Int)], some (.imm (-1))⟩⟩ :=
    Shard1.code_shfl_8
  have hn : ∀ (a : Value) (bb cc : Nat) (recv : Value) (ok : Bool),
      (code p L g w).next ⟨.up .first 4, v, k⟩ ⟨222, .shfl .up a bb cc recv ok⟩ =
      word32 recv (fun x => D.mk' (.total .first) { v with sc := { v.sc with u16 := x } }) := by
    intros; rfl
  refine sB_shfl_site hp (val := partialAt L g v.sc 4) rfl (by simp [Site.midOk]) hc
    (by decide) (by decide) ?_ hn ?_
  · intro t hat
    obtain ⟨-, -, -, -, -, -, -, -, hu, -, -⟩ := hat
    sB_regs at hu; exact hu
  · intro t x hat _ hsub hacc
    obtain ⟨hpc, hflt, -, -, hst, ⟨hlane, h178⟩, -, h205, hval, htl, h193⟩ := hat
    sB_regs at hlane h178 h205 htl h193 hval
    rcases t with ⟨tpc, regs, cf, sub, acc, fault⟩
    simp only at hpc hflt hsub hacc hlane h178 h205 htl h193 hval
    subst hflt hsub hacc
    have hpc : tpc = 222 := hpc
    have hval : regs 1725 = some (w32 (partialAt L g v.sc 4)) := hval
    subst hpc
    refine ⟨Paths1.path_entry_56, Paths1.path_entry_56_ok, ?_⟩
    apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
    · dsimp only [Paths1.path_entry_56]
      sB_run [hval, hlane, h178, h205, htl, h193]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
      refine ⟨⟨?_, ?_⟩, fun h => absurd h (by decide), ?_, ?_, ?_, ?_⟩
      all_goals sB_regs
      all_goals sB_post [hval, hlane, h178, h205, htl, h193]

private theorem sB_up_loop0 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.up .loop 0, v, k⟩ := by
  have hc : kernel.code[268]? = some ⟨none, .warp ⟨.shfl .up, some (.int .b 32), [some 1735],
      [.reg 7162, .imm ((1 : Nat) : Int), .imm ((0 : Nat) : Int)], some (.imm (-1))⟩⟩ :=
    Shard1.code_shfl_11
  have hn : ∀ (a : Value) (bb cc : Nat) (recv : Value) (ok : Bool),
      (code p L g w).next ⟨.up .loop 0, v, k⟩ ⟨268, .shfl .up a bb cc recv ok⟩ =
      word32 recv (fun x => D.mk' (.up .loop 1) { v with sc := { v.sc with u1 := x } }) := by
    intros; rfl
  refine sB_shfl_site hp (val := partialAt L g v.sc 0) rfl (by simp [Site.midOk]) hc
    (by decide) (by decide) ?_ hn ?_
  · intro t hat
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hu, -⟩ := hat
    sB_regs at hu; exact hu
  · intro t x hat _ hsub hacc
    obtain ⟨hpc, hflt, -, -, hst, ⟨hlane, h178, h205, h231, h239, h233, h229, h193⟩, -, p263, p264,
        p265, p266, p267, hval, htl⟩ := hat
    sB_regs at hlane h178 h205 h231 h239 h233 h229 h193 p263 p264 p265 p266 p267 htl hval
    rcases t with ⟨tpc, regs, cf, sub, acc, fault⟩
    simp only at hpc hflt hsub hacc hlane h178 h205 h231 h239
    simp only at h233 h229 h193 p263 p264 p265 p266 p267 htl hval
    subst hflt hsub hacc
    have hpc : tpc = 268 := hpc
    have hval : regs 7162 = some (w32 (partialAt L g v.sc 0)) := hval
    subst hpc
    refine ⟨Paths1.path_entry_66, Paths1.path_entry_66_ok, ?_⟩
    apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
    · dsimp only [Paths1.path_entry_66]
      sB_run [hval, hlane, h178, h205, h231, h239, h233, h229, h193, p263, p264, p265, p266, p267,
          htl]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun h => absurd h (by decide), ?_, ?_, ?_, ?_, ?_,
          ?_, ?_⟩
      all_goals sB_regs
      all_goals sB_post [hval, hlane, h178, h205, h231, h239, h233, h229, h193, p263, p264, p265,
          p266, p267, htl]

private theorem sB_up_loop1 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.up .loop 1, v, k⟩ := by
  have hc : kernel.code[271]? = some ⟨none, .warp ⟨.shfl .up, some (.int .b 32), [some 1738],
      [.reg 1737, .imm ((2 : Nat) : Int), .imm ((0 : Nat) : Int)], some (.imm (-1))⟩⟩ :=
    Shard1.code_shfl_12
  have hn : ∀ (a : Value) (bb cc : Nat) (recv : Value) (ok : Bool),
      (code p L g w).next ⟨.up .loop 1, v, k⟩ ⟨271, .shfl .up a bb cc recv ok⟩ =
      word32 recv (fun x => D.mk' (.up .loop 2) { v with sc := { v.sc with u2 := x } }) := by
    intros; rfl
  refine sB_shfl_site hp (val := partialAt L g v.sc 1) rfl (by simp [Site.midOk]) hc
    (by decide) (by decide) ?_ hn ?_
  · intro t hat
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hu, -⟩ := hat
    sB_regs at hu; exact hu
  · intro t x hat _ hsub hacc
    obtain ⟨hpc, hflt, -, -, hst, ⟨hlane, h178, h205, h231, h239, h233, h229, h193⟩, -, p263, p264,
        p265, p266, p267, hval, htl⟩ := hat
    sB_regs at hlane h178 h205 h231 h239 h233 h229 h193 p263 p264 p265 p266 p267 htl hval
    rcases t with ⟨tpc, regs, cf, sub, acc, fault⟩
    simp only at hpc hflt hsub hacc hlane h178 h205 h231 h239
    simp only at h233 h229 h193 p263 p264 p265 p266 p267 htl hval
    subst hflt hsub hacc
    have hpc : tpc = 271 := hpc
    have hval : regs 1737 = some (w32 (partialAt L g v.sc 1)) := hval
    subst hpc
    refine ⟨Paths1.path_entry_67, Paths1.path_entry_67_ok, ?_⟩
    apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
    · dsimp only [Paths1.path_entry_67]
      sB_run [hval, hlane, h178, h205, h231, h239, h233, h229, h193, p263, p264, p265, p266, p267,
          htl]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun h => absurd h (by decide), ?_, ?_, ?_, ?_, ?_,
          ?_, ?_⟩
      all_goals sB_regs
      all_goals sB_post [hval, hlane, h178, h205, h231, h239, h233, h229, h193, p263, p264, p265,
          p266, p267, htl]

private theorem sB_up_loop2 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.up .loop 2, v, k⟩ := by
  have hc : kernel.code[274]? = some ⟨none, .warp ⟨.shfl .up, some (.int .b 32), [some 1741],
      [.reg 1740, .imm ((4 : Nat) : Int), .imm ((0 : Nat) : Int)], some (.imm (-1))⟩⟩ :=
    Shard1.code_shfl_13
  have hn : ∀ (a : Value) (bb cc : Nat) (recv : Value) (ok : Bool),
      (code p L g w).next ⟨.up .loop 2, v, k⟩ ⟨274, .shfl .up a bb cc recv ok⟩ =
      word32 recv (fun x => D.mk' (.up .loop 3) { v with sc := { v.sc with u4 := x } }) := by
    intros; rfl
  refine sB_shfl_site hp (val := partialAt L g v.sc 2) rfl (by simp [Site.midOk]) hc
    (by decide) (by decide) ?_ hn ?_
  · intro t hat
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hu, -⟩ := hat
    sB_regs at hu; exact hu
  · intro t x hat _ hsub hacc
    obtain ⟨hpc, hflt, -, -, hst, ⟨hlane, h178, h205, h231, h239, h233, h229, h193⟩, -, p263, p264,
        p265, p266, p267, hval, htl⟩ := hat
    sB_regs at hlane h178 h205 h231 h239 h233 h229 h193 p263 p264 p265 p266 p267 htl hval
    rcases t with ⟨tpc, regs, cf, sub, acc, fault⟩
    simp only at hpc hflt hsub hacc hlane h178 h205 h231 h239
    simp only at h233 h229 h193 p263 p264 p265 p266 p267 htl hval
    subst hflt hsub hacc
    have hpc : tpc = 274 := hpc
    have hval : regs 1740 = some (w32 (partialAt L g v.sc 2)) := hval
    subst hpc
    refine ⟨Paths1.path_entry_68, Paths1.path_entry_68_ok, ?_⟩
    apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
    · dsimp only [Paths1.path_entry_68]
      sB_run [hval, hlane, h178, h205, h231, h239, h233, h229, h193, p263, p264, p265, p266, p267,
          htl]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun h => absurd h (by decide), ?_, ?_, ?_, ?_, ?_,
          ?_, ?_⟩
      all_goals sB_regs
      all_goals sB_post [hval, hlane, h178, h205, h231, h239, h233, h229, h193, p263, p264, p265,
          p266, p267, htl]

private theorem sB_up_loop3 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.up .loop 3, v, k⟩ := by
  have hc : kernel.code[277]? = some ⟨none, .warp ⟨.shfl .up, some (.int .b 32), [some 1744],
      [.reg 1743, .imm ((8 : Nat) : Int), .imm ((0 : Nat) : Int)], some (.imm (-1))⟩⟩ :=
    Shard1.code_shfl_14
  have hn : ∀ (a : Value) (bb cc : Nat) (recv : Value) (ok : Bool),
      (code p L g w).next ⟨.up .loop 3, v, k⟩ ⟨277, .shfl .up a bb cc recv ok⟩ =
      word32 recv (fun x => D.mk' (.up .loop 4) { v with sc := { v.sc with u8 := x } }) := by
    intros; rfl
  refine sB_shfl_site hp (val := partialAt L g v.sc 3) rfl (by simp [Site.midOk]) hc
    (by decide) (by decide) ?_ hn ?_
  · intro t hat
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hu, -⟩ := hat
    sB_regs at hu; exact hu
  · intro t x hat _ hsub hacc
    obtain ⟨hpc, hflt, -, -, hst, ⟨hlane, h178, h205, h231, h239, h233, h229, h193⟩, -, p263, p264,
        p265, p266, p267, hval, htl⟩ := hat
    sB_regs at hlane h178 h205 h231 h239 h233 h229 h193 p263 p264 p265 p266 p267 htl hval
    rcases t with ⟨tpc, regs, cf, sub, acc, fault⟩
    simp only at hpc hflt hsub hacc hlane h178 h205 h231 h239
    simp only at h233 h229 h193 p263 p264 p265 p266 p267 htl hval
    subst hflt hsub hacc
    have hpc : tpc = 277 := hpc
    have hval : regs 1743 = some (w32 (partialAt L g v.sc 3)) := hval
    subst hpc
    refine ⟨Paths1.path_entry_69, Paths1.path_entry_69_ok, ?_⟩
    apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
    · dsimp only [Paths1.path_entry_69]
      sB_run [hval, hlane, h178, h205, h231, h239, h233, h229, h193, p263, p264, p265, p266, p267,
          htl]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun h => absurd h (by decide), ?_, ?_, ?_, ?_, ?_,
          ?_, ?_⟩
      all_goals sB_regs
      all_goals sB_post [hval, hlane, h178, h205, h231, h239, h233, h229, h193, p263, p264, p265,
          p266, p267, htl]

private theorem sB_up_loop4 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.up .loop 4, v, k⟩ := by
  have hc : kernel.code[280]? = some ⟨none, .warp ⟨.shfl .up, some (.int .b 32), [some 1747],
      [.reg 1746, .imm ((16 : Nat) : Int), .imm ((0 : Nat) : Int)], some (.imm (-1))⟩⟩ :=
    Shard1.code_shfl_15
  have hn : ∀ (a : Value) (bb cc : Nat) (recv : Value) (ok : Bool),
      (code p L g w).next ⟨.up .loop 4, v, k⟩ ⟨280, .shfl .up a bb cc recv ok⟩ =
      word32 recv (fun x => D.mk' (.total .loop) { v with sc := { v.sc with u16 := x } }) := by
    intros; rfl
  refine sB_shfl_site hp (val := partialAt L g v.sc 4) rfl (by simp [Site.midOk]) hc
    (by decide) (by decide) ?_ hn ?_
  · intro t hat
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hu, -⟩ := hat
    sB_regs at hu; exact hu
  · intro t x hat _ hsub hacc
    obtain ⟨hpc, hflt, -, -, hst, ⟨hlane, h178, h205, h231, h239, h233, h229, h193⟩, -, p263, p264,
        p265, p266, p267, hval, htl⟩ := hat
    sB_regs at hlane h178 h205 h231 h239 h233 h229 h193 p263 p264 p265 p266 p267 htl hval
    rcases t with ⟨tpc, regs, cf, sub, acc, fault⟩
    simp only at hpc hflt hsub hacc hlane h178 h205 h231 h239
    simp only at h233 h229 h193 p263 p264 p265 p266 p267 htl hval
    subst hflt hsub hacc
    have hpc : tpc = 280 := hpc
    have hval : regs 1746 = some (w32 (partialAt L g v.sc 4)) := hval
    subst hpc
    refine ⟨Paths1.path_entry_70, Paths1.path_entry_70_ok, ?_⟩
    apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
    · dsimp only [Paths1.path_entry_70]
      sB_run [hval, hlane, h178, h205, h231, h239, h233, h229, h193, p263, p264, p265, p266, p267,
          htl]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun h => absurd h (by decide), ?_, ?_, ?_, ?_, ?_,
          ?_, ?_⟩
      all_goals sB_regs
      all_goals sB_post [hval, hlane, h178, h205, h231, h239, h233, h229, h193, p263, p264, p265,
          p266, p267, htl]

private theorem sB_up_second0 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.up .second 0, v, k⟩ := by
  have hc : kernel.code[1771]? = some ⟨none, .warp ⟨.shfl .up, some (.int .b 32), [some 2246],
      [.reg 7187, .imm ((1 : Nat) : Int), .imm ((0 : Nat) : Int)], some (.imm (-1))⟩⟩ :=
    Shard1.code_shfl_212
  have hn : ∀ (a : Value) (bb cc : Nat) (recv : Value) (ok : Bool),
      (code p L g w).next ⟨.up .second 0, v, k⟩ ⟨1771, .shfl .up a bb cc recv ok⟩ =
      word32 recv (fun x => D.mk' (.up .second 1) { v with sc := { v.sc with u1 := x } }) := by
    intros; rfl
  refine sB_shfl_site hp (val := partialAt L g v.sc 0) rfl (by simp [Site.midOk]) hc
    (by decide) (by decide) ?_ hn ?_
  · intro t hat
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hu, -⟩ := hat
    sB_regs at hu; exact hu
  · intro t x hat _ hsub hacc
    obtain ⟨hpc, hflt, -, -, hst, ⟨hlane, h1744, h193⟩, hring, h1765, p1766, p1767, p1768, p1769,
        p1770, hval, htl⟩ := hat
    obtain ⟨hr1, hr2⟩ := hring rfl
    sB_regs at hlane h1744 h193 h1765 p1766 p1767 p1768 p1769 p1770 htl hr1 hr2 hval
    rcases t with ⟨tpc, regs, cf, sub, acc, fault⟩
    simp only at hpc hflt hsub hacc hlane h1744 h193 h1765
    simp only at p1766 p1767 p1768 p1769 p1770 htl hr1 hr2 hval
    subst hflt hsub hacc
    have hpc : tpc = 1771 := hpc
    have hval : regs 7187 = some (w32 (partialAt L g v.sc 0)) := hval
    subst hpc
    refine ⟨Paths1.path_entry_383, Paths1.path_entry_383_ok, ?_⟩
    apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
    · dsimp only [Paths1.path_entry_383]
      sB_run [hval, hlane, h1744, h193, h1765, p1766, p1767, p1768, p1769, p1770, htl, hr1, hr2]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
      refine ⟨⟨?_, ?_, ?_⟩, fun _ => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals sB_regs
      all_goals sB_post [hval, hlane, h1744, h193, h1765, p1766, p1767, p1768, p1769, p1770, htl,
          hr1, hr2]

private theorem sB_up_second1 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.up .second 1, v, k⟩ := by
  have hc : kernel.code[1774]? = some ⟨none, .warp ⟨.shfl .up, some (.int .b 32), [some 2249],
      [.reg 2248, .imm ((2 : Nat) : Int), .imm ((0 : Nat) : Int)], some (.imm (-1))⟩⟩ :=
    Shard1.code_shfl_213
  have hn : ∀ (a : Value) (bb cc : Nat) (recv : Value) (ok : Bool),
      (code p L g w).next ⟨.up .second 1, v, k⟩ ⟨1774, .shfl .up a bb cc recv ok⟩ =
      word32 recv (fun x => D.mk' (.up .second 2) { v with sc := { v.sc with u2 := x } }) := by
    intros; rfl
  refine sB_shfl_site hp (val := partialAt L g v.sc 1) rfl (by simp [Site.midOk]) hc
    (by decide) (by decide) ?_ hn ?_
  · intro t hat
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hu, -⟩ := hat
    sB_regs at hu; exact hu
  · intro t x hat _ hsub hacc
    obtain ⟨hpc, hflt, -, -, hst, ⟨hlane, h1744, h193⟩, hring, h1765, p1766, p1767, p1768, p1769,
        p1770, hval, htl⟩ := hat
    obtain ⟨hr1, hr2⟩ := hring rfl
    sB_regs at hlane h1744 h193 h1765 p1766 p1767 p1768 p1769 p1770 htl hr1 hr2 hval
    rcases t with ⟨tpc, regs, cf, sub, acc, fault⟩
    simp only at hpc hflt hsub hacc hlane h1744 h193 h1765
    simp only at p1766 p1767 p1768 p1769 p1770 htl hr1 hr2 hval
    subst hflt hsub hacc
    have hpc : tpc = 1774 := hpc
    have hval : regs 2248 = some (w32 (partialAt L g v.sc 1)) := hval
    subst hpc
    refine ⟨Paths1.path_entry_384, Paths1.path_entry_384_ok, ?_⟩
    apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
    · dsimp only [Paths1.path_entry_384]
      sB_run [hval, hlane, h1744, h193, h1765, p1766, p1767, p1768, p1769, p1770, htl, hr1, hr2]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
      refine ⟨⟨?_, ?_, ?_⟩, fun _ => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals sB_regs
      all_goals sB_post [hval, hlane, h1744, h193, h1765, p1766, p1767, p1768, p1769, p1770, htl,
          hr1, hr2]

private theorem sB_up_second2 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.up .second 2, v, k⟩ := by
  have hc : kernel.code[1777]? = some ⟨none, .warp ⟨.shfl .up, some (.int .b 32), [some 2252],
      [.reg 2251, .imm ((4 : Nat) : Int), .imm ((0 : Nat) : Int)], some (.imm (-1))⟩⟩ :=
    Shard1.code_shfl_214
  have hn : ∀ (a : Value) (bb cc : Nat) (recv : Value) (ok : Bool),
      (code p L g w).next ⟨.up .second 2, v, k⟩ ⟨1777, .shfl .up a bb cc recv ok⟩ =
      word32 recv (fun x => D.mk' (.up .second 3) { v with sc := { v.sc with u4 := x } }) := by
    intros; rfl
  refine sB_shfl_site hp (val := partialAt L g v.sc 2) rfl (by simp [Site.midOk]) hc
    (by decide) (by decide) ?_ hn ?_
  · intro t hat
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hu, -⟩ := hat
    sB_regs at hu; exact hu
  · intro t x hat _ hsub hacc
    obtain ⟨hpc, hflt, -, -, hst, ⟨hlane, h1744, h193⟩, hring, h1765, p1766, p1767, p1768, p1769,
        p1770, hval, htl⟩ := hat
    obtain ⟨hr1, hr2⟩ := hring rfl
    sB_regs at hlane h1744 h193 h1765 p1766 p1767 p1768 p1769 p1770 htl hr1 hr2 hval
    rcases t with ⟨tpc, regs, cf, sub, acc, fault⟩
    simp only at hpc hflt hsub hacc hlane h1744 h193 h1765
    simp only at p1766 p1767 p1768 p1769 p1770 htl hr1 hr2 hval
    subst hflt hsub hacc
    have hpc : tpc = 1777 := hpc
    have hval : regs 2251 = some (w32 (partialAt L g v.sc 2)) := hval
    subst hpc
    refine ⟨Paths1.path_entry_385, Paths1.path_entry_385_ok, ?_⟩
    apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
    · dsimp only [Paths1.path_entry_385]
      sB_run [hval, hlane, h1744, h193, h1765, p1766, p1767, p1768, p1769, p1770, htl, hr1, hr2]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
      refine ⟨⟨?_, ?_, ?_⟩, fun _ => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals sB_regs
      all_goals sB_post [hval, hlane, h1744, h193, h1765, p1766, p1767, p1768, p1769, p1770, htl,
          hr1, hr2]

private theorem sB_up_second3 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.up .second 3, v, k⟩ := by
  have hc : kernel.code[1780]? = some ⟨none, .warp ⟨.shfl .up, some (.int .b 32), [some 2255],
      [.reg 2254, .imm ((8 : Nat) : Int), .imm ((0 : Nat) : Int)], some (.imm (-1))⟩⟩ :=
    Shard1.code_shfl_215
  have hn : ∀ (a : Value) (bb cc : Nat) (recv : Value) (ok : Bool),
      (code p L g w).next ⟨.up .second 3, v, k⟩ ⟨1780, .shfl .up a bb cc recv ok⟩ =
      word32 recv (fun x => D.mk' (.up .second 4) { v with sc := { v.sc with u8 := x } }) := by
    intros; rfl
  refine sB_shfl_site hp (val := partialAt L g v.sc 3) rfl (by simp [Site.midOk]) hc
    (by decide) (by decide) ?_ hn ?_
  · intro t hat
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hu, -⟩ := hat
    sB_regs at hu; exact hu
  · intro t x hat _ hsub hacc
    obtain ⟨hpc, hflt, -, -, hst, ⟨hlane, h1744, h193⟩, hring, h1765, p1766, p1767, p1768, p1769,
        p1770, hval, htl⟩ := hat
    obtain ⟨hr1, hr2⟩ := hring rfl
    sB_regs at hlane h1744 h193 h1765 p1766 p1767 p1768 p1769 p1770 htl hr1 hr2 hval
    rcases t with ⟨tpc, regs, cf, sub, acc, fault⟩
    simp only at hpc hflt hsub hacc hlane h1744 h193 h1765
    simp only at p1766 p1767 p1768 p1769 p1770 htl hr1 hr2 hval
    subst hflt hsub hacc
    have hpc : tpc = 1780 := hpc
    have hval : regs 2254 = some (w32 (partialAt L g v.sc 3)) := hval
    subst hpc
    refine ⟨Paths1.path_entry_386, Paths1.path_entry_386_ok, ?_⟩
    apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
    · dsimp only [Paths1.path_entry_386]
      sB_run [hval, hlane, h1744, h193, h1765, p1766, p1767, p1768, p1769, p1770, htl, hr1, hr2]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
      refine ⟨⟨?_, ?_, ?_⟩, fun _ => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals sB_regs
      all_goals sB_post [hval, hlane, h1744, h193, h1765, p1766, p1767, p1768, p1769, p1770, htl,
          hr1, hr2]

private theorem sB_up_second4 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.up .second 4, v, k⟩ := by
  have hc : kernel.code[1783]? = some ⟨none, .warp ⟨.shfl .up, some (.int .b 32), [some 2258],
      [.reg 2257, .imm ((16 : Nat) : Int), .imm ((0 : Nat) : Int)], some (.imm (-1))⟩⟩ :=
    Shard1.code_shfl_216
  have hn : ∀ (a : Value) (bb cc : Nat) (recv : Value) (ok : Bool),
      (code p L g w).next ⟨.up .second 4, v, k⟩ ⟨1783, .shfl .up a bb cc recv ok⟩ =
      word32 recv (fun x => D.mk' (.total .second) { v with sc := { v.sc with u16 := x } }) := by
    intros; rfl
  refine sB_shfl_site hp (val := partialAt L g v.sc 4) rfl (by simp [Site.midOk]) hc
    (by decide) (by decide) ?_ hn ?_
  · intro t hat
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hu, -⟩ := hat
    sB_regs at hu; exact hu
  · intro t x hat _ hsub hacc
    obtain ⟨hpc, hflt, -, -, hst, ⟨hlane, h1744, h193⟩, hring, h1765, p1766, p1767, p1768, p1769,
        p1770, hval, htl⟩ := hat
    obtain ⟨hr1, hr2⟩ := hring rfl
    sB_regs at hlane h1744 h193 h1765 p1766 p1767 p1768 p1769 p1770 htl hr1 hr2 hval
    rcases t with ⟨tpc, regs, cf, sub, acc, fault⟩
    simp only at hpc hflt hsub hacc hlane h1744 h193 h1765
    simp only at p1766 p1767 p1768 p1769 p1770 htl hr1 hr2 hval
    subst hflt hsub hacc
    have hpc : tpc = 1783 := hpc
    have hval : regs 2257 = some (w32 (partialAt L g v.sc 4)) := hval
    subst hpc
    refine ⟨Paths1.path_entry_387, Paths1.path_entry_387_ok, ?_⟩
    apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
    · dsimp only [Paths1.path_entry_387]
      sB_run [hval, hlane, h1744, h193, h1765, p1766, p1767, p1768, p1769, p1770, htl, hr1, hr2]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
      refine ⟨⟨?_, ?_, ?_⟩, fun _ => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals sB_regs
      all_goals sB_post [hval, hlane, h1744, h193, h1765, p1766, p1767, p1768, p1769, p1770, htl,
          hr1, hr2]

private theorem sB_up_loop20 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.up .loop2 0, v, k⟩ := by
  have hc : kernel.code[1828]? = some ⟨none, .warp ⟨.shfl .up, some (.int .b 32), [some 2267],
      [.reg 7187, .imm ((1 : Nat) : Int), .imm ((0 : Nat) : Int)], some (.imm (-1))⟩⟩ :=
    Shard1.code_shfl_219
  have hn : ∀ (a : Value) (bb cc : Nat) (recv : Value) (ok : Bool),
      (code p L g w).next ⟨.up .loop2 0, v, k⟩ ⟨1828, .shfl .up a bb cc recv ok⟩ =
      word32 recv (fun x => D.mk' (.up .loop2 1) { v with sc := { v.sc with u1 := x } }) := by
    intros; rfl
  refine sB_shfl_site hp (val := partialAt L g v.sc 0) rfl (by simp [Site.midOk]) hc
    (by decide) (by decide) ?_ hn ?_
  · intro t hat
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hu, -⟩ := hat
    sB_regs at hu; exact hu
  · intro t x hat _ hsub hacc
    obtain ⟨hpc, hflt, -, -, hst, ⟨hlane, h1744, h1765, h1791, h1799, h1793, h1789⟩, hring, p1823,
        p1824, p1825, p1826, p1827, hval, htl⟩ := hat
    obtain ⟨hr1, hr2⟩ := hring rfl
    sB_regs at hlane h1744 h1765 h1791 h1799 h1793 h1789 p1823
    sB_regs at p1824 p1825 p1826 p1827 htl hr1 hr2 hval
    rcases t with ⟨tpc, regs, cf, sub, acc, fault⟩
    simp only at hpc hflt hsub hacc hlane h1744 h1765 h1791 h1799 h1793
    simp only at h1789 p1823 p1824 p1825 p1826 p1827 htl hr1 hr2 hval
    subst hflt hsub hacc
    have hpc : tpc = 1828 := hpc
    have hval : regs 7187 = some (w32 (partialAt L g v.sc 0)) := hval
    subst hpc
    refine ⟨Paths1.path_entry_397, Paths1.path_entry_397_ok, ?_⟩
    apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
    · dsimp only [Paths1.path_entry_397]
      sB_run [hval, hlane, h1744, h1765, h1791, h1799, h1793, h1789, p1823, p1824, p1825, p1826,
          p1827, htl, hr1, hr2]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals sB_regs
      all_goals sB_post [hval, hlane, h1744, h1765, h1791, h1799, h1793, h1789, p1823, p1824,
          p1825, p1826, p1827, htl, hr1, hr2]

private theorem sB_up_loop21 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.up .loop2 1, v, k⟩ := by
  have hc : kernel.code[1831]? = some ⟨none, .warp ⟨.shfl .up, some (.int .b 32), [some 2270],
      [.reg 2269, .imm ((2 : Nat) : Int), .imm ((0 : Nat) : Int)], some (.imm (-1))⟩⟩ :=
    Shard1.code_shfl_220
  have hn : ∀ (a : Value) (bb cc : Nat) (recv : Value) (ok : Bool),
      (code p L g w).next ⟨.up .loop2 1, v, k⟩ ⟨1831, .shfl .up a bb cc recv ok⟩ =
      word32 recv (fun x => D.mk' (.up .loop2 2) { v with sc := { v.sc with u2 := x } }) := by
    intros; rfl
  refine sB_shfl_site hp (val := partialAt L g v.sc 1) rfl (by simp [Site.midOk]) hc
    (by decide) (by decide) ?_ hn ?_
  · intro t hat
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hu, -⟩ := hat
    sB_regs at hu; exact hu
  · intro t x hat _ hsub hacc
    obtain ⟨hpc, hflt, -, -, hst, ⟨hlane, h1744, h1765, h1791, h1799, h1793, h1789⟩, hring, p1823,
        p1824, p1825, p1826, p1827, hval, htl⟩ := hat
    obtain ⟨hr1, hr2⟩ := hring rfl
    sB_regs at hlane h1744 h1765 h1791 h1799 h1793 h1789 p1823
    sB_regs at p1824 p1825 p1826 p1827 htl hr1 hr2 hval
    rcases t with ⟨tpc, regs, cf, sub, acc, fault⟩
    simp only at hpc hflt hsub hacc hlane h1744 h1765 h1791 h1799 h1793
    simp only at h1789 p1823 p1824 p1825 p1826 p1827 htl hr1 hr2 hval
    subst hflt hsub hacc
    have hpc : tpc = 1831 := hpc
    have hval : regs 2269 = some (w32 (partialAt L g v.sc 1)) := hval
    subst hpc
    refine ⟨Paths1.path_entry_398, Paths1.path_entry_398_ok, ?_⟩
    apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
    · dsimp only [Paths1.path_entry_398]
      sB_run [hval, hlane, h1744, h1765, h1791, h1799, h1793, h1789, p1823, p1824, p1825, p1826,
          p1827, htl, hr1, hr2]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals sB_regs
      all_goals sB_post [hval, hlane, h1744, h1765, h1791, h1799, h1793, h1789, p1823, p1824,
          p1825, p1826, p1827, htl, hr1, hr2]

private theorem sB_up_loop22 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.up .loop2 2, v, k⟩ := by
  have hc : kernel.code[1834]? = some ⟨none, .warp ⟨.shfl .up, some (.int .b 32), [some 2273],
      [.reg 2272, .imm ((4 : Nat) : Int), .imm ((0 : Nat) : Int)], some (.imm (-1))⟩⟩ :=
    Shard1.code_shfl_221
  have hn : ∀ (a : Value) (bb cc : Nat) (recv : Value) (ok : Bool),
      (code p L g w).next ⟨.up .loop2 2, v, k⟩ ⟨1834, .shfl .up a bb cc recv ok⟩ =
      word32 recv (fun x => D.mk' (.up .loop2 3) { v with sc := { v.sc with u4 := x } }) := by
    intros; rfl
  refine sB_shfl_site hp (val := partialAt L g v.sc 2) rfl (by simp [Site.midOk]) hc
    (by decide) (by decide) ?_ hn ?_
  · intro t hat
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hu, -⟩ := hat
    sB_regs at hu; exact hu
  · intro t x hat _ hsub hacc
    obtain ⟨hpc, hflt, -, -, hst, ⟨hlane, h1744, h1765, h1791, h1799, h1793, h1789⟩, hring, p1823,
        p1824, p1825, p1826, p1827, hval, htl⟩ := hat
    obtain ⟨hr1, hr2⟩ := hring rfl
    sB_regs at hlane h1744 h1765 h1791 h1799 h1793 h1789 p1823
    sB_regs at p1824 p1825 p1826 p1827 htl hr1 hr2 hval
    rcases t with ⟨tpc, regs, cf, sub, acc, fault⟩
    simp only at hpc hflt hsub hacc hlane h1744 h1765 h1791 h1799 h1793
    simp only at h1789 p1823 p1824 p1825 p1826 p1827 htl hr1 hr2 hval
    subst hflt hsub hacc
    have hpc : tpc = 1834 := hpc
    have hval : regs 2272 = some (w32 (partialAt L g v.sc 2)) := hval
    subst hpc
    refine ⟨Paths1.path_entry_399, Paths1.path_entry_399_ok, ?_⟩
    apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
    · dsimp only [Paths1.path_entry_399]
      sB_run [hval, hlane, h1744, h1765, h1791, h1799, h1793, h1789, p1823, p1824, p1825, p1826,
          p1827, htl, hr1, hr2]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals sB_regs
      all_goals sB_post [hval, hlane, h1744, h1765, h1791, h1799, h1793, h1789, p1823, p1824,
          p1825, p1826, p1827, htl, hr1, hr2]

private theorem sB_up_loop23 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.up .loop2 3, v, k⟩ := by
  have hc : kernel.code[1837]? = some ⟨none, .warp ⟨.shfl .up, some (.int .b 32), [some 2276],
      [.reg 2275, .imm ((8 : Nat) : Int), .imm ((0 : Nat) : Int)], some (.imm (-1))⟩⟩ :=
    Shard1.code_shfl_222
  have hn : ∀ (a : Value) (bb cc : Nat) (recv : Value) (ok : Bool),
      (code p L g w).next ⟨.up .loop2 3, v, k⟩ ⟨1837, .shfl .up a bb cc recv ok⟩ =
      word32 recv (fun x => D.mk' (.up .loop2 4) { v with sc := { v.sc with u8 := x } }) := by
    intros; rfl
  refine sB_shfl_site hp (val := partialAt L g v.sc 3) rfl (by simp [Site.midOk]) hc
    (by decide) (by decide) ?_ hn ?_
  · intro t hat
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hu, -⟩ := hat
    sB_regs at hu; exact hu
  · intro t x hat _ hsub hacc
    obtain ⟨hpc, hflt, -, -, hst, ⟨hlane, h1744, h1765, h1791, h1799, h1793, h1789⟩, hring, p1823,
        p1824, p1825, p1826, p1827, hval, htl⟩ := hat
    obtain ⟨hr1, hr2⟩ := hring rfl
    sB_regs at hlane h1744 h1765 h1791 h1799 h1793 h1789 p1823
    sB_regs at p1824 p1825 p1826 p1827 htl hr1 hr2 hval
    rcases t with ⟨tpc, regs, cf, sub, acc, fault⟩
    simp only at hpc hflt hsub hacc hlane h1744 h1765 h1791 h1799 h1793
    simp only at h1789 p1823 p1824 p1825 p1826 p1827 htl hr1 hr2 hval
    subst hflt hsub hacc
    have hpc : tpc = 1837 := hpc
    have hval : regs 2275 = some (w32 (partialAt L g v.sc 3)) := hval
    subst hpc
    refine ⟨Paths1.path_entry_400, Paths1.path_entry_400_ok, ?_⟩
    apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
    · dsimp only [Paths1.path_entry_400]
      sB_run [hval, hlane, h1744, h1765, h1791, h1799, h1793, h1789, p1823, p1824, p1825, p1826,
          p1827, htl, hr1, hr2]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals sB_regs
      all_goals sB_post [hval, hlane, h1744, h1765, h1791, h1799, h1793, h1789, p1823, p1824,
          p1825, p1826, p1827, htl, hr1, hr2]

private theorem sB_up_loop24 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.up .loop2 4, v, k⟩ := by
  have hc : kernel.code[1840]? = some ⟨none, .warp ⟨.shfl .up, some (.int .b 32), [some 2279],
      [.reg 2278, .imm ((16 : Nat) : Int), .imm ((0 : Nat) : Int)], some (.imm (-1))⟩⟩ :=
    Shard1.code_shfl_223
  have hn : ∀ (a : Value) (bb cc : Nat) (recv : Value) (ok : Bool),
      (code p L g w).next ⟨.up .loop2 4, v, k⟩ ⟨1840, .shfl .up a bb cc recv ok⟩ =
      word32 recv (fun x => D.mk' (.total .loop2) { v with sc := { v.sc with u16 := x } }) := by
    intros; rfl
  refine sB_shfl_site hp (val := partialAt L g v.sc 4) rfl (by simp [Site.midOk]) hc
    (by decide) (by decide) ?_ hn ?_
  · intro t hat
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hu, -⟩ := hat
    sB_regs at hu; exact hu
  · intro t x hat _ hsub hacc
    obtain ⟨hpc, hflt, -, -, hst, ⟨hlane, h1744, h1765, h1791, h1799, h1793, h1789⟩, hring, p1823,
        p1824, p1825, p1826, p1827, hval, htl⟩ := hat
    obtain ⟨hr1, hr2⟩ := hring rfl
    sB_regs at hlane h1744 h1765 h1791 h1799 h1793 h1789 p1823
    sB_regs at p1824 p1825 p1826 p1827 htl hr1 hr2 hval
    rcases t with ⟨tpc, regs, cf, sub, acc, fault⟩
    simp only at hpc hflt hsub hacc hlane h1744 h1765 h1791 h1799 h1793
    simp only at h1789 p1823 p1824 p1825 p1826 p1827 htl hr1 hr2 hval
    subst hflt hsub hacc
    have hpc : tpc = 1840 := hpc
    have hval : regs 2278 = some (w32 (partialAt L g v.sc 4)) := hval
    subst hpc
    refine ⟨Paths1.path_entry_401, Paths1.path_entry_401_ok, ?_⟩
    apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
    · dsimp only [Paths1.path_entry_401]
      sB_run [hval, hlane, h1744, h1765, h1791, h1799, h1793, h1789, p1823, p1824, p1825, p1826,
          p1827, htl, hr1, hr2]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals sB_regs
      all_goals sB_post [hval, hlane, h1744, h1765, h1791, h1799, h1793, h1789, p1823, p1824,
          p1825, p1826, p1827, htl, hr1, hr2]

private theorem stepAt_up {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {sc : Scan} {j : Fin 5} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.up sc j, v, k⟩ := by
  cases sc <;> fin_cases j
  · exact sB_up_first0 hp
  · exact sB_up_first1 hp
  · exact sB_up_first2 hp
  · exact sB_up_first3 hp
  · exact sB_up_first4 hp
  · exact sB_up_loop0 hp
  · exact sB_up_loop1 hp
  · exact sB_up_loop2 hp
  · exact sB_up_loop3 hp
  · exact sB_up_loop4 hp
  · exact sB_up_second0 hp
  · exact sB_up_second1 hp
  · exact sB_up_second2 hp
  · exact sB_up_second3 hp
  · exact sB_up_second4 hp
  · exact sB_up_loop20 hp
  · exact sB_up_loop21 hp
  · exact sB_up_loop22 hp
  · exact sB_up_loop23 hp
  · exact sB_up_loop24 hp


private theorem sB_seg_x355_e {p : Params} {L : Launch} {g w : Nat}
    {gx cur tot pre tl : BitVec 64} {regs : Nat → Option Value} {cf : Option Bool}
    (hat : sB_At288 p L g w gx cur tot pre tl regs cf)
    (hc : scmp .ge .s gx (BitVec.ofNat 64 p.batch) = true) :
    ∃ r1, execPath Assumptions.all L g Paths1.path_entry_73 ⟨288, regs, cf, 0, [], none⟩ =
      some ⟨355, r1, cf, 0, [], none⟩ ∧ StartRegs p L g w ⟨355, r1, cf, 0, [], none⟩ ∧
      r1 771 = some (.pred false) := by
  obtain ⟨hst, hgx, -, -, -, -, -, -, -, hbat⟩ := hat
  have hc' := hc
  sB_cnorm at hc'
  apply Exists.intro; refine ⟨?_, ?_, ?_⟩
  · rw [show regs = toRegsOver [] regs from rfl]
    dsimp only [Paths1.path_entry_73]
    sB_run2 [hgx, hbat, hc'] [hc']
  · exact startRegs_over hst
  · sB_post []

private theorem sB_seg_r80 {p : Params} {L : Launch} {g w : Nat}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hst : StartRegs p L g w ⟨355, regs, cf, 0, [], none⟩) (h771 : regs 771 = some (.pred false)) :
    ∃ r1, execPath Assumptions.all L g Paths1.path_entry_80 ⟨355, regs, cf, 0, [], none⟩ =
      some ⟨1862, r1, cf, 0, [], none⟩ ∧ StartRegs p L g w ⟨1862, r1, cf, 0, [], none⟩ ∧
      r1 7179 = some (w32 (i32 0)) ∧ r1 7180 = some (w32 (i32 1)) ∧
      r1 7192 = some (w32 (i32 1)) := by
  obtain ⟨h1061, h1062, -, h1663, h2535, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -⟩ := id hst
  simp only [sB_regs4] at h1061 h1062 h1663 h2535
  apply Exists.intro; refine ⟨?_, ?_⟩
  · rw [show regs = toRegsOver [] regs from rfl]
    dsimp only [Paths1.path_entry_80]
    sB_run2 [h1061, h1062, h1663, h2535, h771] []
  · clear h1061 h1663 h771
    refine ⟨startRegs_over hst, ?_, ?_, ?_⟩
    all_goals sB_post []

private theorem sB_seg_dw0 {p : Params} {L : Launch} {g w : Nat} {V : V}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hst : StartRegs p L g w ⟨1862, regs, cf, 0, [], none⟩)
    (hs : regs 7179 = some (w32 (i32 0))) (hq : regs 7180 = some (w32 (i32 1)))
    (hqp : regs 7192 = some (w32 (i32 1))) :
    ∃ P, checkCodeTable kernel P ∧
      Lands (code p L g w) P (D.mk' (.dw 0) (drain0 V)) ⟨1862, regs, cf, 0, [], none⟩ := by
  obtain ⟨-, h1062, -, -, h2535, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -⟩ := id hst
  simp only [sB_regs4] at h1062 h2535
  refine ⟨Paths1.path_entry_408, Paths1.path_entry_408_ok, ?_⟩
  apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
  · rw [show regs = toRegsOver [] regs from rfl]
    dsimp only [Paths1.path_entry_408]
    sB_run2 [h1062, h2535, hs, hq, hqp] []
  · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    all_goals sB_regs
    all_goals sB_post [h1062, h2535, hs, hq, hqp, emptyAt, sbW, drain0]

private theorem sB_seg_dw_e {p : Params} {L : Launch} {g w : Nat} {V : V}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hst : StartRegs p L g w ⟨355, regs, cf, 0, [], none⟩) (h771 : regs 771 = some (.pred false)) :
    ∃ P, checkCodeTable kernel P ∧
      Lands (code p L g w) P (D.mk' (.dw 0) (drain0 V)) ⟨355, regs, cf, 0, [], none⟩ := by
  obtain ⟨r1, hx, hst1, hs, hq, hqp⟩ := sB_seg_r80 hst h771
  exact sB_comp Paths1.path_entry_80_ok hx (sB_seg_dw0 hst1 hs hq hqp)

private theorem sB_seg_xd_e {p : Params} {L : Launch} {g w : Nat} {V : V}
    {gx cur tot pre tl : BitVec 64} {regs : Nat → Option Value} {cf : Option Bool}
    (hat : sB_At288 p L g w gx cur tot pre tl regs cf)
    (hc : scmp .ge .s gx (BitVec.ofNat 64 p.batch) = true) :
    ∃ P, checkCodeTable kernel P ∧
      Lands (code p L g w) P (D.mk' (.dw 0) (drain0 V)) ⟨288, regs, cf, 0, [], none⟩ := by
  obtain ⟨r1, hx, hst, h771⟩ := sB_seg_x355_e hat hc
  exact sB_comp Paths1.path_entry_73_ok hx (sB_seg_dw_e hst h771)

private theorem sB_seg_xv_e {p : Params} {L : Launch} {g w : Nat} {V : V}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : sB_At288 p L g w V.sc.gx V.sc.cur V.sc.tot (prefixD L g V.sc) V.sc.tl regs cf)
    (hc : ¬scmp .ge .s V.sc.gx (BitVec.ofNat 64 p.batch) = true) :
    ∃ P, checkCodeTable kernel P ∧
      Lands (code p L g w) P (D.mk' (.vote false) V) ⟨288, regs, cf, 0, [], none⟩ := by
  obtain ⟨hst, hgx, hcur, htot, hpre, htl, hhd, hlane, h193, hbat⟩ := hat
  obtain ⟨h1061, h1062, h1072, h1663, h2535, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, h7506⟩ := id hst
  simp only [sB_regs4] at h1061 h1062 h1072 h1663 h2535 h7506
  have hc' := hc
  sB_cnorm at hc'
  refine ⟨Paths1.path_entry_73 ++ Paths1.path_entry_74,
      (Step.checkCodeTable_append Paths1.path_entry_73_ok Paths1.path_entry_74_ok), ?_⟩
  apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
  · rw [show regs = toRegsOver [] regs from rfl]
    apply sB_exec_app
    · dsimp only [Paths1.path_entry_73]
      sB_run2 [hgx, hcur, htot, hpre, htl, hhd, hlane, h193, hbat, h1061, h1062, h1072, h1663,
          h2535, h7506, hc']
        [hc']
    · dsimp only [Paths1.path_entry_74]
      sB_run2 [hgx, hcur, htot, hpre, htl, hhd, hlane, h193, hbat, h1061, h1062, h1072, h1663,
          h2535, h7506, hc']
        [hc']
  · clear hc hc'
    refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals sB_regs
    all_goals sB_post [hgx, hcur, htot, hpre, htl, hhd, hlane, h193, hbat, h1061, h1062, h1072,
        h1663, h2535, h7506]

private theorem sB_seg_hx_e {p : Params} {L : Launch} {g w : Nat}
    {grp acc tot pre tl : BitVec 64} {regs : Nat → Option Value} {cf : Option Bool}
    (hat : sB_At234 p L g w grp acc tot pre tl regs cf)
    (hle : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (hc : scmp .ge .s (addi grp 31) (BitVec.ofNat 64 p.batch) = true) :
    ∃ r1, execPath Assumptions.all L g (Paths1.path_entry_59 ++ Paths1.path_entry_72) ⟨234, regs,
        cf, 0, [], none⟩ =
      some ⟨288, r1, cf, 0, [],
          none⟩ ∧ sB_At288 p L g w (min32 (addi grp 31) (BitVec.ofNat 64 p.batch)) (addi (ctaW L
              g) 1) tot pre tl r1 cf := by
  obtain ⟨hst, hgrp, hacc, htot, hpre, htl, hhd, hlane, h193, hbat, hc1⟩ := hat
  obtain ⟨h1061, h1062, h1072, h1663, h2535, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, h7506⟩ := id hst
  simp only [sB_regs4] at h1061 h1062 h1072 h1663 h2535 h7506
  have hc' := hc
  sB_cnorm at hc'
  have hle' := hle
  sB_cnorm at hle'
  apply Exists.intro; refine ⟨?_, ?_⟩
  · rw [show regs = toRegsOver [] regs from rfl]
    apply sB_exec_app
    · dsimp only [Paths1.path_entry_59]
      sB_run2 [hgrp, hacc, htot, hpre, htl, hhd, hlane, h193, hbat, hc1, h1061, h1062, h1072,
          h1663, h2535, h7506, hc', hle']
        [hc', hle']
    · dsimp only [Paths1.path_entry_72]
      sB_run2 [hgrp, hacc, htot, hpre, htl, hhd, hlane, h193, hbat, hc1, h1061, h1062, h1072,
          h1663, h2535, h7506, hc', hle']
        [hc', hle']
  · clear hc hc' hle hle'
    refine ⟨startRegs_over hst, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals sB_post [hgrp, hacc, htot, hpre, htl, hhd, hlane, h193, hbat, hc1, h1061, h1062,
        h1072, h1663, h2535, h7506]

private theorem sB_seg_hd_e {p : Params} {L : Launch} {g w : Nat} {V : V}
    {tot pre tl : BitVec 64} {regs : Nat → Option Value} {cf : Option Bool}
    (hat : sB_At234 p L g w V.sc.grp V.sc.acc tot pre tl regs cf)
    (hc : ¬scmp .ge .s (addi V.sc.grp 31) (BitVec.ofNat 64 p.batch) = true)
    (hc2 : scmp .gt .s (reqOf L g V.sc.grp) (BitVec.ofNat 64 p.batch) = true) (hw0 : V.sc.w = i32
        0) :
    ∃ P, checkCodeTable kernel P ∧
      Lands (code p L g w) P (D.mk' (.down .loop) V)
        ⟨234, regs, cf, 0, [], none⟩ := by
  obtain ⟨hst, hgrp, hacc, htot, hpre, htl, hhd, hlane, h193, hbat, hc1⟩ := hat
  obtain ⟨h1061, h1062, h1072, h1663, h2535, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, h7506⟩ := id hst
  simp only [sB_regs4] at h1061 h1062 h1072 h1663 h2535 h7506
  have hc' := hc
  sB_cnorm at hc'
  have hc2' := hc2
  sB_cnorm at hc2'
  refine ⟨Paths1.path_entry_59 ++ Paths1.path_entry_60 ++ Paths1.path_entry_62,
      (Step.checkCodeTable_append (Step.checkCodeTable_append Paths1.path_entry_59_ok
          Paths1.path_entry_60_ok) Paths1.path_entry_62_ok), ?_⟩
  apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
  · rw [show regs = toRegsOver [] regs from rfl]
    apply sB_exec_app
    · apply sB_exec_app
      · dsimp only [Paths1.path_entry_59]
        sB_run2 [hgrp, hacc, htot, hpre, htl, hhd, hlane, h193, hbat, hc1, h1061, h1062, h1072,
            h1663, h2535, h7506, hc', hc2']
          [hc', hc2']
      · dsimp only [Paths1.path_entry_60]
        sB_run2 [hgrp, hacc, htot, hpre, htl, hhd, hlane, h193, hbat, hc1, h1061, h1062, h1072,
            h1663, h2535, h7506, hc', hc2']
          [hc', hc2']
    · dsimp only [Paths1.path_entry_62]
      sB_run2 [hgrp, hacc, htot, hpre, htl, hhd, hlane, h193, hbat, hc1, h1061, h1062, h1072,
          h1663, h2535, h7506, hc', hc2']
        [hc', hc2']
  · clear hc hc' hc2 hc2'
    refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun h => absurd h (by decide), ?_, ?_⟩
    all_goals sB_regs
    all_goals (try rw [hw0])
    all_goals sB_post [hgrp, hacc, htot, hpre, htl, hhd, hlane, h193, hbat, hc1, h1061, h1062,
        h1072, h1663, h2535, h7506, WordAddrRegs]

private theorem sB_seg_hw_e {p : Params} {L : Launch} {g w : Nat} {V : V}
    {tot pre tl : BitVec 64} {regs : Nat → Option Value} {cf : Option Bool}
    (hat : sB_At234 p L g w V.sc.grp V.sc.acc tot pre tl regs cf)
    (hc : ¬scmp .ge .s (addi V.sc.grp 31) (BitVec.ofNat 64 p.batch) = true)
    (hc2 : ¬scmp .gt .s (reqOf L g V.sc.grp) (BitVec.ofNat 64 p.batch) = true) :
    ∃ P, checkCodeTable kernel P ∧
      Lands (code p L g w) P (D.mk' (.word .loop) V)
        ⟨234, regs, cf, 0, [], none⟩ := by
  obtain ⟨hst, hgrp, hacc, htot, hpre, htl, hhd, hlane, h193, hbat, hc1⟩ := hat
  obtain ⟨h1061, h1062, h1072, h1663, h2535, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, h7506⟩ := id hst
  simp only [sB_regs4] at h1061 h1062 h1072 h1663 h2535 h7506
  have hc' := hc
  sB_cnorm at hc'
  have hc2' := hc2
  sB_cnorm at hc2'
  refine ⟨Paths1.path_entry_59 ++ Paths1.path_entry_60 ++ Paths1.path_entry_61,
      (Step.checkCodeTable_append (Step.checkCodeTable_append Paths1.path_entry_59_ok
          Paths1.path_entry_60_ok) Paths1.path_entry_61_ok), ?_⟩
  apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
  · rw [show regs = toRegsOver [] regs from rfl]
    apply sB_exec_app
    · apply sB_exec_app
      · dsimp only [Paths1.path_entry_59]
        sB_run2 [hgrp, hacc, htot, hpre, htl, hhd, hlane, h193, hbat, hc1, h1061, h1062, h1072,
            h1663, h2535, h7506, hc', hc2']
          [hc', hc2']
      · dsimp only [Paths1.path_entry_60]
        sB_run2 [hgrp, hacc, htot, hpre, htl, hhd, hlane, h193, hbat, hc1, h1061, h1062, h1072,
            h1663, h2535, h7506, hc', hc2']
          [hc', hc2']
    · dsimp only [Paths1.path_entry_61]
      sB_run2 [hgrp, hacc, htot, hpre, htl, hhd, hlane, h193, hbat, hc1, h1061, h1062, h1072,
          h1663, h2535, h7506, hc', hc2']
        [hc', hc2']
  · clear hc hc' hc2 hc2'
    refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun h => absurd h (by decide), ?_⟩
    all_goals sB_regs
    all_goals sB_post [hgrp, hacc, htot, hpre, htl, hhd, hlane, h193, hbat, hc1, h1061, h1062,
        h1072, h1663, h2535, h7506, WordAddrRegs]

private theorem sB_seg_xd_l {p : Params} {L : Launch} {g w : Nat} {V : V}
    {gx cur tot pre tl : BitVec 64} {regs : Nat → Option Value} {cf : Option Bool}
    (hat : sB_At1848 p L g w gx cur tot pre tl V.slot V.par regs cf)
    (hc : scmp .ge .s gx (paramW p.batch) = true) :
    ∃ P, checkCodeTable kernel P ∧
      Lands (code p L g w) P (D.mk' (.dw 0) { V with qp := i32 0 }) ⟨1848, regs, cf, 0, [],
          none⟩ := by
  obtain ⟨hst, hgx, hcur, htot, hpre, htl, hhd, hlane, hbat, hs, hq⟩ := hat
  obtain ⟨h1061, h1062, h1072, h1663, h2535, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, h7506⟩ := id hst
  simp only [sB_regs4] at h1061 h1062 h1072 h1663 h2535 h7506
  have hc' := hc
  sB_cnorm at hc'
  refine ⟨Paths1.path_entry_404 ++ Paths1.path_entry_408,
      (Step.checkCodeTable_append Paths1.path_entry_404_ok Paths1.path_entry_408_ok), ?_⟩
  apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
  · rw [show regs = toRegsOver [] regs from rfl]
    apply sB_exec_app
    · dsimp only [Paths1.path_entry_404]
      sB_run2 [hgx, hcur, htot, hpre, htl, hhd, hlane, hbat, hs, hq, h1061, h1062, h1072, h1663,
          h2535, h7506, hc']
        [hc']
    · dsimp only [Paths1.path_entry_408]
      sB_run2 [hgx, hcur, htot, hpre, htl, hhd, hlane, hbat, hs, hq, h1061, h1062, h1072, h1663,
          h2535, h7506, hc']
        [hc']
  · clear hc hc' hgx hcur htot hpre htl hhd hlane hbat h1061 h1072 h1663 h7506
    refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    all_goals sB_regs
    all_goals sB_post [h1062, h2535, hs, hq, emptyAt, sbW, drain0]

private theorem sB_seg_xv_l {p : Params} {L : Launch} {g w : Nat} {V : V}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : sB_At1848 p L g w V.sc.gx V.sc.cur V.sc.tot (prefixD L g V.sc) V.sc.tl V.slot V.par
        regs cf)
    (hc : ¬scmp .ge .s V.sc.gx (paramW p.batch) = true) (hq0 : V.qp = i32 0) :
    ∃ P, checkCodeTable kernel P ∧
      Lands (code p L g w) P (D.mk' (.vote true) V) ⟨1848, regs, cf, 0, [], none⟩ := by
  obtain ⟨hst, hgx, hcur, htot, hpre, htl, hhd, hlane, hbat, hs, hq⟩ := hat
  obtain ⟨h1061, h1062, h1072, h1663, h2535, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, h7506⟩ := id hst
  simp only [sB_regs4] at h1061 h1062 h1072 h1663 h2535 h7506
  have hc' := hc
  sB_cnorm at hc'
  refine ⟨Paths1.path_entry_404 ++ Paths1.path_entry_405,
      (Step.checkCodeTable_append Paths1.path_entry_404_ok Paths1.path_entry_405_ok), ?_⟩
  apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
  · rw [show regs = toRegsOver [] regs from rfl]
    apply sB_exec_app
    · dsimp only [Paths1.path_entry_404]
      sB_run2 [hgx, hcur, htot, hpre, htl, hhd, hlane, hbat, hs, hq, h1061, h1062, h1072, h1663,
          h2535, h7506, hc']
        [hc']
    · dsimp only [Paths1.path_entry_405]
      sB_run2 [hgx, hcur, htot, hpre, htl, hhd, hlane, hbat, hs, hq, h1061, h1062, h1072, h1663,
          h2535, h7506, hc']
        [hc']
  · clear hc hc'
    refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    all_goals sB_regs
    all_goals (try rw [hq0])
    all_goals sB_post [hgx, hcur, htot, hpre, htl, hhd, hlane, hbat, hs, hq, h1061, h1062, h1072,
        h1663, h2535, h7506]

private theorem sB_seg_hx_l {p : Params} {L : Launch} {g w : Nat} {s q : BitVec 64}
    {grp acc tot pre tl : BitVec 64} {regs : Nat → Option Value} {cf : Option Bool}
    (hat : sB_At1794 p L g w grp acc tot pre tl s q regs cf)
    (hle : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (hc : scmp .ge .s (addi grp 31) (paramW p.batch) = true) :
    ∃ r1, execPath Assumptions.all L g (Paths1.path_entry_390 ++ Paths1.path_entry_403) ⟨1794,
        regs, cf, 0, [], none⟩ =
      some ⟨1848, r1, cf, 0, [],
          none⟩ ∧ sB_At1848 p L g w (min32 (addi grp 31) (paramW p.batch)) (addi (ctaW L g) 1) tot
              pre tl s q r1 cf := by
  obtain ⟨hst, hgrp, hacc, htot, hpre, htl, hhd, hlane, hbat, hs, hq, hc1⟩ := hat
  obtain ⟨h1061, h1062, h1072, h1663, h2535, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, h7506⟩ := id hst
  simp only [sB_regs4] at h1061 h1062 h1072 h1663 h2535 h7506
  have hc' := hc
  sB_cnorm at hc'
  have hle' := hle
  sB_cnorm at hle'
  apply Exists.intro; refine ⟨?_, ?_⟩
  · rw [show regs = toRegsOver [] regs from rfl]
    apply sB_exec_app
    · dsimp only [Paths1.path_entry_390]
      sB_run2 [hgrp, hacc, htot, hpre, htl, hhd, hlane, hbat, hs, hq, hc1, h1061, h1062, h1072,
          h1663, h2535, h7506, hc', hle']
        [hc', hle']
    · dsimp only [Paths1.path_entry_403]
      sB_run2 [hgrp, hacc, htot, hpre, htl, hhd, hlane, hbat, hs, hq, hc1, h1061, h1062, h1072,
          h1663, h2535, h7506, hc', hle']
        [hc', hle']
  · clear hc hc' hle hle'
    refine ⟨startRegs_over hst, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals sB_post [hgrp, hacc, htot, hpre, htl, hhd, hlane, hbat, hs, hq, hc1, h1061, h1062,
        h1072, h1663, h2535, h7506]

private theorem sB_seg_hd_l {p : Params} {L : Launch} {g w : Nat} {V : V}
    {tot pre tl : BitVec 64} {regs : Nat → Option Value} {cf : Option Bool}
    (hat : sB_At1794 p L g w V.sc.grp V.sc.acc tot pre tl V.slot V.par regs cf)
    (hc : ¬scmp .ge .s (addi V.sc.grp 31) (paramW p.batch) = true)
    (hc2 : scmp .gt .s (reqOf L g V.sc.grp) (paramW p.batch) = true) (hw0 : V.sc.w = i32 0) :
    ∃ P, checkCodeTable kernel P ∧
      Lands (code p L g w) P (D.mk' (.down .loop2) V)
        ⟨1794, regs, cf, 0, [], none⟩ := by
  obtain ⟨hst, hgrp, hacc, htot, hpre, htl, hhd, hlane, hbat, hs, hq, hc1⟩ := hat
  obtain ⟨h1061, h1062, h1072, h1663, h2535, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, h7506⟩ := id hst
  simp only [sB_regs4] at h1061 h1062 h1072 h1663 h2535 h7506
  have hc' := hc
  sB_cnorm at hc'
  have hc2' := hc2
  sB_cnorm at hc2'
  refine ⟨Paths1.path_entry_390 ++ Paths1.path_entry_391 ++ Paths1.path_entry_393,
      (Step.checkCodeTable_append (Step.checkCodeTable_append Paths1.path_entry_390_ok
          Paths1.path_entry_391_ok) Paths1.path_entry_393_ok), ?_⟩
  apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
  · rw [show regs = toRegsOver [] regs from rfl]
    apply sB_exec_app
    · apply sB_exec_app
      · dsimp only [Paths1.path_entry_390]
        sB_run2 [hgrp, hacc, htot, hpre, htl, hhd, hlane, hbat, hs, hq, hc1, h1061, h1062, h1072,
            h1663, h2535, h7506, hc', hc2']
          [hc', hc2']
      · dsimp only [Paths1.path_entry_391]
        sB_run2 [hgrp, hacc, htot, hpre, htl, hhd, hlane, hbat, hs, hq, hc1, h1061, h1062, h1072,
            h1663, h2535, h7506, hc', hc2']
          [hc', hc2']
    · dsimp only [Paths1.path_entry_393]
      sB_run2 [hgrp, hacc, htot, hpre, htl, hhd, hlane, hbat, hs, hq, hc1, h1061, h1062, h1072,
          h1663, h2535, h7506, hc', hc2']
        [hc', hc2']
  · clear hc hc' hc2 hc2'
    refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ => ⟨?_, ?_⟩, ?_, ?_⟩
    all_goals sB_regs
    all_goals (try rw [hw0])
    all_goals sB_post [hgrp, hacc, htot, hpre, htl, hhd, hlane, hbat, hs, hq, hc1, h1061, h1062,
        h1072, h1663, h2535, h7506, WordAddrRegs]

private theorem sB_seg_hw_l {p : Params} {L : Launch} {g w : Nat} {V : V}
    {tot pre tl : BitVec 64} {regs : Nat → Option Value} {cf : Option Bool}
    (hat : sB_At1794 p L g w V.sc.grp V.sc.acc tot pre tl V.slot V.par regs cf)
    (hc : ¬scmp .ge .s (addi V.sc.grp 31) (paramW p.batch) = true)
    (hc2 : ¬scmp .gt .s (reqOf L g V.sc.grp) (paramW p.batch) = true) :
    ∃ P, checkCodeTable kernel P ∧
      Lands (code p L g w) P (D.mk' (.word .loop2) V)
        ⟨1794, regs, cf, 0, [], none⟩ := by
  obtain ⟨hst, hgrp, hacc, htot, hpre, htl, hhd, hlane, hbat, hs, hq, hc1⟩ := hat
  obtain ⟨h1061, h1062, h1072, h1663, h2535, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, h7506⟩ := id hst
  simp only [sB_regs4] at h1061 h1062 h1072 h1663 h2535 h7506
  have hc' := hc
  sB_cnorm at hc'
  have hc2' := hc2
  sB_cnorm at hc2'
  refine ⟨Paths1.path_entry_390 ++ Paths1.path_entry_391 ++ Paths1.path_entry_392,
      (Step.checkCodeTable_append (Step.checkCodeTable_append Paths1.path_entry_390_ok
          Paths1.path_entry_391_ok) Paths1.path_entry_392_ok), ?_⟩
  apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
  · rw [show regs = toRegsOver [] regs from rfl]
    apply sB_exec_app
    · apply sB_exec_app
      · dsimp only [Paths1.path_entry_390]
        sB_run2 [hgrp, hacc, htot, hpre, htl, hhd, hlane, hbat, hs, hq, hc1, h1061, h1062, h1072,
            h1663, h2535, h7506, hc', hc2']
          [hc', hc2']
      · dsimp only [Paths1.path_entry_391]
        sB_run2 [hgrp, hacc, htot, hpre, htl, hhd, hlane, hbat, hs, hq, hc1, h1061, h1062, h1072,
            h1663, h2535, h7506, hc', hc2']
          [hc', hc2']
    · dsimp only [Paths1.path_entry_392]
      sB_run2 [hgrp, hacc, htot, hpre, htl, hhd, hlane, hbat, hs, hq, hc1, h1061, h1062, h1072,
          h1663, h2535, h7506, hc', hc2']
        [hc', hc2']
  · clear hc hc' hc2 hc2'
    refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ => ⟨?_, ?_⟩, ?_⟩
    all_goals sB_regs
    all_goals sB_post [hgrp, hacc, htot, hpre, htl, hhd, hlane, hbat, hs, hq, hc1, h1061, h1062,
        h1072, h1663, h2535, h7506, WordAddrRegs]

private theorem sB_pre_first_x {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .first, v, 0⟩ ⟨226, regs, cf, 0, [], none⟩)
    (h1 : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true) :
    ∃ r1, execPath Assumptions.all L g (Paths1.path_entry_57)
      ⟨226 + 1, toRegsOver [(7164, w32 x)] regs, cf, 0, [], none⟩ =
      some ⟨288, r1, cf, 0, [],
          none⟩ ∧ sB_At288 p L g w (i32 0) (mul32 x (headsW p)) x (partialAt L g v.sc 5) v.sc.tl
              r1 cf := by
  obtain ⟨-, -, -, -, hst, ⟨hlane, h178⟩, -, h205, hval, htl, h193⟩ := hat
  obtain ⟨h1061, h1062, h1072, h1663, h2535, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, h7506⟩ := id hst
  simp only [sB_regs4] at h1061 h1062 h1072 h1663 h2535 h7506
  sB_regs at hlane h178 h205 hval htl h193
  have h1' := h1
  sB_cnorm at h1'
  apply Exists.intro; refine ⟨?_, ?_⟩
  · dsimp only [Paths1.path_entry_57]
    sB_run2 [hlane, h178, h205, hval, htl, h193, h1061, h1062, h1072, h1663, h2535, h7506, h1']
      [h1']
  · clear h1 h1'
    refine ⟨startRegs_over hst, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals sB_post [hlane, h178, h205, hval, htl, h193, h1061, h1062, h1072, h1663, h2535, h7506]


private theorem sB_pre_first_h {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .first, v, 0⟩ ⟨226, regs, cf, 0, [], none⟩)
    (h1 : ¬scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true) :
    ∃ r1, execPath Assumptions.all L g (Paths1.path_entry_57 ++ Paths1.path_entry_58)
      ⟨226 + 1, toRegsOver [(7164, w32 x)] regs, cf, 0, [], none⟩ =
      some ⟨234, r1, cf, 0, [],
          none⟩ ∧ sB_At234 p L g w (i32 0) (mul32 x (headsW p)) x (partialAt L g v.sc 5) v.sc.tl
              r1 cf := by
  obtain ⟨-, -, -, -, hst, ⟨hlane, h178⟩, -, h205, hval, htl, h193⟩ := hat
  obtain ⟨h1061, h1062, h1072, h1663, h2535, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, h7506⟩ := id hst
  simp only [sB_regs4] at h1061 h1062 h1072 h1663 h2535 h7506
  sB_regs at hlane h178 h205 hval htl h193
  have h1' := h1
  sB_cnorm at h1'
  apply Exists.intro; refine ⟨?_, ?_⟩
  · apply sB_exec_app
    · dsimp only [Paths1.path_entry_57]
      sB_run2 [hlane, h178, h205, hval, htl, h193, h1061, h1062, h1072, h1663, h2535, h7506, h1']
        [h1']
    · dsimp only [Paths1.path_entry_58]
      sB_run2 [hlane, h178, h205, hval, htl, h193, h1061, h1062, h1072, h1663, h2535, h7506, h1']
        [h1']
  · clear h1 h1'
    refine ⟨startRegs_over hst, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals sB_post [hlane, h178, h205, hval, htl, h193, h1061, h1062, h1072, h1663, h2535, h7506]


private theorem sB_pre_loop_x {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .loop, v, 0⟩ ⟨283, regs, cf, 0, [], none⟩)
    (h1 : ¬scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = true) :
    ∃ r1, execPath Assumptions.all L g (Paths1.path_entry_71 ++ Paths1.path_entry_72)
      ⟨283 + 1, toRegsOver [(7164, w32 x)] regs, cf, 0, [], none⟩ =
      some ⟨288, r1, cf, 0, [],
          none⟩ ∧ sB_At288 p L g w (min32 (addi v.sc.grp 31) (BitVec.ofNat 64 p.batch)) (mad32 x
              (headsW p) v.sc.acc) x (partialAt L g v.sc 5) v.sc.tl r1 cf := by
  obtain ⟨-, -, -, -, hst, ⟨hlane, h178, h205, h231, h239, h233, h229, h193⟩, -, p263, p264, p265,
      p266, p267, hval, htl⟩ := hat
  obtain ⟨h1061, h1062, h1072, h1663, h2535, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, h7506⟩ := id hst
  simp only [sB_regs4] at h1061 h1062 h1072 h1663 h2535 h7506
  sB_regs at hlane h178 h205 h231 h239 h233 h229 h193 hval htl
  sB_normr at h229 h239 h231 h233
  have h1' := h1
  sB_cnorm at h1'
  apply Exists.intro; refine ⟨?_, ?_⟩
  · apply sB_exec_app
    · dsimp only [Paths1.path_entry_71]
      sB_run2 [hlane, h178, h205, h231, h239, h233, h229, h193, hval, htl, h1061, h1062, h1072,
          h1663, h2535, h7506, h1']
        [h1']
    · dsimp only [Paths1.path_entry_72]
      sB_run2 [hlane, h178, h205, h231, h239, h233, h229, h193, hval, htl, h1061, h1062, h1072,
          h1663, h2535, h7506, h1']
        [h1']
  · clear h1 h1'
    refine ⟨startRegs_over hst, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals sB_post [hlane, h178, h205, h231, h239, h233, h229, h193, hval, htl, h1061, h1062,
        h1072, h1663, h2535, h7506]


private theorem sB_pre_loop_h {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .loop, v, 0⟩ ⟨283, regs, cf, 0, [], none⟩)
    (h1 : scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = true) :
    ∃ r1, execPath Assumptions.all L g (Paths1.path_entry_71 ++ Paths1.path_entry_72)
      ⟨283 + 1, toRegsOver [(7164, w32 x)] regs, cf, 0, [], none⟩ =
      some ⟨234, r1, cf, 0, [],
          none⟩ ∧ sB_At234 p L g w (min32 (addi v.sc.grp 31) (BitVec.ofNat 64 p.batch)) (mad32 x
              (headsW p) v.sc.acc) x (partialAt L g v.sc 5) v.sc.tl r1 cf := by
  obtain ⟨-, -, -, -, hst, ⟨hlane, h178, h205, h231, h239, h233, h229, h193⟩, -, p263, p264, p265,
      p266, p267, hval, htl⟩ := hat
  obtain ⟨h1061, h1062, h1072, h1663, h2535, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, h7506⟩ := id hst
  simp only [sB_regs4] at h1061 h1062 h1072 h1663 h2535 h7506
  sB_regs at hlane h178 h205 h231 h239 h233 h229 h193 hval htl
  sB_normr at h229 h239 h231 h233
  have h1' := h1
  sB_cnorm at h1'
  apply Exists.intro; refine ⟨?_, ?_⟩
  · apply sB_exec_app
    · dsimp only [Paths1.path_entry_71]
      sB_run2 [hlane, h178, h205, h231, h239, h233, h229, h193, hval, htl, h1061, h1062, h1072,
          h1663, h2535, h7506, h1']
        [h1']
    · dsimp only [Paths1.path_entry_72]
      sB_run2 [hlane, h178, h205, h231, h239, h233, h229, h193, hval, htl, h1061, h1062, h1072,
          h1663, h2535, h7506, h1']
        [h1']
  · clear h1 h1'
    refine ⟨startRegs_over hst, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals sB_post [hlane, h178, h205, h231, h239, h233, h229, h193, hval, htl, h1061, h1062,
        h1072, h1663, h2535, h7506]


private theorem sB_pre_second_x {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .second, v, 0⟩ ⟨1786, regs, cf, 0, [], none⟩)
    (h1 : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true) :
    ∃ r1, execPath Assumptions.all L g (Paths1.path_entry_388)
      ⟨1786 + 1, toRegsOver [(7189, w32 x)] regs, cf, 0, [], none⟩ =
      some ⟨1848, r1, cf, 0, [],
          none⟩ ∧ sB_At1848 p L g w (i32 0) (mul32 x (headsW p)) x (partialAt L g v.sc 5) v.sc.tl
              v.slot v.par r1 cf := by
  obtain ⟨-, -, -, -, hst, ⟨hlane, h1744, h193⟩, hring, h1765, p1766, p1767, p1768, p1769, p1770,
      hval, htl⟩ := hat
  obtain ⟨hr1, hr2⟩ := hring rfl
  obtain ⟨h1061, h1062, h1072, h1663, h2535, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, h7506⟩ := id hst
  simp only [sB_regs4] at h1061 h1062 h1072 h1663 h2535 h7506
  sB_regs at hlane h1744 h193 h1765 hval htl hr1 hr2
  have h1' := h1
  sB_cnorm at h1'
  apply Exists.intro; refine ⟨?_, ?_⟩
  · dsimp only [Paths1.path_entry_388]
    sB_run2 [hlane, h1744, h193, h1765, hval, htl, hr1, hr2, h1061, h1062, h1072, h1663, h2535,
        h7506, h1']
      [h1']
  · clear h1 h1'
    refine ⟨startRegs_over hst, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals sB_post [hlane, h1744, h193, h1765, hval, htl, hr1, hr2, h1061, h1062, h1072, h1663,
        h2535, h7506]


private theorem sB_pre_second_h {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .second, v, 0⟩ ⟨1786, regs, cf, 0, [], none⟩)
    (h1 : ¬scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true) :
    ∃ r1, execPath Assumptions.all L g (Paths1.path_entry_388 ++ Paths1.path_entry_389)
      ⟨1786 + 1, toRegsOver [(7189, w32 x)] regs, cf, 0, [], none⟩ =
      some ⟨1794, r1, cf, 0, [],
          none⟩ ∧ sB_At1794 p L g w (i32 0) (mul32 x (headsW p)) x (partialAt L g v.sc 5) v.sc.tl
              v.slot v.par r1 cf := by
  obtain ⟨-, -, -, -, hst, ⟨hlane, h1744, h193⟩, hring, h1765, p1766, p1767, p1768, p1769, p1770,
      hval, htl⟩ := hat
  obtain ⟨hr1, hr2⟩ := hring rfl
  obtain ⟨h1061, h1062, h1072, h1663, h2535, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, h7506⟩ := id hst
  simp only [sB_regs4] at h1061 h1062 h1072 h1663 h2535 h7506
  sB_regs at hlane h1744 h193 h1765 hval htl hr1 hr2
  have h1' := h1
  sB_cnorm at h1'
  apply Exists.intro; refine ⟨?_, ?_⟩
  · apply sB_exec_app
    · dsimp only [Paths1.path_entry_388]
      sB_run2 [hlane, h1744, h193, h1765, hval, htl, hr1, hr2, h1061, h1062, h1072, h1663, h2535,
          h7506, h1']
        [h1']
    · dsimp only [Paths1.path_entry_389]
      sB_run2 [hlane, h1744, h193, h1765, hval, htl, hr1, hr2, h1061, h1062, h1072, h1663, h2535,
          h7506, h1']
        [h1']
  · clear h1 h1'
    refine ⟨startRegs_over hst, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals sB_post [hlane, h1744, h193, h1765, hval, htl, hr1, hr2, h1061, h1062, h1072, h1663,
        h2535, h7506]


private theorem sB_pre_loop2_x {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .loop2, v, 0⟩ ⟨1843, regs, cf, 0, [], none⟩)
    (h1 : ¬scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = true) :
    ∃ r1, execPath Assumptions.all L g (Paths1.path_entry_402 ++ Paths1.path_entry_403)
      ⟨1843 + 1, toRegsOver [(7189, w32 x)] regs, cf, 0, [], none⟩ =
      some ⟨1848, r1, cf, 0, [],
          none⟩ ∧ sB_At1848 p L g w (min32 (addi v.sc.grp 31) (paramW p.batch)) (mad32 x (headsW
              p) v.sc.acc) x (partialAt L g v.sc 5) v.sc.tl v.slot v.par r1 cf := by
  obtain ⟨-, -, -, -, hst, ⟨hlane, h1744, h1765, h1791, h1799, h1793, h1789⟩, hring, p1823, p1824,
      p1825, p1826, p1827, hval, htl⟩ := hat
  obtain ⟨hr1, hr2⟩ := hring rfl
  obtain ⟨h1061, h1062, h1072, h1663, h2535, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, h7506⟩ := id hst
  simp only [sB_regs4] at h1061 h1062 h1072 h1663 h2535 h7506
  sB_regs at hlane h1744 h1765 h1791 h1799 h1793 h1789 hval htl hr1 hr2
  sB_normr at h1789 h1799 h1791 h1793
  have h1' := h1
  sB_cnorm at h1'
  apply Exists.intro; refine ⟨?_, ?_⟩
  · apply sB_exec_app
    · dsimp only [Paths1.path_entry_402]
      sB_run2 [hlane, h1744, h1765, h1791, h1799, h1793, h1789, hval, htl, hr1, hr2, h1061, h1062,
          h1072, h1663, h2535, h7506, h1']
        [h1']
    · dsimp only [Paths1.path_entry_403]
      sB_run2 [hlane, h1744, h1765, h1791, h1799, h1793, h1789, hval, htl, hr1, hr2, h1061, h1062,
          h1072, h1663, h2535, h7506, h1']
        [h1']
  · clear h1 h1'
    refine ⟨startRegs_over hst, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals sB_post [hlane, h1744, h1765, h1791, h1799, h1793, h1789, hval, htl, hr1, hr2,
        h1061, h1062, h1072, h1663, h2535, h7506]


private theorem sB_pre_loop2_h {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .loop2, v, 0⟩ ⟨1843, regs, cf, 0, [], none⟩)
    (h1 : scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = true) :
    ∃ r1, execPath Assumptions.all L g (Paths1.path_entry_402 ++ Paths1.path_entry_403)
      ⟨1843 + 1, toRegsOver [(7189, w32 x)] regs, cf, 0, [], none⟩ =
      some ⟨1794, r1, cf, 0, [],
          none⟩ ∧ sB_At1794 p L g w (min32 (addi v.sc.grp 31) (paramW p.batch)) (mad32 x (headsW
              p) v.sc.acc) x (partialAt L g v.sc 5) v.sc.tl v.slot v.par r1 cf := by
  obtain ⟨-, -, -, -, hst, ⟨hlane, h1744, h1765, h1791, h1799, h1793, h1789⟩, hring, p1823, p1824,
      p1825, p1826, p1827, hval, htl⟩ := hat
  obtain ⟨hr1, hr2⟩ := hring rfl
  obtain ⟨h1061, h1062, h1072, h1663, h2535, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, h7506⟩ := id hst
  simp only [sB_regs4] at h1061 h1062 h1072 h1663 h2535 h7506
  sB_regs at hlane h1744 h1765 h1791 h1799 h1793 h1789 hval htl hr1 hr2
  sB_normr at h1789 h1799 h1791 h1793
  have h1' := h1
  sB_cnorm at h1'
  apply Exists.intro; refine ⟨?_, ?_⟩
  · apply sB_exec_app
    · dsimp only [Paths1.path_entry_402]
      sB_run2 [hlane, h1744, h1765, h1791, h1799, h1793, h1789, hval, htl, hr1, hr2, h1061, h1062,
          h1072, h1663, h2535, h7506, h1']
        [h1']
    · dsimp only [Paths1.path_entry_403]
      sB_run2 [hlane, h1744, h1765, h1791, h1799, h1793, h1789, hval, htl, hr1, hr2, h1061, h1062,
          h1072, h1663, h2535, h7506, h1']
        [h1']
  · clear h1 h1'
    refine ⟨startRegs_over hst, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals sB_post [hlane, h1744, h1765, h1791, h1799, h1793, h1789, hval, htl, hr1, hr2,
        h1061, h1062, h1072, h1663, h2535, h7506]


private theorem sB_tot_first_xd {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .first, v, 0⟩ ⟨226, regs, cf, 0, [], none⟩)
    (_hle : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (h1 : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true)
    (h2 : scmp .ge .s (i32 0) (BitVec.ofNat 64 p.batch) = true) :
    ∃ path, checkCodeTable kernel path ∧
      Lands (code p L g w) path (afterTotal p L g .first ⟨.total .first, v, 0⟩ x)
        ⟨226 + 1, toRegsOver [(7164, w32 x)] regs, cf, 0, [], none⟩ := by
  sB_D [h1, h2]
  obtain ⟨r1, hx1, hA⟩ := sB_pre_first_x hat h1
  exact sB_comp Paths1.path_entry_57_ok hx1
    (sB_seg_xd_e hA h2)


private theorem sB_tot_first_xv {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .first, v, 0⟩ ⟨226, regs, cf, 0, [], none⟩)
    (_hle : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (h1 : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true)
    (h2 : ¬scmp .ge .s (i32 0) (BitVec.ofNat 64 p.batch) = true) :
    ∃ path, checkCodeTable kernel path ∧
      Lands (code p L g w) path (afterTotal p L g .first ⟨.total .first, v, 0⟩ x)
        ⟨226 + 1, toRegsOver [(7164, w32 x)] regs, cf, 0, [], none⟩ := by
  sB_D [h1, h2]
  obtain ⟨r1, hx1, hA⟩ := sB_pre_first_x hat h1
  exact sB_comp Paths1.path_entry_57_ok hx1
    (sB_seg_xv_e hA h2)


private theorem sB_tot_first_hxd {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .first, v, 0⟩ ⟨226, regs, cf, 0, [], none⟩)
    (hle : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (h1 : ¬scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true)
    (h2 : scmp .ge .s (addi (i32 0) 31) (BitVec.ofNat 64 p.batch) = true)
    (h3 : scmp .ge .s (min32 (addi (i32 0) 31) (BitVec.ofNat 64 p.batch)) (BitVec.ofNat 64
        p.batch) = true) :
    ∃ path, checkCodeTable kernel path ∧
      Lands (code p L g w) path (afterTotal p L g .first ⟨.total .first, v, 0⟩ x)
        ⟨226 + 1, toRegsOver [(7164, w32 x)] regs, cf, 0, [], none⟩ := by
  sB_D [h1, h2, h3]
  obtain ⟨r1, hx1, hA⟩ := sB_pre_first_h hat h1
  obtain ⟨r2, hx2, hB⟩ := sB_seg_hx_e hA hle h2
  exact sB_comp (Step.checkCodeTable_append Paths1.path_entry_57_ok Paths1.path_entry_58_ok) hx1
    (sB_comp (Step.checkCodeTable_append Paths1.path_entry_59_ok Paths1.path_entry_72_ok) hx2
        (sB_seg_xd_e hB h3))


private theorem sB_tot_first_hxv {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .first, v, 0⟩ ⟨226, regs, cf, 0, [], none⟩)
    (hle : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (h1 : ¬scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true)
    (h2 : scmp .ge .s (addi (i32 0) 31) (BitVec.ofNat 64 p.batch) = true)
    (h3 : ¬scmp .ge .s (min32 (addi (i32 0) 31) (BitVec.ofNat 64 p.batch)) (BitVec.ofNat 64
        p.batch) = true) :
    ∃ path, checkCodeTable kernel path ∧
      Lands (code p L g w) path (afterTotal p L g .first ⟨.total .first, v, 0⟩ x)
        ⟨226 + 1, toRegsOver [(7164, w32 x)] regs, cf, 0, [], none⟩ := by
  sB_D [h1, h2, h3]
  obtain ⟨r1, hx1, hA⟩ := sB_pre_first_h hat h1
  obtain ⟨r2, hx2, hB⟩ := sB_seg_hx_e hA hle h2
  exact sB_comp (Step.checkCodeTable_append Paths1.path_entry_57_ok Paths1.path_entry_58_ok) hx1
    (sB_comp (Step.checkCodeTable_append Paths1.path_entry_59_ok Paths1.path_entry_72_ok) hx2
        (sB_seg_xv_e hB h3))


private theorem sB_tot_first_hd {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .first, v, 0⟩ ⟨226, regs, cf, 0, [], none⟩)
    (_hle : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (h1 : ¬scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true)
    (h2 : ¬scmp .ge .s (addi (i32 0) 31) (BitVec.ofNat 64 p.batch) = true)
    (h3 : scmp .gt .s (reqOf L g (i32 0)) (BitVec.ofNat 64 p.batch) = true) :
    ∃ path, checkCodeTable kernel path ∧
      Lands (code p L g w) path (afterTotal p L g .first ⟨.total .first, v, 0⟩ x)
        ⟨226 + 1, toRegsOver [(7164, w32 x)] regs, cf, 0, [], none⟩ := by
  sB_D [h1, h2, h3]
  obtain ⟨r1, hx1, hA⟩ := sB_pre_first_h hat h1
  exact sB_comp (Step.checkCodeTable_append Paths1.path_entry_57_ok Paths1.path_entry_58_ok) hx1
    (sB_seg_hd_e hA h2 h3 rfl)


private theorem sB_tot_first_hw {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .first, v, 0⟩ ⟨226, regs, cf, 0, [], none⟩)
    (_hle : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (h1 : ¬scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true)
    (h2 : ¬scmp .ge .s (addi (i32 0) 31) (BitVec.ofNat 64 p.batch) = true)
    (h3 : ¬scmp .gt .s (reqOf L g (i32 0)) (BitVec.ofNat 64 p.batch) = true) :
    ∃ path, checkCodeTable kernel path ∧
      Lands (code p L g w) path (afterTotal p L g .first ⟨.total .first, v, 0⟩ x)
        ⟨226 + 1, toRegsOver [(7164, w32 x)] regs, cf, 0, [], none⟩ := by
  sB_D [h1, h2, h3]
  obtain ⟨r1, hx1, hA⟩ := sB_pre_first_h hat h1
  exact sB_comp (Step.checkCodeTable_append Paths1.path_entry_57_ok Paths1.path_entry_58_ok) hx1
    (sB_seg_hw_e hA h2 h3)


private theorem sB_tot_loop_xd {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .loop, v, 0⟩ ⟨283, regs, cf, 0, [], none⟩)
    (_hle : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (h1 : ¬scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = true)
    (h2 : scmp .ge .s (min32 (addi v.sc.grp 31) (BitVec.ofNat 64 p.batch)) (BitVec.ofNat 64
        p.batch) = true) :
    ∃ path, checkCodeTable kernel path ∧
      Lands (code p L g w) path (afterTotal p L g .loop ⟨.total .loop, v, 0⟩ x)
        ⟨283 + 1, toRegsOver [(7164, w32 x)] regs, cf, 0, [], none⟩ := by
  sB_D [h1, h2]
  obtain ⟨r1, hx1, hA⟩ := sB_pre_loop_x hat h1
  exact sB_comp (Step.checkCodeTable_append Paths1.path_entry_71_ok Paths1.path_entry_72_ok) hx1
    (sB_seg_xd_e hA h2)


private theorem sB_tot_loop_xv {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .loop, v, 0⟩ ⟨283, regs, cf, 0, [], none⟩)
    (_hle : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (h1 : ¬scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = true)
    (h2 : ¬scmp .ge .s (min32 (addi v.sc.grp 31) (BitVec.ofNat 64 p.batch)) (BitVec.ofNat 64
        p.batch) = true) :
    ∃ path, checkCodeTable kernel path ∧
      Lands (code p L g w) path (afterTotal p L g .loop ⟨.total .loop, v, 0⟩ x)
        ⟨283 + 1, toRegsOver [(7164, w32 x)] regs, cf, 0, [], none⟩ := by
  sB_D [h1, h2]
  obtain ⟨r1, hx1, hA⟩ := sB_pre_loop_x hat h1
  exact sB_comp (Step.checkCodeTable_append Paths1.path_entry_71_ok Paths1.path_entry_72_ok) hx1
    (sB_seg_xv_e hA h2)


private theorem sB_tot_loop_hxd {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .loop, v, 0⟩ ⟨283, regs, cf, 0, [], none⟩)
    (hle : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (h1 : scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = true)
    (h2 : scmp .ge .s (addi (min32 (addi v.sc.grp 31) (BitVec.ofNat 64 p.batch)) 31) (BitVec.ofNat
        64 p.batch) = true)
    (h3 : scmp .ge .s (min32 (addi (min32 (addi v.sc.grp 31) (BitVec.ofNat 64 p.batch)) 31)
        (BitVec.ofNat 64 p.batch)) (BitVec.ofNat 64 p.batch) = true) :
    ∃ path, checkCodeTable kernel path ∧
      Lands (code p L g w) path (afterTotal p L g .loop ⟨.total .loop, v, 0⟩ x)
        ⟨283 + 1, toRegsOver [(7164, w32 x)] regs, cf, 0, [], none⟩ := by
  sB_D [h1, h2, h3]
  obtain ⟨r1, hx1, hA⟩ := sB_pre_loop_h hat h1
  obtain ⟨r2, hx2, hB⟩ := sB_seg_hx_e hA hle h2
  exact sB_comp (Step.checkCodeTable_append Paths1.path_entry_71_ok Paths1.path_entry_72_ok) hx1
    (sB_comp (Step.checkCodeTable_append Paths1.path_entry_59_ok Paths1.path_entry_72_ok) hx2
        (sB_seg_xd_e hB h3))


private theorem sB_tot_loop_hxv {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .loop, v, 0⟩ ⟨283, regs, cf, 0, [], none⟩)
    (hle : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (h1 : scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = true)
    (h2 : scmp .ge .s (addi (min32 (addi v.sc.grp 31) (BitVec.ofNat 64 p.batch)) 31) (BitVec.ofNat
        64 p.batch) = true)
    (h3 : ¬scmp .ge .s (min32 (addi (min32 (addi v.sc.grp 31) (BitVec.ofNat 64 p.batch)) 31)
        (BitVec.ofNat 64 p.batch)) (BitVec.ofNat 64 p.batch) = true) :
    ∃ path, checkCodeTable kernel path ∧
      Lands (code p L g w) path (afterTotal p L g .loop ⟨.total .loop, v, 0⟩ x)
        ⟨283 + 1, toRegsOver [(7164, w32 x)] regs, cf, 0, [], none⟩ := by
  sB_D [h1, h2, h3]
  obtain ⟨r1, hx1, hA⟩ := sB_pre_loop_h hat h1
  obtain ⟨r2, hx2, hB⟩ := sB_seg_hx_e hA hle h2
  exact sB_comp (Step.checkCodeTable_append Paths1.path_entry_71_ok Paths1.path_entry_72_ok) hx1
    (sB_comp (Step.checkCodeTable_append Paths1.path_entry_59_ok Paths1.path_entry_72_ok) hx2
        (sB_seg_xv_e hB h3))


private theorem sB_tot_loop_hd {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .loop, v, 0⟩ ⟨283, regs, cf, 0, [], none⟩)
    (_hle : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (h1 : scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = true)
    (h2 : ¬scmp .ge .s (addi (min32 (addi v.sc.grp 31) (BitVec.ofNat 64 p.batch)) 31)
        (BitVec.ofNat 64 p.batch) = true)
    (h3 : scmp .gt .s (reqOf L g (min32 (addi v.sc.grp 31) (BitVec.ofNat 64 p.batch)))
        (BitVec.ofNat 64 p.batch) = true) :
    ∃ path, checkCodeTable kernel path ∧
      Lands (code p L g w) path (afterTotal p L g .loop ⟨.total .loop, v, 0⟩ x)
        ⟨283 + 1, toRegsOver [(7164, w32 x)] regs, cf, 0, [], none⟩ := by
  sB_D [h1, h2, h3]
  obtain ⟨r1, hx1, hA⟩ := sB_pre_loop_h hat h1
  exact sB_comp (Step.checkCodeTable_append Paths1.path_entry_71_ok Paths1.path_entry_72_ok) hx1
    (sB_seg_hd_e hA h2 h3 rfl)


private theorem sB_tot_loop_hw {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .loop, v, 0⟩ ⟨283, regs, cf, 0, [], none⟩)
    (_hle : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (h1 : scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = true)
    (h2 : ¬scmp .ge .s (addi (min32 (addi v.sc.grp 31) (BitVec.ofNat 64 p.batch)) 31)
        (BitVec.ofNat 64 p.batch) = true)
    (h3 : ¬scmp .gt .s (reqOf L g (min32 (addi v.sc.grp 31) (BitVec.ofNat 64 p.batch)))
        (BitVec.ofNat 64 p.batch) = true) :
    ∃ path, checkCodeTable kernel path ∧
      Lands (code p L g w) path (afterTotal p L g .loop ⟨.total .loop, v, 0⟩ x)
        ⟨283 + 1, toRegsOver [(7164, w32 x)] regs, cf, 0, [], none⟩ := by
  sB_D [h1, h2, h3]
  obtain ⟨r1, hx1, hA⟩ := sB_pre_loop_h hat h1
  exact sB_comp (Step.checkCodeTable_append Paths1.path_entry_71_ok Paths1.path_entry_72_ok) hx1
    (sB_seg_hw_e hA h2 h3)


private theorem sB_tot_second_xd {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .second, v, 0⟩ ⟨1786, regs, cf, 0, [], none⟩)
    (_hle : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (h1 : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true)
    (h2 : scmp .ge .s (i32 0) (paramW p.batch) = true) :
    ∃ path, checkCodeTable kernel path ∧
      Lands (code p L g w) path (afterTotal p L g .second ⟨.total .second, v, 0⟩ x)
        ⟨1786 + 1, toRegsOver [(7189, w32 x)] regs, cf, 0, [], none⟩ := by
  sB_D [h1, h2]
  obtain ⟨r1, hx1, hA⟩ := sB_pre_second_x hat h1
  exact sB_comp Paths1.path_entry_388_ok hx1
    (sB_seg_xd_l hA h2)


private theorem sB_tot_second_xv {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .second, v, 0⟩ ⟨1786, regs, cf, 0, [], none⟩)
    (_hle : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (h1 : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true)
    (h2 : ¬scmp .ge .s (i32 0) (paramW p.batch) = true) :
    ∃ path, checkCodeTable kernel path ∧
      Lands (code p L g w) path (afterTotal p L g .second ⟨.total .second, v, 0⟩ x)
        ⟨1786 + 1, toRegsOver [(7189, w32 x)] regs, cf, 0, [], none⟩ := by
  sB_D [h1, h2]
  obtain ⟨r1, hx1, hA⟩ := sB_pre_second_x hat h1
  exact sB_comp Paths1.path_entry_388_ok hx1
    (sB_seg_xv_l hA h2 rfl)


private theorem sB_tot_second_hxd {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .second, v, 0⟩ ⟨1786, regs, cf, 0, [], none⟩)
    (hle : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (h1 : ¬scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true)
    (h2 : scmp .ge .s (addi (i32 0) 31) (paramW p.batch) = true)
    (h3 : scmp .ge .s (min32 (addi (i32 0) 31) (paramW p.batch)) (paramW p.batch) = true) :
    ∃ path, checkCodeTable kernel path ∧
      Lands (code p L g w) path (afterTotal p L g .second ⟨.total .second, v, 0⟩ x)
        ⟨1786 + 1, toRegsOver [(7189, w32 x)] regs, cf, 0, [], none⟩ := by
  sB_D [h1, h2, h3]
  obtain ⟨r1, hx1, hA⟩ := sB_pre_second_h hat h1
  obtain ⟨r2, hx2, hB⟩ := sB_seg_hx_l hA hle h2
  exact sB_comp (Step.checkCodeTable_append Paths1.path_entry_388_ok Paths1.path_entry_389_ok) hx1
    (sB_comp (Step.checkCodeTable_append Paths1.path_entry_390_ok Paths1.path_entry_403_ok) hx2
        (sB_seg_xd_l hB h3))


private theorem sB_tot_second_hxv {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .second, v, 0⟩ ⟨1786, regs, cf, 0, [], none⟩)
    (hle : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (h1 : ¬scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true)
    (h2 : scmp .ge .s (addi (i32 0) 31) (paramW p.batch) = true)
    (h3 : ¬scmp .ge .s (min32 (addi (i32 0) 31) (paramW p.batch)) (paramW p.batch) = true) :
    ∃ path, checkCodeTable kernel path ∧
      Lands (code p L g w) path (afterTotal p L g .second ⟨.total .second, v, 0⟩ x)
        ⟨1786 + 1, toRegsOver [(7189, w32 x)] regs, cf, 0, [], none⟩ := by
  sB_D [h1, h2, h3]
  obtain ⟨r1, hx1, hA⟩ := sB_pre_second_h hat h1
  obtain ⟨r2, hx2, hB⟩ := sB_seg_hx_l hA hle h2
  exact sB_comp (Step.checkCodeTable_append Paths1.path_entry_388_ok Paths1.path_entry_389_ok) hx1
    (sB_comp (Step.checkCodeTable_append Paths1.path_entry_390_ok Paths1.path_entry_403_ok) hx2
        (sB_seg_xv_l hB h3 rfl))


private theorem sB_tot_second_hd {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .second, v, 0⟩ ⟨1786, regs, cf, 0, [], none⟩)
    (_hle : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (h1 : ¬scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true)
    (h2 : ¬scmp .ge .s (addi (i32 0) 31) (paramW p.batch) = true)
    (h3 : scmp .gt .s (reqOf L g (i32 0)) (paramW p.batch) = true) :
    ∃ path, checkCodeTable kernel path ∧
      Lands (code p L g w) path (afterTotal p L g .second ⟨.total .second, v, 0⟩ x)
        ⟨1786 + 1, toRegsOver [(7189, w32 x)] regs, cf, 0, [], none⟩ := by
  sB_D [h1, h2, h3]
  obtain ⟨r1, hx1, hA⟩ := sB_pre_second_h hat h1
  exact sB_comp (Step.checkCodeTable_append Paths1.path_entry_388_ok Paths1.path_entry_389_ok) hx1
    (sB_seg_hd_l hA h2 h3 rfl)


private theorem sB_tot_second_hw {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .second, v, 0⟩ ⟨1786, regs, cf, 0, [], none⟩)
    (_hle : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (h1 : ¬scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true)
    (h2 : ¬scmp .ge .s (addi (i32 0) 31) (paramW p.batch) = true)
    (h3 : ¬scmp .gt .s (reqOf L g (i32 0)) (paramW p.batch) = true) :
    ∃ path, checkCodeTable kernel path ∧
      Lands (code p L g w) path (afterTotal p L g .second ⟨.total .second, v, 0⟩ x)
        ⟨1786 + 1, toRegsOver [(7189, w32 x)] regs, cf, 0, [], none⟩ := by
  sB_D [h1, h2, h3]
  obtain ⟨r1, hx1, hA⟩ := sB_pre_second_h hat h1
  exact sB_comp (Step.checkCodeTable_append Paths1.path_entry_388_ok Paths1.path_entry_389_ok) hx1
    (sB_seg_hw_l hA h2 h3)


private theorem sB_tot_loop2_xd {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .loop2, v, 0⟩ ⟨1843, regs, cf, 0, [], none⟩)
    (_hle : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (h1 : ¬scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = true)
    (h2 : scmp .ge .s (min32 (addi v.sc.grp 31) (paramW p.batch)) (paramW p.batch) = true) :
    ∃ path, checkCodeTable kernel path ∧
      Lands (code p L g w) path (afterTotal p L g .loop2 ⟨.total .loop2, v, 0⟩ x)
        ⟨1843 + 1, toRegsOver [(7189, w32 x)] regs, cf, 0, [], none⟩ := by
  sB_D [h1, h2]
  obtain ⟨r1, hx1, hA⟩ := sB_pre_loop2_x hat h1
  exact sB_comp (Step.checkCodeTable_append Paths1.path_entry_402_ok Paths1.path_entry_403_ok) hx1
    (sB_seg_xd_l hA h2)


private theorem sB_tot_loop2_xv {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .loop2, v, 0⟩ ⟨1843, regs, cf, 0, [], none⟩)
    (_hle : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (h1 : ¬scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = true)
    (h2 : ¬scmp .ge .s (min32 (addi v.sc.grp 31) (paramW p.batch)) (paramW p.batch) = true) :
    ∃ path, checkCodeTable kernel path ∧
      Lands (code p L g w) path (afterTotal p L g .loop2 ⟨.total .loop2, v, 0⟩ x)
        ⟨1843 + 1, toRegsOver [(7189, w32 x)] regs, cf, 0, [], none⟩ := by
  sB_D [h1, h2]
  obtain ⟨r1, hx1, hA⟩ := sB_pre_loop2_x hat h1
  exact sB_comp (Step.checkCodeTable_append Paths1.path_entry_402_ok Paths1.path_entry_403_ok) hx1
    (sB_seg_xv_l hA h2 rfl)


private theorem sB_tot_loop2_hxd {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .loop2, v, 0⟩ ⟨1843, regs, cf, 0, [], none⟩)
    (hle : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (h1 : scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = true)
    (h2 : scmp .ge .s (addi (min32 (addi v.sc.grp 31) (paramW p.batch)) 31) (paramW p.batch) = true)
    (h3 : scmp .ge .s (min32 (addi (min32 (addi v.sc.grp 31) (paramW p.batch)) 31) (paramW
        p.batch)) (paramW p.batch) = true) :
    ∃ path, checkCodeTable kernel path ∧
      Lands (code p L g w) path (afterTotal p L g .loop2 ⟨.total .loop2, v, 0⟩ x)
        ⟨1843 + 1, toRegsOver [(7189, w32 x)] regs, cf, 0, [], none⟩ := by
  sB_D [h1, h2, h3]
  obtain ⟨r1, hx1, hA⟩ := sB_pre_loop2_h hat h1
  obtain ⟨r2, hx2, hB⟩ := sB_seg_hx_l hA hle h2
  exact sB_comp (Step.checkCodeTable_append Paths1.path_entry_402_ok Paths1.path_entry_403_ok) hx1
    (sB_comp (Step.checkCodeTable_append Paths1.path_entry_390_ok Paths1.path_entry_403_ok) hx2
        (sB_seg_xd_l hB h3))


private theorem sB_tot_loop2_hxv {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .loop2, v, 0⟩ ⟨1843, regs, cf, 0, [], none⟩)
    (hle : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (h1 : scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = true)
    (h2 : scmp .ge .s (addi (min32 (addi v.sc.grp 31) (paramW p.batch)) 31) (paramW p.batch) = true)
    (h3 : ¬scmp .ge .s (min32 (addi (min32 (addi v.sc.grp 31) (paramW p.batch)) 31) (paramW
        p.batch)) (paramW p.batch) = true) :
    ∃ path, checkCodeTable kernel path ∧
      Lands (code p L g w) path (afterTotal p L g .loop2 ⟨.total .loop2, v, 0⟩ x)
        ⟨1843 + 1, toRegsOver [(7189, w32 x)] regs, cf, 0, [], none⟩ := by
  sB_D [h1, h2, h3]
  obtain ⟨r1, hx1, hA⟩ := sB_pre_loop2_h hat h1
  obtain ⟨r2, hx2, hB⟩ := sB_seg_hx_l hA hle h2
  exact sB_comp (Step.checkCodeTable_append Paths1.path_entry_402_ok Paths1.path_entry_403_ok) hx1
    (sB_comp (Step.checkCodeTable_append Paths1.path_entry_390_ok Paths1.path_entry_403_ok) hx2
        (sB_seg_xv_l hB h3 rfl))


private theorem sB_tot_loop2_hd {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .loop2, v, 0⟩ ⟨1843, regs, cf, 0, [], none⟩)
    (_hle : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (h1 : scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = true)
    (h2 : ¬scmp .ge .s (addi (min32 (addi v.sc.grp 31) (paramW p.batch)) 31) (paramW p.batch) =
        true)
    (h3 : scmp .gt .s (reqOf L g (min32 (addi v.sc.grp 31) (paramW p.batch))) (paramW p.batch) =
        true) :
    ∃ path, checkCodeTable kernel path ∧
      Lands (code p L g w) path (afterTotal p L g .loop2 ⟨.total .loop2, v, 0⟩ x)
        ⟨1843 + 1, toRegsOver [(7189, w32 x)] regs, cf, 0, [], none⟩ := by
  sB_D [h1, h2, h3]
  obtain ⟨r1, hx1, hA⟩ := sB_pre_loop2_h hat h1
  exact sB_comp (Step.checkCodeTable_append Paths1.path_entry_402_ok Paths1.path_entry_403_ok) hx1
    (sB_seg_hd_l hA h2 h3 rfl)


private theorem sB_tot_loop2_hw {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .loop2, v, 0⟩ ⟨1843, regs, cf, 0, [], none⟩)
    (_hle : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (h1 : scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = true)
    (h2 : ¬scmp .ge .s (addi (min32 (addi v.sc.grp 31) (paramW p.batch)) 31) (paramW p.batch) =
        true)
    (h3 : ¬scmp .gt .s (reqOf L g (min32 (addi v.sc.grp 31) (paramW p.batch))) (paramW p.batch) =
        true) :
    ∃ path, checkCodeTable kernel path ∧
      Lands (code p L g w) path (afterTotal p L g .loop2 ⟨.total .loop2, v, 0⟩ x)
        ⟨1843 + 1, toRegsOver [(7189, w32 x)] regs, cf, 0, [], none⟩ := by
  sB_D [h1, h2, h3]
  obtain ⟨r1, hx1, hA⟩ := sB_pre_loop2_h hat h1
  exact sB_comp (Step.checkCodeTable_append Paths1.path_entry_402_ok Paths1.path_entry_403_ok) hx1
    (sB_seg_hw_l hA h2 h3)


private theorem sB_total_first {p : Params} {L : Launch} {m : Mem0} {g w : Nat}
    (hp : Pre p L m) (hg : g < L.threads) {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.total .first, v, k⟩ := by
  have hc : kernel.code[226]? = some ⟨none, .warp ⟨.shfl .idx, some (.int .b 32),
      [some 7164], [.reg 7163, .imm ((31 : Nat) : Int), .imm ((31 : Nat) : Int)],
      some (.imm (-1))⟩⟩ :=
    Shard1.code_shfl_9
  have hn : ∀ (a : Value) (bb cc : Nat) (recv : Value) (ok : Bool),
      (code p L g w).next ⟨.total .first, v, k⟩ ⟨226, .shfl .idx a bb cc recv ok⟩ =
      word32 recv (afterTotal p L g .first ⟨.total .first, v, k⟩) := by
    intros; rfl
  refine sB_shfl_site hp (val := partialAt L g v.sc 5) rfl (by simp [Site.midOk]) hc
    (by decide) (by decide) ?_ hn ?_
  · intro t hat
    obtain ⟨-, -, -, -, -, ⟨-, -⟩, -, -, hval, -, -⟩ := hat
    sB_regs at hval; exact hval
  · intro t x hat hk0 hsub hacc
    have hle := sB_cta_succ_le hp hg
    subst hk0
    rcases t with ⟨tpc, regs, cf, sub, acc, fault⟩
    obtain ⟨hpc, hflt, -⟩ := id hat
    simp only at hpc hflt hsub hacc
    have hpc : tpc = 226 := hpc
    subst hpc hflt hsub hacc
    by_cases h1 : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true
    · by_cases h2 : scmp .ge .s (i32 0) (BitVec.ofNat 64 p.batch) = true
      · exact sB_tot_first_xd hat hle h1 h2
      · exact sB_tot_first_xv hat hle h1 h2
    · by_cases h2 : scmp .ge .s (addi (i32 0) 31) (BitVec.ofNat 64 p.batch) = true
      · by_cases h3 : scmp .ge .s (min32 (addi (i32 0) 31) (BitVec.ofNat 64 p.batch))
          (BitVec.ofNat 64 p.batch) = true
        · exact sB_tot_first_hxd hat hle h1 h2 h3
        · exact sB_tot_first_hxv hat hle h1 h2 h3
      · by_cases h3 : scmp .gt .s (reqOf L g (i32 0)) (BitVec.ofNat 64 p.batch) = true
        · exact sB_tot_first_hd hat hle h1 h2 h3
        · exact sB_tot_first_hw hat hle h1 h2 h3


private theorem sB_total_loop {p : Params} {L : Launch} {m : Mem0} {g w : Nat}
    (hp : Pre p L m) (hg : g < L.threads) {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.total .loop, v, k⟩ := by
  have hc : kernel.code[283]? = some ⟨none, .warp ⟨.shfl .idx, some (.int .b 32),
      [some 7164], [.reg 7163, .imm ((31 : Nat) : Int), .imm ((31 : Nat) : Int)],
      some (.imm (-1))⟩⟩ :=
    Shard1.code_shfl_16
  have hn : ∀ (a : Value) (bb cc : Nat) (recv : Value) (ok : Bool),
      (code p L g w).next ⟨.total .loop, v, k⟩ ⟨283, .shfl .idx a bb cc recv ok⟩ =
      word32 recv (afterTotal p L g .loop ⟨.total .loop, v, k⟩) := by
    intros; rfl
  refine sB_shfl_site hp (val := partialAt L g v.sc 5) rfl (by simp [Site.midOk]) hc
    (by decide) (by decide) ?_ hn ?_
  · intro t hat
    obtain ⟨-, -, -, -, -, ⟨-, -, -, -, -, -, -, -⟩, -, -, -, -, -, -, hval, -⟩ := hat
    sB_regs at hval; exact hval
  · intro t x hat hk0 hsub hacc
    have hle := sB_cta_succ_le hp hg
    subst hk0
    rcases t with ⟨tpc, regs, cf, sub, acc, fault⟩
    obtain ⟨hpc, hflt, -⟩ := id hat
    simp only at hpc hflt hsub hacc
    have hpc : tpc = 283 := hpc
    subst hpc hflt hsub hacc
    by_cases h1 : scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = true
    · by_cases h2 : scmp .ge .s (addi (min32 (addi v.sc.grp 31) (BitVec.ofNat 64 p.batch)) 31)
        (BitVec.ofNat 64 p.batch) = true
      · by_cases h3 : scmp .ge .s (min32 (addi (min32 (addi v.sc.grp 31) (BitVec.ofNat 64
          p.batch)) 31) (BitVec.ofNat 64 p.batch)) (BitVec.ofNat 64 p.batch) = true
        · exact sB_tot_loop_hxd hat hle h1 h2 h3
        · exact sB_tot_loop_hxv hat hle h1 h2 h3
      · by_cases h3 : scmp .gt .s (reqOf L g (min32 (addi v.sc.grp 31) (BitVec.ofNat 64 p.batch)))
          (BitVec.ofNat 64 p.batch) = true
        · exact sB_tot_loop_hd hat hle h1 h2 h3
        · exact sB_tot_loop_hw hat hle h1 h2 h3
    · by_cases h2 : scmp .ge .s (min32 (addi v.sc.grp 31) (BitVec.ofNat 64 p.batch)) (BitVec.ofNat
        64 p.batch) = true
      · exact sB_tot_loop_xd hat hle h1 h2
      · exact sB_tot_loop_xv hat hle h1 h2


private theorem sB_total_second {p : Params} {L : Launch} {m : Mem0} {g w : Nat}
    (hp : Pre p L m) (hg : g < L.threads) {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.total .second, v, k⟩ := by
  have hc : kernel.code[1786]? = some ⟨none, .warp ⟨.shfl .idx, some (.int .b 32),
      [some 7189], [.reg 7188, .imm ((31 : Nat) : Int), .imm ((31 : Nat) : Int)],
      some (.imm (-1))⟩⟩ :=
    Shard1.code_shfl_217
  have hn : ∀ (a : Value) (bb cc : Nat) (recv : Value) (ok : Bool),
      (code p L g w).next ⟨.total .second, v, k⟩ ⟨1786, .shfl .idx a bb cc recv ok⟩ =
      word32 recv (afterTotal p L g .second ⟨.total .second, v, k⟩) := by
    intros; rfl
  refine sB_shfl_site hp (val := partialAt L g v.sc 5) rfl (by simp [Site.midOk]) hc
    (by decide) (by decide) ?_ hn ?_
  · intro t hat
    obtain ⟨-, -, -, -, -, ⟨-, -, -⟩, -, -, -, -, -, -, -, hval, -⟩ := hat
    sB_regs at hval; exact hval
  · intro t x hat hk0 hsub hacc
    have hle := sB_cta_succ_le hp hg
    subst hk0
    rcases t with ⟨tpc, regs, cf, sub, acc, fault⟩
    obtain ⟨hpc, hflt, -⟩ := id hat
    simp only at hpc hflt hsub hacc
    have hpc : tpc = 1786 := hpc
    subst hpc hflt hsub hacc
    by_cases h1 : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true
    · by_cases h2 : scmp .ge .s (i32 0) (paramW p.batch) = true
      · exact sB_tot_second_xd hat hle h1 h2
      · exact sB_tot_second_xv hat hle h1 h2
    · by_cases h2 : scmp .ge .s (addi (i32 0) 31) (paramW p.batch) = true
      · by_cases h3 : scmp .ge .s (min32 (addi (i32 0) 31) (paramW p.batch)) (paramW p.batch) = true
        · exact sB_tot_second_hxd hat hle h1 h2 h3
        · exact sB_tot_second_hxv hat hle h1 h2 h3
      · by_cases h3 : scmp .gt .s (reqOf L g (i32 0)) (paramW p.batch) = true
        · exact sB_tot_second_hd hat hle h1 h2 h3
        · exact sB_tot_second_hw hat hle h1 h2 h3


private theorem sB_total_loop2 {p : Params} {L : Launch} {m : Mem0} {g w : Nat}
    (hp : Pre p L m) (hg : g < L.threads) {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.total .loop2, v, k⟩ := by
  have hc : kernel.code[1843]? = some ⟨none, .warp ⟨.shfl .idx, some (.int .b 32),
      [some 7189], [.reg 7188, .imm ((31 : Nat) : Int), .imm ((31 : Nat) : Int)],
      some (.imm (-1))⟩⟩ :=
    Shard1.code_shfl_224
  have hn : ∀ (a : Value) (bb cc : Nat) (recv : Value) (ok : Bool),
      (code p L g w).next ⟨.total .loop2, v, k⟩ ⟨1843, .shfl .idx a bb cc recv ok⟩ =
      word32 recv (afterTotal p L g .loop2 ⟨.total .loop2, v, k⟩) := by
    intros; rfl
  refine sB_shfl_site hp (val := partialAt L g v.sc 5) rfl (by simp [Site.midOk]) hc
    (by decide) (by decide) ?_ hn ?_
  · intro t hat
    obtain ⟨-, -, -, -, -, ⟨-, -, -, -, -, -, -⟩, -, -, -, -, -, -, hval, -⟩ := hat
    sB_regs at hval; exact hval
  · intro t x hat hk0 hsub hacc
    have hle := sB_cta_succ_le hp hg
    subst hk0
    rcases t with ⟨tpc, regs, cf, sub, acc, fault⟩
    obtain ⟨hpc, hflt, -⟩ := id hat
    simp only at hpc hflt hsub hacc
    have hpc : tpc = 1843 := hpc
    subst hpc hflt hsub hacc
    by_cases h1 : scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = true
    · by_cases h2 : scmp .ge .s (addi (min32 (addi v.sc.grp 31) (paramW p.batch)) 31) (paramW
        p.batch) = true
      · by_cases h3 : scmp .ge .s (min32 (addi (min32 (addi v.sc.grp 31) (paramW p.batch)) 31)
          (paramW p.batch)) (paramW p.batch) = true
        · exact sB_tot_loop2_hxd hat hle h1 h2 h3
        · exact sB_tot_loop2_hxv hat hle h1 h2 h3
      · by_cases h3 : scmp .gt .s (reqOf L g (min32 (addi v.sc.grp 31) (paramW p.batch))) (paramW
          p.batch) = true
        · exact sB_tot_loop2_hd hat hle h1 h2 h3
        · exact sB_tot_loop2_hw hat hle h1 h2 h3
    · by_cases h2 : scmp .ge .s (min32 (addi v.sc.grp 31) (paramW p.batch)) (paramW p.batch) = true
      · exact sB_tot_loop2_xd hat hle h1 h2
      · exact sB_tot_loop2_xv hat hle h1 h2


private theorem stepAt_total {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    (hg : g < L.threads) {sc : Scan} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.total sc, v, k⟩ := by
  cases sc
  · exact sB_total_first hp hg
  · exact sB_total_loop hp hg
  · exact sB_total_second hp hg
  · exact sB_total_loop2 hp hg



/-! ### 7.x Scheduler selection & request reads (`vote`, `pre`, `tiles`, `q0`, `q1`, `uk`) -/

private theorem sS_if_pos {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by split_ifs; rfl

private theorem sS_if_neg {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by split_ifs; rfl

private theorem sS_natCast_ne (a b : Nat) : ((a : Int) ≠ (b : Int)) ↔ (a ≠ b) :=
  not_congr Int.ofNat_inj

private theorem sS_mod32_mod64 (n : Nat) :
    n % 4294967296 % 18446744073709551616 = n % 4294967296 :=
  Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))

private theorem sS_trunc32_idem (x : BitVec 64) :
    truncBits 32 (truncBits 32 x) = truncBits 32 x := by
  simp [truncBits]

private theorem sS_execPath_ite_true {A : List Assumption} {L : Launch} {g : Nat}
    {path : List (Nat × Instr)} {c : Prop} [Decidable c] {t1 t2 : TState} {r : Option TState}
    (hc : c) (h : execPath A L g path t1 = r) :
    execPath A L g path (if c then t1 else t2) = r := by
  rw [sS_if_pos hc]; exact h

private theorem sS_execPath_ite_false {A : List Assumption} {L : Launch} {g : Nat}
    {path : List (Nat × Instr)} {c : Prop} [Decidable c] {t1 t2 : TState} {r : Option TState}
    (hc : ¬c) (h : execPath A L g path t2 = r) :
    execPath A L g path (if c then t1 else t2) = r := by
  rw [sS_if_neg hc]; exact h

private theorem sS_toSigned32_mod (n : Nat) :
    toSigned 32 (BitVec.ofNat 64 (n % 4294967296)) = toSigned 32 (BitVec.ofNat 64 n) := by
  simp only [toSigned, BitVec.toNat_ofNat, Nat.reducePow, sS_mod32_mod64]
  have h : n % 18446744073709551616 % 4294967296 = n % 4294967296 := by
    rw [Nat.mod_mod_of_dvd _ (by decide)]
  simp only [Nat.mod_mod, h]

private theorem sS_toSigned32_trunc (x : BitVec 64) :
    toSigned 32 (truncBits 32 x) = toSigned 32 x := by
  simp only [toSigned, truncBits, BitVec.toNat_ofNat, Nat.reducePow, sS_mod32_mod64, Nat.mod_mod]

private theorem sS_execInstr_div_s32_ok {L : Launch} {g d : Nat} {a b : Opnd} {t : TState}
    {va vb : BitVec 64} {q : Int}
    (hf : t.fault = none)
    (hloc : (Op.int ⟨.div, .int .s 32, false, [some d], [a, b]⟩).isLocal = true)
    (ha : readBits L g t 32 a = .ok va) (hb : readBits L g t 32 b = .ok vb)
    (hd : intDiv .s 32 va vb = .ok q) :
    execInstr [] L g ⟨none, .int ⟨.div, .int .s 32, false, [some d], [a, b]⟩⟩ t =
      some (PTX.next (setReg t d (.bits 32 (intBits 32 q)))) := by
  apply execInstr_unguarded hf hloc
  rw [execLocalA_nil]
  simp [execLocal, Op.rule, IntInstr.rule, execInt, DType.intLanes?, DType.width,
    ha, hb, hd, bind, Except.bind, pure, Except.pure, intResult]

private theorem sS_execPath_cons_div_s32_ok {L : Launch} {g pc pc0 sub d : Nat} {a b : Opnd}
    {rest : List (Nat × Instr)} {m : List (Nat × Value)} {regs : Nat → Option Value}
    {cf : Option Bool} {acc : List Value} {t' : TState} {va vb : BitVec 64} {q : Int}
    (hpc : pc = pc0)
    (hloc : (Op.int ⟨.div, .int .s 32, false, [some d], [a, b]⟩).isLocal = true)
    (ha : readBits L g ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ 32 a = .ok va)
    (hb : readBits L g ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ 32 b = .ok vb)
    (hd : intDiv .s 32 va vb = .ok q)
    (hrest : execPath [] L g rest
      ⟨pc + 1, toRegsOver (insReg d (.bits 32 (intBits 32 q)) m) regs,
        cf, sub, acc, none⟩ = some t') :
    execPath [] L g
      ((pc0, ⟨none, .int ⟨.div, .int .s 32, false, [some d], [a, b]⟩⟩) :: rest)
      ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ = some t' := by
  have hx := sS_execInstr_div_s32_ok rfl hloc ha hb hd
  simp only [PTX.next, setReg_mk_toRegsOver] at hx
  exact (execPath_cons_some hpc hx).trans hrest

private theorem sS_execInstr_div_u32_ok {L : Launch} {g d : Nat} {a b : Opnd} {t : TState}
    {va vb : BitVec 64} {q : Int}
    (hf : t.fault = none)
    (hloc : (Op.int ⟨.div, .int .u 32, false, [some d], [a, b]⟩).isLocal = true)
    (ha : readBits L g t 32 a = .ok va) (hb : readBits L g t 32 b = .ok vb)
    (hd : intDiv .u 32 va vb = .ok q) :
    execInstr [] L g ⟨none, .int ⟨.div, .int .u 32, false, [some d], [a, b]⟩⟩ t =
      some (PTX.next (setReg t d (.bits 32 (intBits 32 q)))) := by
  apply execInstr_unguarded hf hloc
  rw [execLocalA_nil]
  simp [execLocal, Op.rule, IntInstr.rule, execInt, DType.intLanes?, DType.width,
    ha, hb, hd, bind, Except.bind, pure, Except.pure, intResult]

private theorem sS_execPath_cons_div_u32_ok {L : Launch} {g pc pc0 sub d : Nat} {a b : Opnd}
    {rest : List (Nat × Instr)} {m : List (Nat × Value)} {regs : Nat → Option Value}
    {cf : Option Bool} {acc : List Value} {t' : TState} {va vb : BitVec 64} {q : Int}
    (hpc : pc = pc0)
    (hloc : (Op.int ⟨.div, .int .u 32, false, [some d], [a, b]⟩).isLocal = true)
    (ha : readBits L g ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ 32 a = .ok va)
    (hb : readBits L g ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ 32 b = .ok vb)
    (hd : intDiv .u 32 va vb = .ok q)
    (hrest : execPath [] L g rest
      ⟨pc + 1, toRegsOver (insReg d (.bits 32 (intBits 32 q)) m) regs,
        cf, sub, acc, none⟩ = some t') :
    execPath [] L g
      ((pc0, ⟨none, .int ⟨.div, .int .u 32, false, [some d], [a, b]⟩⟩) :: rest)
      ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ = some t' := by
  have hx := sS_execInstr_div_u32_ok rfl hloc ha hb hd
  simp only [PTX.next, setReg_mk_toRegsOver] at hx
  exact (execPath_cons_some hpc hx).trans hrest

private theorem sS_execInstr_selp_b32 {L : Launch} {g d p : Nat} {a b : Opnd} {t : TState}
    {c : Bool} {va vb : BitVec 64}
    (hf : t.fault = none)
    (hloc : (Op.int ⟨.selp, .int .b 32, false, [some d], [a, b, .reg p]⟩).isLocal = true)
    (hp : readReg t p = .ok (.pred c))
    (ha : readValue L g t 32 a = .ok (.bits 32 va))
    (hb : readValue L g t 32 b = .ok (.bits 32 vb)) :
    execInstr [] L g ⟨none, .int ⟨.selp, .int .b 32, false, [some d], [a, b, .reg p]⟩⟩ t =
      some (PTX.next (setReg t d (.bits 32 (if c = true then va else vb)))) := by
  apply execInstr_unguarded hf hloc
  rw [execLocalA_nil, execLocal_selp (by rfl)]
  simp only [execMove, hp, bind, Except.bind]
  cases c <;> simp [DType.width, ha, hb, Value.bytes, pure, Except.pure]

private theorem sS_execPath_cons_selp {L : Launch} {g pc pc0 sub d p : Nat} {a b : Opnd}
    {rest : List (Nat × Instr)} {m : List (Nat × Value)} {regs : Nat → Option Value}
    {cf : Option Bool} {acc : List Value} {t' : TState} {c : Bool} {va vb : BitVec 64}
    (hpc : pc = pc0)
    (hloc : (Op.int ⟨.selp, .int .b 32, false, [some d], [a, b, .reg p]⟩).isLocal = true)
    (hp : readReg ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ p = .ok (.pred c))
    (ha : readValue L g ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ 32 a = .ok (.bits 32 va))
    (hb : readValue L g ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ 32 b = .ok (.bits 32 vb))
    (hrest : execPath [] L g rest
      ⟨pc + 1, toRegsOver (insReg d (.bits 32 (if c = true then va else vb)) m) regs,
        cf, sub, acc, none⟩ = some t') :
    execPath [] L g
      ((pc0, ⟨none, .int ⟨.selp, .int .b 32, false, [some d], [a, b, .reg p]⟩⟩) :: rest)
      ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ = some t' := by
  have hx := sS_execInstr_selp_b32 (L := L) (g := g) rfl hloc hp ha hb
  simp only [PTX.next, setReg_mk_toRegsOver] at hx
  exact (execPath_cons_some hpc hx).trans hrest

private theorem sS_min_3_32 : min 3 32 = 3 := rfl
private theorem sS_min_4_32 : min 4 32 = 4 := rfl
private theorem sS_min_5_32 : min 5 32 = 5 := rfl
private theorem sS_min_6_32 : min 6 32 = 6 := rfl
private theorem sS_min_31_32 : min 31 32 = 31 := rfl
private theorem sS_min_8_32 : min 8 32 = 8 := rfl
private theorem sS_min_beq_max : (IntOp.min false == IntOp.max false) = false := rfl
private theorem sS_trunc32_ite (c : Prop) [Decidable c] (a b : BitVec 64) :
    truncBits 32 (if c then a else b) = if c then truncBits 32 a else truncBits 32 b := by
  split_ifs <;> rfl

private theorem sS_execPath_next_setReg {L : Launch} {g r : Nat} {v : Value}
    {path : List (Nat × Instr)} {t : TState} (hf : t.fault = none) :
    execPath Assumptions.all L g path (PTX.next (setReg t r v)) =
      execPath Assumptions.all L g path
        ⟨t.pc + 1, toRegsOver [(r, v)] t.regs, t.cf, t.sub, t.acc, none⟩ := by
  congr 1; cases t; cases hf
  simp only [PTX.next, setReg, TState.mk.injEq, true_and, and_true]
  funext k; by_cases hk : k = r
  · subst hk; simp [toRegsOver_cons, Function.update]
  · simp [toRegsOver_cons, toRegsOver_nil, Function.update, hk, beq_false_of_ne hk]

private theorem sS_intDiv_of_divOk_true {x y : BitVec 64} (h : divOk x y = true) :
    ∃ q, intDiv .s 32 (r32 x) (r32 y) = .ok q ∧ intBits 32 q = sdiv x y := by
  unfold divOk divOkAux sdiv divQAux at *
  cases hd : intDiv .s 32 (r32 x) (r32 y) with
  | ok q => exact ⟨q, rfl, rfl⟩
  | error f => simp [hd] at h

private theorem sS_intDiv_of_divOk_false {x y : BitVec 64} (h : divOk x y = false) :
    ∃ f, intDiv .s 32 (r32 x) (r32 y) = .error f := by
  unfold divOk divOkAux at h
  cases hd : intDiv .s 32 (r32 x) (r32 y) with
  | ok q => simp [hd] at h
  | error f => exact ⟨f, rfl⟩

local macro "pcc_sel_step" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    first
      | (pcc_unroll_step [Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
           Int.ofNat_eq_natCast, $ts,*]
         try simp only [Bool.bne_false, Bool.bne_true, Bool.false_eq_true, Bool.not_false,
           Bool.not_true, ↓reduceIte, Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow,
           Nat.reduceMod, Int.ofNat_eq_natCast, $ts,*]
         try (first
           | (apply sS_execPath_ite_true; on_goal 1 =>
               (simp_all [sS_mod32_mod64, sS_trunc32_idem, sS_toSigned32_mod,
                  sS_toSigned32_trunc, ge_iff_le, sS_natCast_ne, Int.ofNat_inj,
                  Bool.not_eq_true', Bool.not_eq_false', Bool.and_eq_true, Bool.and_eq_false_iff,
                  Bool.or_eq_true, Bool.or_eq_false_iff, Bool.false_eq_true, ↓reduceIte,
                  decide_eq_true_eq, decide_eq_false_iff_not, Int.not_lt, Int.not_le]
                (try grind)
                done))
           | (apply sS_execPath_ite_false; on_goal 1 =>
               (simp_all [sS_mod32_mod64, sS_trunc32_idem, sS_toSigned32_mod,
                  sS_toSigned32_trunc, ge_iff_le, sS_natCast_ne, Int.ofNat_inj,
                  Bool.not_eq_true', Bool.not_eq_false', Bool.and_eq_true, Bool.and_eq_false_iff,
                  Bool.or_eq_true, Bool.or_eq_false_iff, Bool.false_eq_true, ↓reduceIte,
                  decide_eq_true_eq, decide_eq_false_iff_not, Int.not_lt, Int.not_le]
                (try grind)
                done))))
      | (apply sS_execPath_cons_selp
         (on_goal 1 => first | rfl | omega)
         (on_goal 1 => rfl)
         (on_goal 1 =>
           simp only [PTX.readReg, PTX.V5.Tactics.reduceToRegsOver, PTX.V5.Cert.toRegsOver_nil,
             Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
             Int.ofNat_eq_natCast, $ts,*]; rfl)
         (on_goal 1 =>
           simp only [PTX.readValue, PTX.readBits, PTX.readReg, PTX.V5.Tactics.reduceToRegsOver,
             PTX.V5.Cert.toRegsOver_nil, bind, Except.bind, pure, Except.pure, Nat.mod_mod,
             BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Int.ofNat_eq_natCast, $ts,*]; rfl)
         (on_goal 1 =>
           simp only [PTX.readValue, PTX.readBits, PTX.readReg, PTX.V5.Tactics.reduceToRegsOver,
             PTX.V5.Cert.toRegsOver_nil, bind, Except.bind, pure, Except.pure, Nat.mod_mod,
             BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Int.ofNat_eq_natCast, $ts,*]; rfl)
         (try simp only [PTX.V5.Tactics.reduceInsReg]))
      | (apply sS_execPath_cons_div_s32_ok
         (on_goal 1 => first | rfl | omega)
         (on_goal 1 => rfl)
         (on_goal 1 =>
           simp only [PTX.readBits, PTX.readReg, PTX.V5.Tactics.reduceToRegsOver,
             PTX.V5.Cert.toRegsOver_nil, bind, Except.bind, pure, Except.pure, Nat.mod_mod,
             BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Int.ofNat_eq_natCast, $ts,*]; rfl)
         (on_goal 1 =>
           simp only [PTX.readBits, PTX.readReg, PTX.V5.Tactics.reduceToRegsOver,
             PTX.V5.Cert.toRegsOver_nil, bind, Except.bind, pure, Except.pure, Nat.mod_mod,
             BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Int.ofNat_eq_natCast, $ts,*]; rfl)
         (on_goal 1 => (simp only [$ts,*]; first | rfl | assumption))
         (try simp only [PTX.V5.Tactics.reduceInsReg]))))

/-- Run a loader path from an overlay state (`execPath_core_eq` first). -/
local macro "pcc_sel" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    try rw [execPath_core_eq (by decide +kernel)]
    try rw [PTX.V5.Cert.init_tstate_toRegs]
    try pcc_over_init
    (repeat pcc_sel_step [w32, w64, decide_true, decide_false, $ts,*])
    try rfl))


private theorem sS_param19 : param 19 =
    "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
    ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensor\
    ptrbf16gmemalign16o1i64div8_0_param_19" := by
  have h : toString (19 : Nat) = "19" := by
    rw [Nat.toString_eq_repr, Nat.repr_eq_repr_append_repr (by decide)]
    simp only [show (19 / 10 : Nat) = 1 by decide, show (19 % 10 : Nat) = 9 by decide,
      Nat.repr_of_lt (n := 1) (by decide), Nat.repr_of_lt (n := 9) (by decide),
      Nat.digitChar_eq_one.mpr rfl, Nat.digitChar_eq_nine.mpr rfl]
    rfl
  unfold param; rw [h]; rfl

private theorem sS_param22 : param 22 =
    "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
    ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensor\
    ptrbf16gmemalign16o1i64div8_0_param_22" := by
  have h : toString (22 : Nat) = "22" := by
    rw [Nat.toString_eq_repr, Nat.repr_eq_repr_append_repr (by decide)]
    simp only [show (22 / 10 : Nat) = 2 by decide, show (22 % 10 : Nat) = 2 by decide,
      Nat.repr_of_lt (n := 2) (by decide), Nat.digitChar_eq_two.mpr rfl]
    rfl
  unfold param; rw [h]; rfl

private theorem sS_lParam19 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) :
    L.params "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
      ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensor\
      ptrbf16gmemalign16o1i64div8_0_param_19" = some (BitVec.ofNat 64 p.batch) := by
  rw [← sS_param19]; exact (hp.values (19, p.batch) (by simp [Params.scalarWords])).2

private theorem sS_lParam22 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) :
    L.params "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
      ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensor\
      ptrbf16gmemalign16o1i64div8_0_param_22" = some (BitVec.ofNat 64 800) := by
  rw [← sS_param22]; exact (hp.values (22, 800) (by simp [Params.scalarWords])).2

private theorem sS_start_over {p : Params} {L : Launch} {g w pc' sub : Nat} {t : TState}
    {cf : Option Bool} {acc : List Value} {m : List (Nat × Value)}
    (h : StartRegs p L g w t)
    (hf : startRegList.all (freshFrom (m.map Prod.fst)) = true := by
      simp only [List.map_cons, List.map_nil]; decide +kernel) :
    StartRegs p L g w ⟨pc', toRegsOver m t.regs, cf, sub, acc, none⟩ :=
  startRegs_frame h fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp hf r hr)

private theorem sS_mask32 {L : Launch} {g : Nat} {t : TState} :
    readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := by
  pcc_close [readBits, truncBits, pure, Except.pure]

private theorem sS_vote_regs :
    dstRegAt 180 = 1073 ∧ dstRegAt 205 = 7136 ∧ dstRegAt 296 = 89 ∧ dstRegAt 294 = 1079 ∧
    dstRegAt 229 = 7165 ∧ dstRegAt 192 = 7162 ∧ dstRegAt 225 = 7163 ∧ dstRegAt 298 = 1080 ∧
    dstRegAt 303 = 1752 ∧ dstRegAt 178 = 7170 ∧ dstRegAt 301 = 7167 ∧ dstRegAt 307 = 7144 ∧
    dstRegAt 306 = 7154 ∧ dstRegAt 1854 = 256 ∧ dstRegAt 1753 = 7187 ∧ dstRegAt 1785 = 7188 ∧
    dstRegAt 1856 = 1177 ∧ dstRegAt 1859 = 2285 ∧ dstRegAt 372 = 7192 ∧ dstRegAt 371 = 7179 ∧
    dstRegAt 374 = 7180 ∧ dstRegAt 1862 = 258 ∧ dstRegAt 193 = 64 := by
  decide +kernel

private theorem stepAt_vote {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {l : Bool} {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.vote l, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hp19 := sS_lParam19 hp
  have hp22 := sS_lParam22 hp
  cases l with
  | false =>
    refine sAt_of_post Shard1.code_vote_0 rfl rfl ?_
    intro t e u hat hinv hf
    have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
    subst hk0
    obtain ⟨hpc, hflt, hsub, hacc, hst, hlane, hheads, hvp, h1079, hgx, htl, hpre, hsk⟩ := hat
    simp only [sS_vote_regs] at hlane hheads hvp h1079 hgx htl hpre hsk
    simp only [Site.pc, Bool.false_eq_true, ↓reduceIte] at hpc
    simp only [accOf] at hacc
    obtain ⟨b, he, hu⟩ := site_vote Shard1.code_vote_0 Shard1.code_vote_0 sS_mask32
      (by decide) hb32 hvp hf
    obtain rfl := Option.some.inj hu
    by_cases h0 : scmpi .eq .b (BitVec.setWidth 64 b) 0 = true
    · have h0n := h0
      simp only [scmpi, PTX.compare, r32, i32, pcc_arith, BitVec.toNat_ofNat, Nat.reducePow,
        Nat.reduceMod] at h0n
      refine .lands (path := Paths1.path_entry_75 ++ Paths1.path_entry_78)
        (C := code p L g w) (d' := D.mk' (.tiles false)
          { v with sc := { v.sc with bal := BitVec.setWidth 64 b, pv := i32 0 } })
        (by simp [code, succ, he, h0])
        (Step.checkCodeTable_append Paths1.path_entry_75_ok Paths1.path_entry_78_ok) ?_
      dsimp only [Lands]
      rw [sS_execPath_next_setReg hflt]
      apply Exists.intro; refine ⟨?_, ?_, ?_⟩
      · dsimp only [Paths1.path_entry_75, Paths1.path_entry_78, List.append]
        pcc_sel [hpc, hsub, hacc, hgx, h0n, hp19, hp22, pcc_arith, r32, i32, scmpi,
          BitVec.ofNat_toNat]
      · refine ⟨rfl, rfl, rfl, rfl, sS_start_over hst, ?_⟩
        simp only [SiteRegs, sS_vote_regs]
        pcc_post [hlane, hheads, h1079, htl, hsk, pcc_arith, BitVec.ofNat_toNat,
          popc, chosen, add32, r32, i32, paramW, w32, BitVec.toNat_ofNat]
      · exact .inl rfl
    · have h0' : scmpi .eq .b (BitVec.setWidth 64 b) 0 = false := by simpa using h0
      have h0n := h0'
      simp only [scmpi, PTX.compare, r32, i32, pcc_arith, BitVec.toNat_ofNat, Nat.reducePow,
        Nat.reduceMod] at h0n
      refine .lands (path := Paths1.path_entry_75 ++ Paths1.path_entry_76)
        (C := code p L g w) (d' := D.mk' (.pre false)
          { v with sc := { v.sc with bal := BitVec.setWidth 64 b } })
        (by simp [code, succ, he, h0'])
        (Step.checkCodeTable_append Paths1.path_entry_75_ok Paths1.path_entry_76_ok) ?_
      dsimp only [Lands]
      rw [sS_execPath_next_setReg hflt]
      apply Exists.intro; refine ⟨?_, ?_, ?_⟩
      · dsimp only [Paths1.path_entry_75, Paths1.path_entry_76, List.append]
        pcc_sel [hpc, hsub, hacc, hgx, h0n, pcc_arith, r32, i32, scmpi, BitVec.ofNat_toNat]
      · refine ⟨rfl, rfl, rfl, rfl, sS_start_over hst, ?_⟩
        simp only [SiteRegs, sS_vote_regs]
        pcc_post [hlane, hheads, h1079, htl, hpre, hsk, pcc_arith, BitVec.ofNat_toNat,
          popc, chosen, add32, addi, r32, i32, w32, BitVec.toNat_ofNat]
      · exact .inl rfl
  | true =>
    refine sAt_of_post Shard1.code_vote_1 rfl rfl ?_
    intro t e u hat hinv hf
    have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
    subst hk0
    obtain ⟨hpc, hflt, hsub, hacc, hst, ⟨hslot, hpar⟩, hqp, hvp, htl, hpre⟩ := hat
    simp only [sS_vote_regs] at hslot hpar hqp hvp htl hpre
    simp only [Site.pc, ↓reduceIte] at hpc
    simp only [accOf] at hacc
    obtain ⟨b, he, hu⟩ := site_vote Shard1.code_vote_1 Shard1.code_vote_1 sS_mask32
      (by decide) hb32 hvp hf
    obtain rfl := Option.some.inj hu
    by_cases h0 : scmpi .eq .b (BitVec.setWidth 64 b) 0 = true
    · have h0n := h0
      simp only [scmpi, PTX.compare, r32, i32, pcc_arith, BitVec.toNat_ofNat, Nat.reducePow,
        Nat.reduceMod] at h0n
      refine .lands (path := Paths1.path_entry_406)
        (C := code p L g w) (d' := D.mk' (.tiles true)
          { v with sc := { v.sc with bal := BitVec.setWidth 64 b, pv := i32 0 } })
        (by simp [code, succ, he, h0]) Paths1.path_entry_406_ok ?_
      dsimp only [Lands]
      rw [sS_execPath_next_setReg hflt]
      apply Exists.intro; refine ⟨?_, ?_, ?_⟩
      · dsimp only [Paths1.path_entry_406]
        pcc_sel [hpc, hsub, hacc, h0n, pcc_arith, r32, i32, scmpi, BitVec.ofNat_toNat]
      · refine ⟨rfl, rfl, rfl, rfl, sS_start_over hst, ?_⟩
        simp only [SiteRegs, RingRegs, sS_vote_regs]
        pcc_post [hslot, hpar, hqp, htl, pcc_arith, BitVec.ofNat_toNat,
          popc, r32, i32, w32, BitVec.toNat_ofNat]
      · exact .inl rfl
    · have h0' : scmpi .eq .b (BitVec.setWidth 64 b) 0 = false := by simpa using h0
      have h0n := h0'
      simp only [scmpi, PTX.compare, r32, i32, pcc_arith, BitVec.toNat_ofNat, Nat.reducePow,
        Nat.reduceMod] at h0n
      refine .lands (path := Paths1.path_entry_406 ++ Paths1.path_entry_407)
        (C := code p L g w) (d' := D.mk' (.pre true)
          { v with sc := { v.sc with bal := BitVec.setWidth 64 b } })
        (by simp [code, succ, he, h0'])
        (Step.checkCodeTable_append Paths1.path_entry_406_ok Paths1.path_entry_407_ok) ?_
      dsimp only [Lands]
      rw [sS_execPath_next_setReg hflt]
      apply Exists.intro; refine ⟨?_, ?_, ?_⟩
      · dsimp only [Paths1.path_entry_406, Paths1.path_entry_407, List.append]
        pcc_sel [hpc, hsub, hacc, h0n, pcc_arith, r32, i32, scmpi, BitVec.ofNat_toNat]
      · refine ⟨rfl, rfl, rfl, rfl, sS_start_over hst, ?_⟩
        simp only [SiteRegs, RingRegs, sS_vote_regs]
        pcc_post [hslot, hpar, hqp, htl, hpre, pcc_arith, BitVec.ofNat_toNat,
          popc, addi, r32, i32, w32, BitVec.toNat_ofNat]
      · exact .inl rfl


private theorem sS_start_w {p : Params} {L : Launch} {g w : Nat} {t : TState}
    (h : StartRegs p L g w t) : t.regs 1062 = some (b32 w) ∧ t.regs 2535 = some (b32 L.sharedBase) ∧
      t.regs 1061 = some (b32 (g % L.block)) ∧ t.regs 1072 = some (w32 (ctaW L g)) ∧
      t.regs 1663 = some (b32 16) ∧ t.regs 7502 = some (b64 p.cuQBase) ∧
      t.regs 7503 = some (b64 p.usedKBase) := by
  obtain ⟨h0, h1, h2, h3, h4, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h20, h21, -, -, -⟩ := h
  simp only [rStart_eq] at *
  exact ⟨h1, h4, h0, h2, h3, h20, h21⟩

private theorem sS_tilesT_post {p : Params} {L : Launch} {g w : Nat} {v : V} {t : TState}
    {x : BitVec 64}
    (hpc : t.pc = 1861) (hflt : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hst : StartRegs p L g w t) (hslot : t.regs 7179 = some (w32 v.slot))
    (hpar : t.regs 7180 = some (w32 v.par)) (hqp : t.regs 7192 = some (w32 v.qp)) :
    Lands (code p L g w) Paths1.path_entry_408 (D.mk' (.dw 0) v)
      (PTX.next (setReg t 2287 (w32 x))) := by
  obtain ⟨hw, hsb, -⟩ := sS_start_w hst
  dsimp only [Lands]
  rw [sS_execPath_next_setReg hflt]
  apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
  · dsimp only [Paths1.path_entry_408]
    pcc_sel [hpc, hsub, hacc, hw, hsb, hslot, pcc_arith, b32, r32, i32]
  · refine ⟨rfl, rfl, rfl, rfl, sS_start_over hst, ?_⟩
    simp only [SiteRegs, RingRegs, sS_vote_regs, show mbarAddrAt 1866 = 2288 by decide +kernel]
    pcc_post [hslot, hpar, hqp, pcc_arith, emptyAt, not14, warpW, sbW, add32, addi, shl, scmpi,
      PTX.compare, r32, i32, w32, b32, BitVec.toNat_ofNat, ge_iff_le, show ¬(32 ≤ 3) by decide,
      ↓reduceIte]

private theorem sS_tilesF_regs :
    dstRegAt 290 = 7168 ∧ dstRegAt 291 = 7169 ∧ dstRegAt 379 = 7514 ∧ dstRegAt 380 = 7515 ∧
    dstRegAt 355 = 7296 ∧ dstRegAt 378 = 7297 ∧ dstRegAt 357 = 1081 ∧ dstRegAt 359 = 1082 ∧
    dstRegAt 366 = 1083 ∧ dstRegAt 370 = 1084 ∧ mbarAddrAt 1866 = 2288 := by
  decide +kernel


private theorem sS_execPath_take_ok {path : List (Nat × Instr)} {n : Nat}
    (h : checkCodeTable kernel path) : checkCodeTable kernel (path.take n) := by
  simp only [checkCodeTable, List.map_take]
  exact congrArg (List.take n) h

private theorem sS_code_of_getElem {path : List (Nat × Instr)} {i : Nat}
    (ht : checkCodeTable kernel path) (hi : i < path.length) :
    kernel.code[path[i].1]? = some path[i].2 := by
  have h := congrArg (fun l => l[i]?) ht
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some] at h
  exact Option.some.inj h

private theorem sS_post_dead_div {p : Params} {L : Launch} {g w pc d ra rb : Nat} {d0 : D}
    {e : Event} {u t1 : TState} {path : List (Nat × Instr)} {va vb : BitVec 64} {f : Fault}
    (hn : (code p L g w).next d0 e = none)
    (ht : checkCodeTable kernel path)
    (hx : execPath Assumptions.all L g path u = some t1)
    (hcode : kernel.code[pc]? =
      some ⟨none, .int ⟨.div, .int .s 32, false, [some d], [.reg ra, .reg rb]⟩⟩)
    (hpc : t1.pc = pc) (hflt : t1.fault = none) (hcore : pc < 1907)
    (ha : readBits L g t1 32 (.reg ra) = .ok va)
    (hb : readBits L g t1 32 (.reg rb) = .ok vb)
    (hd : intDiv .s 32 va vb = .error f) :
    PostS (code p L g w) d0 e u := by
  refine PostS.dead hn ⟨t1, f, run_rtg (runPath_generic ht hx), ?_⟩
  apply out_of_execInstrOutcome_ub hcode hpc
  simp only [execInstrOutcome, hflt, guardHolds, pure, Except.pure]
  have hloc : (Op.int ⟨.div, .int .s 32, false, [some d], [.reg ra, .reg rb]⟩).isLocal = true :=
    rfl
  simp only [hloc, ↓reduceIte]
  rw [execLocalA_loader (hpc ▸ hcore) rfl]
  simp [execLocal, Op.rule, IntInstr.rule, execInt, DType.intLanes?, DType.width,
    ha, hb, hd, bind, Except.bind, intResult]


private theorem sS_keep {m : List (Nat × Value)} {base : Nat → Option Value} {K : List Nat}
    (h : K.all (freshFrom (m.map Prod.fst)) = true) : ∀ r ∈ K, toRegsOver m base r = base r :=
  fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp h r hr)

private def sS_tFK : List Nat := startRegList ++ [7170, 7144, 7136, 1754, 1073, 64, 7154]
private def sS_tFK2 : List Nat := sS_tFK ++ [1756]

private theorem sS_tF_a1 {L : Launch} {g : Nat} {u : TState} {x cta r19 pv : BitVec 64}
    (hpc : u.pc = 309) (hflt : u.fault = none) (hsub : u.sub = 0) (hacc : u.acc = [])
    (hx : u.regs 1754 = some (w32 x)) (hcta : u.regs 1072 = some (w32 cta))
    (h19 : u.regs 1079 = some (w32 r19)) (hpv : u.regs 7167 = some (w32 pv)) :
    ∃ t0, execPath Assumptions.all L g (Paths1.path_entry_79.take 3) u = some t0 ∧
      t0.pc = 312 ∧ t0.fault = none ∧ t0.sub = 0 ∧ t0.acc = [] ∧
      (∀ r ∈ sS_tFK, t0.regs r = u.regs r) ∧
      t0.regs 1756 = some (w32 (sub32 cta (add32 r19 pv))) ∧
      t0.regs 1757 = some (w32 (shl x 8)) := by
  rw [execPath_over hflt]
  apply Exists.intro; constructor
  · dsimp only [Paths1.path_entry_79, List.take]
    pcc_sel [hpc, hsub, hacc, hcta, h19, hpv, hx, pcc_arith, r32, i32]
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · exact sS_keep (by simp only [List.map_cons, List.map_nil]; decide +kernel)
    · pcc_post [pcc_arith, w32, r32, i32, add32, sub32]
    · pcc_post [pcc_arith, w32, r32, i32, shl]

private theorem sS_tF_a2 {L : Launch} {g : Nat} {u : TState} {y kk : BitVec 64}
    (hpc : u.pc = 312) (hflt : u.fault = none) (hsub : u.sub = 0) (hacc : u.acc = [])
    (hy : u.regs 1757 = some (w32 y)) (hk : u.regs 7154 = some (w32 kk)) :
    ∃ t0, execPath Assumptions.all L g ((Paths1.path_entry_79.drop 3).take 8) u = some t0 ∧
      t0.pc = 320 ∧ t0.fault = none ∧ t0.sub = 0 ∧ t0.acc = [] ∧
      (∀ r ∈ sS_tFK2, t0.regs r = u.regs r) ∧
      t0.regs 91 = some (.pred (scmp .gt .s (shrs y 3) kk)) ∧
      t0.regs 92 = some (.pred (scmp .gt .s (shrs y 4) kk)) ∧
      t0.regs 93 = some (.pred (scmp .gt .s (shrs y 5) kk)) ∧
      t0.regs 94 = some (.pred (scmp .gt .s (shrs y 6) kk)) := by
  rw [execPath_over hflt]
  apply Exists.intro; constructor
  · dsimp only [Paths1.path_entry_79, List.take, List.drop]
    pcc_sel [hpc, hsub, hacc, hy, hk, pcc_arith, r32, i32]
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · exact sS_keep (by simp only [List.map_cons, List.map_nil]; decide +kernel)
    all_goals simp only [PTX.V5.Tactics.reduceToRegsOver, r32, i32, pcc_arith, scmp, shrs,
      sS_trunc32_idem, sS_toSigned32_trunc, sS_min_3_32, sS_min_4_32, sS_min_5_32, sS_min_6_32,
      BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]

private theorem sS_tF_a3 {L : Launch} {g : Nat} {u : TState} {b1 b2 b3 b4 : Bool}
    (hpc : u.pc = 320) (hflt : u.fault = none) (hsub : u.sub = 0) (hacc : u.acc = [])
    (h91 : u.regs 91 = some (.pred b1)) (h92 : u.regs 92 = some (.pred b2))
    (h93 : u.regs 93 = some (.pred b3)) (h94 : u.regs 94 = some (.pred b4)) :
    ∃ t0, execPath Assumptions.all L g ((Paths1.path_entry_79.drop 11).take 4) u = some t0 ∧
      t0.pc = 324 ∧ t0.fault = none ∧ t0.sub = 0 ∧ t0.acc = [] ∧
      (∀ r ∈ sS_tFK2, t0.regs r = u.regs r) ∧
      t0.regs 1765 = some (w32 (sel b1 (sel b2 (sel b3 (sel b4 (i32 1) (i32 2)) (i32 4))
        (i32 8)) (i32 16))) := by
  rw [execPath_over hflt]
  apply Exists.intro; constructor
  · dsimp only [Paths1.path_entry_79, List.take, List.drop]
    pcc_sel [hpc, hsub, hacc, h91, h92, h93, h94, pcc_arith, r32, i32]
  · refine ⟨by simp [hpc], rfl, by simpa using hsub, by simpa using hacc, ?_, ?_⟩
    · exact sS_keep (by simp only [List.map_cons, List.map_nil]; decide +kernel)
    · cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
        simp only [PTX.V5.Tactics.reduceToRegsOver, w32, i32, sel, pcc_arith,
          Bool.false_eq_true, ↓reduceIte, Nat.reducePow,
          Nat.reduceMod]

private theorem sS_tF_st1a {p : Params} {L : Launch} {g w : Nat} {t : TState}
    {x heads cta r19 pv ch la : BitVec 64} {sk : Bool}
    (hla : t.regs 1073 = some (w32 la)) (hsk : t.regs 64 = some (.pred sk))
    (hpc : t.pc = 308) (hflt : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hst : StartRegs p L g w t) (hch : t.regs 7170 = some (w32 ch))
    (hba : t.regs 7144 = some (w32 (paramW p.batch))) (hhe : t.regs 7136 = some (w32 heads))
    (hcta : t.regs 1072 = some (w32 cta)) (h19 : t.regs 1079 = some (w32 r19))
    (hpv : t.regs 7167 = some (w32 pv)) (hk : t.regs 7154 = some (w32 (paramW 800))) :
    let kk := paramW 800
    let r697 := shl x 8
    ∃ t0, execPath Assumptions.all L g (Paths1.path_entry_79.take 15)
        (PTX.next (setReg t 1754 (w32 x))) = some t0 ∧
      t0.pc = 324 ∧ t0.fault = none ∧ t0.sub = 0 ∧ t0.acc = [] ∧
      StartRegs p L g w t0 ∧ t0.regs 7170 = some (w32 ch) ∧
      t0.regs 7144 = some (w32 (paramW p.batch)) ∧ t0.regs 7136 = some (w32 heads) ∧
      t0.regs 1754 = some (w32 x) ∧ t0.regs 1756 = some (w32 (sub32 cta (add32 r19 pv))) ∧
      t0.regs 1765 = some (w32 (sel (scmp .gt .s (shrs r697 3) kk)
        (sel (scmp .gt .s (shrs r697 4) kk) (sel (scmp .gt .s (shrs r697 5) kk)
          (sel (scmp .gt .s (shrs r697 6) kk) (i32 1) (i32 2)) (i32 4)) (i32 8)) (i32 16))) ∧
      t0.regs 1073 = some (w32 la) ∧ t0.regs 64 = some (.pred sk) := by
  intro kk r697
  let u := PTX.next (setReg t 1754 (w32 x))
  have hu : ∀ r, r ≠ 1754 → u.regs r = t.regs r := fun r hr => by
    simp [u, PTX.next, setReg, hr]
  obtain ⟨t1, hx1, hpc1, hf1, hs1, ha1, hk1, h1756, h1757⟩ :=
    sS_tF_a1 (L := L) (g := g) (u := u) (x := x) (by simp [u, PTX.next, setReg, hpc])
      (by simp [u, PTX.next, setReg, hflt]) (by simp [u, PTX.next, setReg, hsub])
      (by simp [u, PTX.next, setReg, hacc]) (by simp [u, PTX.next, setReg])
      ((hu _ (by decide)).trans hcta) ((hu _ (by decide)).trans h19)
      ((hu _ (by decide)).trans hpv)
  obtain ⟨t2, hx2, hpc2, hf2, hs2, ha2, hk2, h91, h92, h93, h94⟩ :=
    sS_tF_a2 (L := L) (g := g) hpc1 hf1 hs1 ha1 h1757
      ((hk1 _ (by decide)).trans ((hu _ (by decide)).trans hk))
  obtain ⟨t3, hx3, hpc3, hf3, hs3, ha3, hk3, h1765⟩ :=
    sS_tF_a3 (L := L) (g := g) hpc2 hf2 hs2 ha2 h91 h92 h93 h94
  have F : ∀ r ∈ sS_tFK, t3.regs r = u.regs r := fun r hr =>
    (hk3 r (List.mem_append_left _ hr)).trans ((hk2 r (List.mem_append_left _ hr)).trans
      (hk1 r hr))
  refine ⟨t3, ?_, hpc3, hf3, hs3, ha3, startRegs_frame hst (fun r hr =>
    (F r (List.mem_append_left _ hr)).trans (hu r (by revert r; decide))),
    (F _ (by decide)).trans ((hu _ (by decide)).trans hch),
    (F _ (by decide)).trans ((hu _ (by decide)).trans hba),
    (F _ (by decide)).trans ((hu _ (by decide)).trans hhe),
    (F _ (by decide)).trans (by simp [u, PTX.next, setReg]),
    (hk3 _ (by decide)).trans ((hk2 _ (by decide)).trans h1756), h1765,
    (F _ (by decide)).trans ((hu _ (by decide)).trans hla),
    (F _ (by decide)).trans ((hu _ (by decide)).trans hsk)⟩
  have hsp : Paths1.path_entry_79.take 15 = Paths1.path_entry_79.take 3 ++
      (Paths1.path_entry_79.drop 3).take 8 ++ (Paths1.path_entry_79.drop 11).take 4 := by rfl
  rw [hsp, execPath_append, execPath_append, hx1, Option.bind_some, hx2, Option.bind_some, hx3]

private theorem sS_tF_st1b {p : Params} {L : Launch} {g w : Nat} {t0 : TState}
    {x heads ch a r705 la : BitVec 64} {sk : Bool}
    (hpc0 : t0.pc = 324) (hflt0 : t0.fault = none) (hsub0 : t0.sub = 0) (hacc0 : t0.acc = [])
    (hst0 : StartRegs p L g w t0) (hch0 : t0.regs 7170 = some (w32 ch))
    (hba0 : t0.regs 7144 = some (w32 (paramW p.batch)))
    (hhe0 : t0.regs 7136 = some (w32 heads)) (hx_0 : t0.regs 1754 = some (w32 x))
    (h56_0 : t0.regs 1756 = some (w32 a)) (h65_0 : t0.regs 1765 = some (w32 r705))
    (hla0 : t0.regs 1073 = some (w32 la)) (hsk0 : t0.regs 64 = some (.pred sk)) :
    ∃ t1, execPath Assumptions.all L g ((Paths1.path_entry_79.drop 15).take 2) t0 = some t1 ∧
      t1.pc = 326 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      StartRegs p L g w t1 ∧ t1.regs 7170 = some (w32 ch) ∧
      t1.regs 7144 = some (w32 (paramW p.batch)) ∧ t1.regs 7136 = some (w32 heads) ∧
      t1.regs 1754 = some (w32 x) ∧ t1.regs 1756 = some (w32 a) ∧
      t1.regs 1766 = some (w32 (min32 r705 heads)) ∧
      t1.regs 1767 = some (w32 (mul32 (min32 r705 heads) x)) ∧
      t1.regs 1073 = some (w32 la) ∧ t1.regs 64 = some (.pred sk) := by
  apply Exists.intro; constructor
  · dsimp only [Paths1.path_entry_79, List.drop, List.take]
    pcc_sel [hpc0, hflt0, hsub0, hacc0, hhe0, hx_0, h65_0, pcc_arith, r32, i32]
  · refine ⟨rfl, rfl, rfl, rfl, sS_start_over hst0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · pcc_post [hch0]
    · pcc_post [hba0]
    · pcc_post [hhe0]
    · pcc_post [hx_0]
    · pcc_post [h56_0]
    · simp only [PTX.V5.Tactics.reduceToRegsOver,
        w32, r32, pcc_arith, min32, sS_min_beq_max, sS_trunc32_ite,
        sS_trunc32_idem, sS_toSigned32_trunc,
        Bool.false_eq_true, ↓reduceIte]
    · simp only [PTX.V5.Tactics.reduceToRegsOver,
        w32, r32, pcc_arith, min32, mul32, sS_min_beq_max,
        sS_trunc32_ite, sS_trunc32_idem,
        sS_toSigned32_trunc,
        Bool.false_eq_true, ↓reduceIte]
    · pcc_post [hla0]
    · pcc_post [hsk0]

private theorem sS_tF_st1 {p : Params} {L : Launch} {g w : Nat} {t : TState}
    {x heads cta r19 pv ch A B C la : BitVec 64} {sk : Bool}
    (hla : t.regs 1073 = some (w32 la)) (hsk : t.regs 64 = some (.pred sk))
    (hA : A = sub32 cta (add32 r19 pv))
    (hC : C = min32 (sel (scmp .gt .s (shrs (shl x 8) 3) (paramW 800))
      (sel (scmp .gt .s (shrs (shl x 8) 4) (paramW 800))
        (sel (scmp .gt .s (shrs (shl x 8) 5) (paramW 800))
          (sel (scmp .gt .s (shrs (shl x 8) 6) (paramW 800)) (i32 1) (i32 2))
        (i32 4)) (i32 8)) (i32 16)) heads)
    (hB : B = mul32 C x)
    (hpc : t.pc = 308) (hflt : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hst : StartRegs p L g w t) (hch : t.regs 7170 = some (w32 ch))
    (hba : t.regs 7144 = some (w32 (paramW p.batch))) (hhe : t.regs 7136 = some (w32 heads))
    (hcta : t.regs 1072 = some (w32 cta)) (h19 : t.regs 1079 = some (w32 r19))
    (hpv : t.regs 7167 = some (w32 pv)) (hk : t.regs 7154 = some (w32 (paramW 800))) :
    ∃ t1, execPath Assumptions.all L g (Paths1.path_entry_79.take 17)
        (PTX.next (setReg t 1754 (w32 x))) = some t1 ∧
      t1.pc = 326 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      StartRegs p L g w t1 ∧ t1.regs 7170 = some (w32 ch) ∧
      t1.regs 7144 = some (w32 (paramW p.batch)) ∧ t1.regs 7136 = some (w32 heads) ∧
      t1.regs 1754 = some (w32 x) ∧ t1.regs 1756 = some (w32 A) ∧
      t1.regs 1766 = some (w32 C) ∧ t1.regs 1767 = some (w32 B) ∧
      t1.regs 1073 = some (w32 la) ∧ t1.regs 64 = some (.pred sk) := by
  subst hA hB hC
  obtain ⟨t0, hx0, hpc0, hflt0, hsub0, hacc0, hst0, hch0, hba0, hhe0, hx_0, h56_0,
    h65_0, hla0, hsk0⟩ := sS_tF_st1a (x := x) hla hsk hpc hflt hsub hacc hst hch hba hhe hcta
      h19 hpv hk
  obtain ⟨t1, hx1b, hrest⟩ := sS_tF_st1b hpc0 hflt0 hsub0 hacc0 hst0 hch0 hba0 hhe0 hx_0 h56_0
    h65_0 hla0 hsk0
  refine ⟨t1, ?_, hrest⟩
  have hsp : Paths1.path_entry_79.take 17 =
      Paths1.path_entry_79.take 15 ++ (Paths1.path_entry_79.drop 15).take 2 := by rfl
  rw [hsp, execPath_append, hx0, Option.bind_some, hx1b]

private theorem sS_tF_st2 {p : Params} {L : Launch} {g w : Nat} {t1 : TState}
    {x heads ch a b c N2 R D2 la : BitVec 64} {sk : Bool}
    (hN2 : N2 = sub32 a (mul32 (fdiv a b) b)) (hR : R = mul32 (fdiv a b) c)
    (hD2 : D2 = sel (scmp .gt .s (add32 R c) heads) (sub32 heads R) c)
    (hpc1 : t1.pc = 326) (hflt1 : t1.fault = none) (hsub1 : t1.sub = 0) (hacc1 : t1.acc = [])
    (hst1 : StartRegs p L g w t1) (hch1 : t1.regs 7170 = some (w32 ch))
    (hba1 : t1.regs 7144 = some (w32 (paramW p.batch))) (hhe1 : t1.regs 7136 = some (w32 heads))
    (hx_1 : t1.regs 1754 = some (w32 x)) (h56_1 : t1.regs 1756 = some (w32 a))
    (h66_1 : t1.regs 1766 = some (w32 c)) (h67_1 : t1.regs 1767 = some (w32 b))
    (hla1 : t1.regs 1073 = some (w32 la)) (hsk1 : t1.regs 64 = some (.pred sk)) :
    ∃ t2, execPath Assumptions.all L g ((Paths1.path_entry_79.drop 18).take 14)
          (PTX.next (setReg t1 1768 (w32 (sdiv a b)))) = some t2 ∧
        t2.pc = 341 ∧ t2.fault = none ∧ t2.sub = 0 ∧ t2.acc = [] ∧
        StartRegs p L g w t2 ∧ t2.regs 7170 = some (w32 ch) ∧
        t2.regs 7144 = some (w32 (paramW p.batch)) ∧
        t2.regs 1754 = some (w32 x) ∧ t2.regs 1774 = some (w32 N2) ∧
        t2.regs 1775 = some (w32 R) ∧ t2.regs 1778 = some (w32 D2) ∧
        t2.regs 1073 = some (w32 la) ∧ t2.regs 64 = some (.pred sk) := by
  subst hN2 hR hD2
  let r712 := fdiv a b
  let r714 := sub32 a (mul32 r712 b)
  let r715 := mul32 r712 c
  let r718 := sel (scmp .gt .s (add32 r715 c) heads) (sub32 heads r715) c
  rw [sS_execPath_next_setReg hflt1]
  apply Exists.intro; constructor
  · dsimp only [Paths1.path_entry_79, List.drop, List.take]
    pcc_sel [hpc1, hsub1, hacc1, hhe1, h56_1, h66_1, h67_1, pcc_arith, r32, i32]
  · refine ⟨rfl, rfl, rfl, rfl, sS_start_over hst1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · pcc_post [hch1]
    · pcc_post [hba1]
    · pcc_post [hx_1]
    · simp only [PTX.V5.Tactics.reduceToRegsOver, fdiv, w32,
        r32, i32, pcc_arith, scmp, scmpi, sel, mul32, add32, sub32, xor32,
        sS_trunc32_ite, sS_trunc32_idem, sS_toSigned32_trunc, sS_natCast_ne,
        Nat.reducePow, Nat.reduceMod]
    · simp only [PTX.V5.Tactics.reduceToRegsOver, fdiv, w32,
        r32, i32, pcc_arith, scmp, scmpi, sel, mul32, add32, xor32,
        sS_trunc32_ite, sS_trunc32_idem, sS_toSigned32_trunc, sS_natCast_ne,
        Nat.reducePow, Nat.reduceMod]
    · simp only [PTX.V5.Tactics.reduceToRegsOver,
        fdiv, w32, r32, i32, pcc_arith, scmp, scmpi, sel, mul32, add32, sub32,
        xor32, sS_trunc32_ite, sS_trunc32_idem, sS_toSigned32_trunc, sS_natCast_ne,
        Nat.reducePow, Nat.reduceMod]
    · pcc_post [hla1]
    · pcc_post [hsk1]


private theorem sS_tF_mid {p : Params} {L : Launch} {g w : Nat} {t2 : TState}
    {x v714 v715 v718 ch : BitVec 64}
    (hpc2 : t2.pc = 341) (hflt2 : t2.fault = none) (hsub2 : t2.sub = 0) (hacc2 : t2.acc = [])
    (hst2 : StartRegs p L g w t2)
    (hch2 : t2.regs 7170 = some (w32 ch))
    (hba2 : t2.regs 7144 = some (w32 (paramW p.batch)))
    (hx_2 : t2.regs 1754 = some (w32 x))
    (h74_2 : t2.regs 1774 = some (w32 v714)) (h75_2 : t2.regs 1775 = some (w32 v715))
    (h78_2 : t2.regs 1778 = some (w32 v718)) :
    ∃ t3, execPath Assumptions.all L g (Paths1.path_entry_79.drop 33 ++
        Paths1.path_entry_80.take 20) (PTX.next (setReg t2 1779 (w32 (sdiv v714 v718)))) =
        some t3 ∧ t3.pc = 375 ∧ t3.fault = none ∧ t3.sub = 0 ∧ t3.acc = [] ∧
      StartRegs p L g w t3 ∧ (∀ r ∈ [7170, 1073, 64], t3.regs r = t2.regs r) ∧
      t3.regs 7168 = some (w32 (add32 x (not32 (fdiv v714 v718)))) ∧
      t3.regs 7169 = some (w32 (sub32 (add32 v714 v715) (mul32 (fdiv v714 v718) v718))) ∧
      t3.regs 102 = some (.pred (!scmp .lt .s ch (paramW p.batch))) ∧
      t3.regs 7296 = some (b64 16) ∧
      t3.regs 1081 = some (w32 (andi (shru (tidW L g) 3) 7)) ∧
      t3.regs 1082 = some (w32 (andi (shl (tidW L g) 3) 56)) ∧
      t3.regs 1083 = some (w32 (swz (addi (rowBase L g) 68608))) ∧
      t3.regs 1084 = some (w32 (swz (addi (rowBase L g) 69632))) ∧
      t3.regs 7179 = some (w32 (i32 0)) ∧ t3.regs 7192 = some (w32 (i32 1)) ∧
      t3.regs 7180 = some (w32 (i32 1)) := by
  obtain ⟨-, hsb, htid, -, h16, -⟩ := sS_start_w hst2
  rw [sS_execPath_next_setReg hflt2]
  apply Exists.intro; constructor
  · dsimp only [Paths1.path_entry_79, Paths1.path_entry_80, List.drop, List.take, List.append]
    pcc_sel [hpc2, hsub2, hacc2, hsb, htid, h16, hch2, hba2, hx_2, h74_2, h75_2, h78_2,
      pcc_arith, b64, b32, r32, i32]
  · refine ⟨rfl, rfl, rfl, rfl, sS_start_over hst2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_⟩
    · exact sS_keep (by simp only [List.map_cons, List.map_nil]; decide +kernel)
    · simp only [PTX.V5.Tactics.reduceToRegsOver, fdiv, w32, r32, i32, pcc_arith, scmp, scmpi,
        sel, mul32, add32, not32, xor32, sS_trunc32_ite, sS_trunc32_idem,
        sS_toSigned32_trunc, sS_natCast_ne, Nat.reducePow, Nat.reduceMod]
    · simp only [PTX.V5.Tactics.reduceToRegsOver, fdiv, w32, r32, i32, pcc_arith, scmp, scmpi,
        sel, mul32, add32, sub32, xor32, sS_trunc32_ite, sS_trunc32_idem,
        sS_toSigned32_trunc, sS_natCast_ne, Nat.reducePow, Nat.reduceMod]
    · simp [scmp, PTX.compare, paramW, r32, truncBits]
      exact decide_eq_decide.mpr Iff.rfl
    · simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl
    · simp only [PTX.V5.Tactics.reduceToRegsOver, andi, shru, tidW, r32,
        i32, w32, pcc_arith, show ¬(32 ≤ 3) by decide, ↓reduceIte,
        Nat.reducePow, Nat.reduceMod, BitVec.toNat_ofNat]
    · simp only [PTX.V5.Tactics.reduceToRegsOver, andi, shl, tidW, r32,
        i32, w32, pcc_arith, show ¬(32 ≤ 3) by decide, ↓reduceIte,
        Nat.reducePow, Nat.reduceMod, BitVec.toNat_ofNat, Nat.mod_mod]
    · simp only [PTX.V5.Tactics.reduceToRegsOver, andi, shru, shl, tidW, swz, rowBase, sbW,
        xor32, addi, add32, r32, i32, w32, pcc_arith, show ¬(32 ≤ 3) by decide,
        show ¬(32 ≤ 4) by decide, ↓reduceIte, Nat.reducePow, Nat.reduceMod, BitVec.toNat_ofNat,
        Nat.mod_mod]
    · simp only [PTX.V5.Tactics.reduceToRegsOver, andi, shru, shl, tidW, swz, rowBase, sbW,
        xor32, addi, add32, r32, i32, w32, pcc_arith, show ¬(32 ≤ 3) by decide,
        show ¬(32 ≤ 4) by decide, ↓reduceIte, Nat.reducePow, Nat.reduceMod, BitVec.toNat_ofNat,
        Nat.mod_mod]
    · pcc_post [w32, i32]
    · pcc_post [w32, i32]
    · pcc_post [w32, i32]

private theorem sS_tF_split (P : List (Nat × Instr)) : Paths1.path_entry_79.drop 33 ++
    Paths1.path_entry_80 ++ P = (Paths1.path_entry_79.drop 33 ++ Paths1.path_entry_80.take 20) ++
    (Paths1.path_entry_80.drop 20 ++ P) := by
  simp only [List.append_assoc]
  rw [← List.append_assoc (List.take 20 _), List.take_append_drop]

private theorem sS_tilesF_lt {p : Params} {L : Launch} {g w : Nat}
    {c1 : SchedD} {v : V} {t2 : TState} {x v714 v715 v718 : BitVec 64}
    (hpc2 : t2.pc = 341) (hflt2 : t2.fault = none) (hsub2 : t2.sub = 0) (hacc2 : t2.acc = [])
    (hst2 : StartRegs p L g w t2)
    (hch2 : t2.regs 7170 = some (w32 (chosen c1)))
    (hba2 : t2.regs 7144 = some (w32 (paramW p.batch)))
    (hx_2 : t2.regs 1754 = some (w32 x))
    (h74_2 : t2.regs 1774 = some (w32 v714)) (h75_2 : t2.regs 1775 = some (w32 v715))
    (h78_2 : t2.regs 1778 = some (w32 v718))
    (hla2 : t2.regs 1073 = some (w32 (laneW L g)))
    (hsk2 : t2.regs 64 = some (.pred (skipFirst p L g)))
    (hlt : scmp .lt .s (chosen c1) (paramW p.batch) = true)
    (hcRow : (coords p L g c1).row = add32 x (not32 (fdiv v714 v718)))
    (hcHead : (coords p L g c1).head = sub32 (add32 v714 v715) (mul32 (fdiv v714 v718) v718)) :
    Lands (code p L g w) (Paths1.path_entry_79.drop 33 ++ Paths1.path_entry_80 ++
      Paths1.path_entry_81) (D.mk' .q0 (drain0 { v with sc := c1, co := coords p L g c1 }))
      (PTX.next (setReg t2 1779 (w32 (sdiv v714 v718)))) := by
  obtain ⟨t3, hx3, hpc3, hf3, hs3, ha3, hst3, hk3, hrow, hhead, h102, h16, h1081, h1082, h1083,
    h1084, -, -, -⟩ := sS_tF_mid hpc2 hflt2 hsub2 hacc2 hst2 hch2 hba2 hx_2 h74_2 h75_2 h78_2
  have hch3 := (hk3 7170 (by decide)).trans hch2
  have hla3 := (hk3 1073 (by decide)).trans hla2
  have hsk3 := (hk3 64 (by decide)).trans hsk2
  rw [hlt] at h102
  obtain ⟨-, -, -, -, -, hcuq, -⟩ := sS_start_w hst3
  dsimp only [Lands]
  rw [sS_tF_split, execPath_append, hx3, Option.bind_some, execPath_over hf3]
  apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
  · dsimp only [Paths1.path_entry_80, Paths1.path_entry_81, List.drop]
    simp only [List.cons_append, List.nil_append]
    pcc_sel [hpc3, hs3, ha3, hcuq, hch3, h16, h102, pcc_arith, b64, b32, r32, i32]
  · refine ⟨rfl, rfl, rfl, rfl, sS_start_over hst3, ?_⟩
    simp only [SiteRegs, sS_tilesF_regs, sS_vote_regs, show dstRegAt 376 = 1798 by decide +kernel,
      show dstRegAt 377 = 103 by decide +kernel]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (try simp only [PTX.V5.Tactics.reduceToRegsOver])
    · rw [hcRow]; exact hrow
    · rw [hcHead]; exact hhead
    · exact hch3
    · simp only [wideS, chosen, popc, add32, r32, i32, pcc_arith, Nat.reducePow, Nat.reduceMul,
        Nat.reduceMod, sS_trunc32_idem, Core.truncBits_64]
    · simp only [addrS, chosen, popc, add32, r32, i32, pcc_arith, Nat.reducePow, Nat.reduceMul,
        Nat.reduceMod, sS_trunc32_idem, Core.truncBits_64]
    · exact h16
    · simp only [MemExt.extendBits, chosen, popc, add32, r32, pcc_arith, Nat.reducePow,
        sS_trunc32_idem]
    · exact h1081
    · exact h1082
    · exact h1083
    · exact h1084
    · exact hla3
    · exact hsk3
    · pcc_post [b32, b64]
    · decide

private theorem sS_tilesF_ge {p : Params} {L : Launch} {g w : Nat}
    {c1 : SchedD} {v : V} {t2 : TState} {x v714 v715 v718 : BitVec 64}
    (hpc2 : t2.pc = 341) (hflt2 : t2.fault = none) (hsub2 : t2.sub = 0) (hacc2 : t2.acc = [])
    (hst2 : StartRegs p L g w t2)
    (hch2 : t2.regs 7170 = some (w32 (chosen c1)))
    (hba2 : t2.regs 7144 = some (w32 (paramW p.batch)))
    (hx_2 : t2.regs 1754 = some (w32 x))
    (h74_2 : t2.regs 1774 = some (w32 v714)) (h75_2 : t2.regs 1775 = some (w32 v715))
    (h78_2 : t2.regs 1778 = some (w32 v718))
    (hlt : scmp .lt .s (chosen c1) (paramW p.batch) = false) :
    Lands (code p L g w) (Paths1.path_entry_79.drop 33 ++ Paths1.path_entry_80 ++
      Paths1.path_entry_408) (D.mk' (.dw 0) (drain0 { v with sc := c1, co := coords p L g c1 }))
      (PTX.next (setReg t2 1779 (w32 (sdiv v714 v718)))) := by
  obtain ⟨t3, hx3, hpc3, hf3, hs3, ha3, hst3, -, -, -, h102, -, -, -, -, -, h7179, h7192,
    h7180⟩ := sS_tF_mid hpc2 hflt2 hsub2 hacc2 hst2 hch2 hba2 hx_2 h74_2 h75_2 h78_2
  rw [hlt] at h102
  obtain ⟨hw, hsb, -⟩ := sS_start_w hst3
  dsimp only [Lands]
  rw [sS_tF_split, execPath_append, hx3, Option.bind_some, execPath_over hf3]
  apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
  · dsimp only [Paths1.path_entry_80, Paths1.path_entry_408, List.drop]
    simp only [List.cons_append, List.nil_append]
    pcc_sel [hpc3, hs3, ha3, hw, hsb, h102, h7179, pcc_arith, b64, b32, r32, i32]
  · refine ⟨rfl, rfl, rfl, rfl, sS_start_over hst3, ?_⟩
    simp only [SiteRegs, RingRegs, sS_tilesF_regs, sS_vote_regs]
    pcc_post [h7179, h7192, h7180, pcc_arith, emptyAt, not14, warpW, sbW, add32, addi, shl,
      scmpi, PTX.compare, r32, i32, w32, b32, BitVec.toNat_ofNat, ge_iff_le,
      show ¬(32 ≤ 3) by decide, ↓reduceIte]

private theorem sS_tF_next {p : Params} {L : Launch} {g w : Nat} {v : V} {e : Event} {a : Value}
    {bb cc : Nat} {x : BitVec 64} {ok : Bool}
    (he : e = ⟨Shard1.pc_shfl_18, .shfl .idx a bb cc (.bits 32 x) ok⟩) :
    (code p L g w).next ⟨.tiles false, v, 0⟩ e =
      (afterTiles p L g ⟨.tiles false, v, 0⟩ x).map some := by
  subst he; rfl

private theorem sS_tF_after {p : Params} {L : Launch} {g : Nat} {v : V} {x : BitVec 64}
    {c1 : SchedD}
    (hc1 : c1 = { v.sc with nt := x }) :
    afterTiles p L g ⟨.tiles false, v, 0⟩ x =
       if divOk (coords p L g c1).n1 (coords p L g c1).d1 then
         if divOk (coords p L g c1).n2 (coords p L g c1).d2 then
           some (D.ite (scmp .lt .s (chosen c1) (paramW p.batch))
             (D.mk' .q0 (drain0 { v with sc := c1, co := coords p L g c1 }))
             (D.mk' (.dw 0) (drain0 { v with sc := c1, co := coords p L g c1 })))
         else none
       else none := by
  subst hc1; rfl

private theorem sS_tilesF {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.tiles false, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  refine sAt_of_post Shard1.code_shfl_18 rfl rfl ?_
  intro t e u hat hinv hf
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  subst hk0
  obtain ⟨hpc, hflt, hsub, hacc, hst, hlane, hheads, h1079, htl, hpop, hch, hpv, hba, hk800,
    hsk⟩ := hat
  simp only [sS_vote_regs] at hlane hheads h1079 htl hpop hch hpv hba hk800 hsk
  simp only [Site.pc, Bool.false_eq_true, ↓reduceIte] at hpc
  simp only [accOf] at hacc
  obtain ⟨-, -, -, hcta, -⟩ := sS_start_w hst
  have hva : readValue L g t 32 (.reg 7162) = .ok (w32 v.sc.tl) := by
    simp [readValue, readReg, htl, pure, Except.pure]
  have hvb : readBits L g t 32 (.reg 1080) = .ok (truncBits 32 (popc v.sc.bal)) := by
    simp [readBits, readReg, hpop, w32, bind, Except.bind, pure, Except.pure]
  obtain ⟨recv, ok, he, hu⟩ := site_shfl_idx (p := none) Shard1.code_shfl_18
    Shard1.code_shfl_18 sS_mask32 (by decide) hb32 hva rfl hvb
    (readBits_imm (n := 31) (by decide)) hf
  obtain rfl := Option.some.inj hu
  cases recv with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      have hn := sS_tF_next (p := p) (L := L) (g := g) (w := w) (v := v) he
      obtain ⟨c1, hc1⟩ : ∃ c1 : SchedD, c1 = { v.sc with nt := x } := ⟨_, rfl⟩
      rw [sS_tF_after hc1] at hn
      obtain ⟨C, hC⟩ : ∃ C, C = min32 (sel (scmp .gt .s (shrs (shl x 8) 3) (paramW 800))
          (sel (scmp .gt .s (shrs (shl x 8) 4) (paramW 800))
            (sel (scmp .gt .s (shrs (shl x 8) 5) (paramW 800))
              (sel (scmp .gt .s (shrs (shl x 8) 6) (paramW 800)) (i32 1) (i32 2))
            (i32 4)) (i32 8)) (i32 16)) (headsW p) := ⟨_, rfl⟩
      have hR : ∃ R, R = mul32 (fdiv (coords p L g c1).n1 (coords p L g c1).d1) C :=
        ⟨_, rfl⟩
      obtain ⟨R, hR⟩ := hR
      obtain ⟨t1, hx1, hpc1, hflt1, hsub1, hacc1, hst1, hch1, hba1, hhe1, hx_1, h56_1, h66_1,
        h67_1, hla1, hsk1⟩ := sS_tF_st1 hlane hsk (x := x) (A := (coords p L g c1).n1)
          (B := (coords p L g c1).d1)
          (C := C) (by rw [hc1]; rfl) hC (by rw [hc1, hC]; rfl) hpc hflt (by simpa using hsub)
          hacc hst hch hba hheads hcta h1079 hpv hk800
      have hch' : chosen c1 = chosen v.sc := by rw [hc1]
      have ha1 : readBits L g t1 32 (.reg 1756) = .ok (r32 (coords p L g c1).n1) := by
        simp [readBits, readReg, h56_1, w32, r32, bind, Except.bind, pure, Except.pure]
      have hb1' : readBits L g t1 32 (.reg 1767) = .ok (r32 (coords p L g c1).d1) := by
        simp [readBits, readReg, h67_1, w32, r32, bind, Except.bind, pure, Except.pure]
      cases hd1 : divOk (coords p L g c1).n1
          (coords p L g c1).d1 with
      | false =>
        obtain ⟨f1, hf1⟩ := sS_intDiv_of_divOk_false hd1
        rw [hd1] at hn
        exact sS_post_dead_div hn
          (sS_execPath_take_ok Paths1.path_entry_79_ok) hx1
          (sS_code_of_getElem Paths1.path_entry_79_ok (i := 17) (by decide))
          hpc1 hflt1 (by decide) ha1 hb1' hf1
      | true =>
        obtain ⟨q1, hq1, hq1'⟩ := sS_intDiv_of_divOk_true hd1
        rw [hd1] at hn
        have hdiv1 : execPath Assumptions.all L g [Paths1.path_entry_79[17]] t1 =
            some (PTX.next (setReg t1 1768
              (w32 (sdiv (coords p L g c1).n1
                (coords p L g c1).d1)))) := by
          have h17 : Paths1.path_entry_79[17] =
              (326, ⟨none, .int ⟨.div, .int .s 32, false, [some 1768],
                [.reg 1756, .reg 1767]⟩⟩) := rfl
          rw [h17, execPath_core_eq (by decide)]
          simp only [execPath, hpc1, ↓reduceIte]
          rw [sS_execInstr_div_s32_ok hflt1 rfl ha1 hb1' hq1, hq1']
          rfl
        obtain ⟨t2, hx2, hpc2, hflt2, hsub2, hacc2, hst2, hch2, hba2, hx_2, h74_2, h75_2,
          h78_2, hla2, hsk2⟩ := sS_tF_st2 (N2 := (coords p L g c1).n2)
            (D2 := (coords p L g c1).d2) (R := R)
            (by rw [hc1]; rfl) hR (by rw [hR, hC, hc1]; rfl) hpc1 hflt1 hsub1 hacc1 hst1 hch1
            hba1 hhe1 hx_1 h56_1 h66_1 h67_1 hla1 hsk1
        have hx12 : execPath Assumptions.all L g (Paths1.path_entry_79.take 32)
            (PTX.next (setReg t 1754 (w32 x))) = some t2 := by
          have hsp : Paths1.path_entry_79.take 32 =
              Paths1.path_entry_79.take 17 ++ [Paths1.path_entry_79[17]] ++
              (Paths1.path_entry_79.drop 18).take 14 := by rfl
          rw [hsp, execPath_append, execPath_append, hx1, Option.bind_some, hdiv1,
            Option.bind_some]
          exact hx2
        have ha2 : readBits L g t2 32 (.reg 1774) =
            .ok (r32 (coords p L g c1).n2) := by
          simp [readBits, readReg, h74_2, w32, r32, bind, Except.bind, pure, Except.pure]
        have hb2' : readBits L g t2 32 (.reg 1778) =
            .ok (r32 (coords p L g c1).d2) := by
          simp [readBits, readReg, h78_2, w32, r32, bind, Except.bind, pure, Except.pure]
        cases hd2 : divOk (coords p L g c1).n2
            (coords p L g c1).d2 with
        | false =>
          obtain ⟨f2, hf2⟩ := sS_intDiv_of_divOk_false hd2
          rw [hd2] at hn
          exact sS_post_dead_div hn
            (sS_execPath_take_ok Paths1.path_entry_79_ok) hx12
            (sS_code_of_getElem Paths1.path_entry_79_ok (i := 32) (by decide))
            hpc2 hflt2 (by decide) ha2 hb2' hf2
        | true =>
          obtain ⟨q2, hq2, hq2'⟩ := sS_intDiv_of_divOk_true hd2
          rw [hd2] at hn
          have hdiv2 : execPath Assumptions.all L g [Paths1.path_entry_79[32]] t2 =
              some (PTX.next (setReg t2 1779
                (w32 (sdiv (coords p L g c1).n2
                  (coords p L g c1).d2)))) := by
            have h32 : Paths1.path_entry_79[32] =
                (341, ⟨none, .int ⟨.div, .int .s 32, false, [some 1779],
                  [.reg 1774, .reg 1778]⟩⟩) := rfl
            rw [h32, execPath_core_eq (by decide)]
            simp only [execPath, hpc2, ↓reduceIte]
            rw [sS_execInstr_div_s32_ok hflt2 rfl ha2 hb2' hq2, hq2']
            rfl
          have hsplit : Paths1.path_entry_79 =
              Paths1.path_entry_79.take 32 ++ [Paths1.path_entry_79[32]] ++
              Paths1.path_entry_79.drop 33 := by rfl
          by_cases hlt : scmp .lt .s (chosen c1) (paramW p.batch) = true
          · rw [hlt] at hn
            refine .lands (path := Paths1.path_entry_79 ++ Paths1.path_entry_80 ++
                Paths1.path_entry_81) hn
              (Step.checkCodeTable_append
                (Step.checkCodeTable_append Paths1.path_entry_79_ok Paths1.path_entry_80_ok)
                Paths1.path_entry_81_ok) ?_
            obtain ⟨t3, hx3, hat3, hinv3⟩ :=
              sS_tilesF_lt (v := v) hpc2 hflt2 hsub2 hacc2 hst2 (hch' ▸ hch2) hba2 hx_2
                h74_2 h75_2 h78_2 hla2 hsk2 hlt (by rw [hc1]; rfl) (by rw [hR, hC, hc1]; rfl)
            refine ⟨t3, ?_, hat3, hinv3⟩
            rw [hsplit, List.append_assoc, List.append_assoc, List.append_assoc,
              execPath_append, hx12, Option.bind_some, execPath_append, hdiv2, Option.bind_some]
            simpa [List.append_assoc] using hx3
          · have hlt' : scmp .lt .s (chosen c1) (paramW p.batch) = false :=
              Bool.eq_false_iff.mpr hlt
            rw [hlt'] at hn
            refine .lands (path := Paths1.path_entry_79 ++ Paths1.path_entry_80 ++
                Paths1.path_entry_408) hn
              (Step.checkCodeTable_append
                (Step.checkCodeTable_append Paths1.path_entry_79_ok Paths1.path_entry_80_ok)
                Paths1.path_entry_408_ok) ?_
            obtain ⟨t3, hx3, hat3, hinv3⟩ :=
              sS_tilesF_ge (v := v) hpc2 hflt2 hsub2 hacc2 hst2 (hch' ▸ hch2) hba2 hx_2
                h74_2 h75_2 h78_2 hlt'
            refine ⟨t3, ?_, hat3, hinv3⟩
            rw [hsplit, List.append_assoc, List.append_assoc, List.append_assoc,
              execPath_append, hx12, Option.bind_some, execPath_append, hdiv2, Option.bind_some]
            simpa [List.append_assoc] using hx3
    · exact .stop (by simp [code, succ, he, hbw])
  | _ => exact .stop (by simp [code, succ, he])


private theorem stepAt_tiles {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {l : Bool} {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.tiles l, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hp19 := sS_lParam19 hp
  cases l with
  | true =>
    refine sAt_of_post Shard1.code_shfl_226 rfl rfl ?_
    intro t e u hat hinv hf
    have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
    subst hk0
    obtain ⟨hpc, hflt, hsub, hacc, hst, ⟨hslot, hpar⟩, hqp, htl, hpop⟩ := hat
    simp only [sS_vote_regs] at hslot hpar hqp htl hpop
    simp only [accOf] at hacc
    have hva : readValue L g t 32 (.reg 7187) = .ok (w32 v.sc.tl) := by
      simp [readValue, readReg, htl, pure, Except.pure]
    have hvb : readBits L g t 32 (.reg 1177) = .ok (truncBits 32 (popc v.sc.bal)) := by
      simp [readBits, readReg, hpop, w32, bind, Except.bind, pure, Except.pure]
    obtain ⟨recv, ok, he, hu⟩ := site_shfl_idx (p := none) Shard1.code_shfl_226
      Shard1.code_shfl_226 sS_mask32 (by decide) hb32 hva rfl hvb
      (readBits_imm (n := 31) (by decide)) hf
    obtain rfl := Option.some.inj hu
    cases recv with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        exact .lands (C := code p L g w) (d' := D.mk' (.dw 0) v)
          (by simp [code, succ, he]) Paths1.path_entry_408_ok
          (sS_tilesT_post (by simpa [Site.pc] using hpc) hflt (by simpa using hsub) hacc hst
            hslot hpar hqp)
      · exact .stop (by simp [code, succ, he, hbw])
    | _ => exact .stop (by simp [code, succ, he])
  | false => exact sS_tilesF hp


private theorem stepAt_pre {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {l : Bool} {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.pre l, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hp19 := sS_lParam19 hp
  have hp22 := sS_lParam22 hp
  cases l with
  | false =>
    refine sAt_of_post Shard1.code_shfl_17 rfl rfl ?_
    intro t e u hat hinv hf
    have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
    subst hk0
    obtain ⟨hpc, hflt, hsub, hacc, hst, hlane, hheads, h1079, htl, hpre, hpop, hpop1, hch,
      hsk⟩ := hat
    simp only [sS_vote_regs] at hlane hheads h1079 htl hpre hpop hpop1 hch hsk
    simp only [Site.pc, Bool.false_eq_true, ↓reduceIte] at hpc
    simp only [accOf] at hacc
    have hva : readValue L g t 32 (.reg 7163) = .ok (w32 (prefixD L g v.sc)) := by
      simp [readValue, readReg, hpre, pure, Except.pure]
    have hvb : readBits L g t 32 (.reg 1752) = .ok (truncBits 32 (addi (popc v.sc.bal) (-1))) := by
      simp [readBits, readReg, hpop1, w32, bind, Except.bind, pure, Except.pure]
    obtain ⟨recv, ok, he, hu⟩ := site_shfl_idx (p := none) Shard1.code_shfl_17
      Shard1.code_shfl_17 sS_mask32 (by decide) hb32 hva rfl hvb
      (readBits_imm (n := 31) (by decide)) hf
    obtain rfl := Option.some.inj hu
    cases recv with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        refine .lands (path := Paths1.path_entry_77 ++ Paths1.path_entry_78)
          (C := code p L g w) (d' := D.mk' (.tiles false)
            { v with sc := { v.sc with pv := mul32 x (headsW p) } })
          (by simp [code, succ, he, word32])
          (Step.checkCodeTable_append Paths1.path_entry_77_ok Paths1.path_entry_78_ok) ?_
        dsimp only [Lands]
        rw [sS_execPath_next_setReg hflt]
        apply Exists.intro; refine ⟨?_, ?_, ?_⟩
        · dsimp only [Paths1.path_entry_77, Paths1.path_entry_78, List.append]
          pcc_sel [hpc, hsub, hacc, hheads, hp19, hp22, pcc_arith, r32, i32]
        · refine ⟨rfl, rfl, rfl, rfl, sS_start_over hst, ?_⟩
          simp only [SiteRegs, sS_vote_regs]
          pcc_post [hlane, hheads, h1079, htl, hpop, hch, hsk, pcc_arith, mul32, headsW, paramW,
            r32, i32, w32, BitVec.toNat_ofNat]
        · exact .inl rfl
      · exact .stop (by simp [code, succ, he, word32, hbw])
    | _ => exact .stop (by simp [code, succ, he, word32])
  | true =>
    refine sAt_of_post Shard1.code_shfl_225 rfl rfl ?_
    intro t e u hat hinv hf
    have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
    subst hk0
    obtain ⟨hpc, hflt, hsub, hacc, hst, ⟨hslot, hpar⟩, hqp, htl, hpre, hpop, hpop1⟩ := hat
    simp only [sS_vote_regs] at hslot hpar hqp htl hpre hpop hpop1
    simp only [accOf] at hacc
    have hva : readValue L g t 32 (.reg 7188) = .ok (w32 (prefixD L g v.sc)) := by
      simp [readValue, readReg, hpre, pure, Except.pure]
    have hvb : readBits L g t 32 (.reg 2285) = .ok (truncBits 32 (addi (popc v.sc.bal) (-1))) := by
      simp [readBits, readReg, hpop1, w32, bind, Except.bind, pure, Except.pure]
    obtain ⟨recv, ok, he, hu⟩ := site_shfl_idx (p := none) Shard1.code_shfl_225
      Shard1.code_shfl_225 sS_mask32 (by decide) hb32 hva rfl hvb
      (readBits_imm (n := 31) (by decide)) hf
    obtain rfl := Option.some.inj hu
    cases recv with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        refine .here (C := code p L g w) (d' := D.mk' (.tiles true) v)
          (by simp [code, succ, he, word32]) ?_ (.inl rfl)
        refine ⟨by simp only [PTX.next, setReg, hpc, Site.pc]; rfl,
          by simp [PTX.next, setReg, hflt], by simp [PTX.next, setReg, hsub],
          by simp [PTX.next, setReg, hacc, accOf],
          startRegs_frame hst (fun r hr => by
            simp only [PTX.next, setReg, Function.update]
            have : r ≠ 2286 := by revert hr r; decide +kernel
            simp [this]), ?_⟩
        simp only [SiteRegs, RingRegs, sS_vote_regs]
        pcc_post [hslot, hpar, hqp, htl, hpop, PTX.next, setReg, Function.update]
      · exact .stop (by simp [code, succ, he, word32, hbw])
    | _ => exact .stop (by simp [code, succ, he, word32])


private theorem sS_fires_load32_cont {L : Launch} {g pc d r bw : Nat} {off : Int} {a : MemAccess}
    {t u : TState} {e : Event} {bv : BitVec 64}
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem a)) e (some u))
    (hsub : t.sub = 0) (hacc : t.acc = []) (hr : t.regs r = some (.bits 64 bv))
    (hrule : a.rule = some .threadAccess := by rfl)
    (hsp : a.locSpace? = some .global := by rfl)
    (hbase : a.addr.base = .reg r bw := by rfl)
    (hkind : a.kind = .load := by rfl)
    (hsem : a.sem = .weak := by rfl)
    (hnc : a.nc = false := by rfl)
    (hoff : a.addr.off = off := by rfl)
    (hd : a.regs = [d] := by rfl)
    (hw : a.elem.width = 32 := by rfl) :
    ∃ bs, e.kind = .rd (wordAcc (truncBits 64 bv + BitVec.ofInt 64 off).toNat) bs ∧
      (match rebuild 3 bs with
       | .ok v => u = PTX.next (setReg t d v)
       | .error f => u = { t with fault := some f }) := by
  simp only [eventTmpl] at hf
  rw [memTmpl_direct_weakLoad hrule hsp hbase hkind hsem, hnc, hoff, hd] at hf
  simp only [loadTmpl, hsub, bind, Except.bind, pure, Except.pure,
    effAddr, elemAcc, readBits, readReg, hr, hw, Nat.reduceDiv, List.length_singleton,
    Nat.mul_zero, Nat.mul_one, Bool.false_eq_true, ↓reduceIte,
    show ¬((4 : Nat) = 0) by decide, false_or] at hf
  by_cases hal : (truncBits 64 bv + BitVec.ofInt 64 off).toNat % 4 ≠ 0
  · rw [sS_if_pos hal] at hf
    simp only [Fires] at hf
    cases hf.2
  · rw [sS_if_neg hal] at hf
    simp only [Fires] at hf
    obtain ⟨bs, -, he, hu⟩ := hf
    refine ⟨bs, by rw [he]; rfl, ?_⟩
    cases hrb : rebuild 3 bs with
    | ok v =>
      simp only [afterLoad, hrb, hsub, hacc, List.nil_append, List.length_singleton,
        Nat.zero_add, Nat.lt_irrefl, ↓reduceIte, setRegs, setReg, Option.some.injEq] at hu
      rcases t with ⟨tpc, tregs, tcf, tsub, tacc, tflt⟩
      simp only at hsub hacc hu ⊢; subst hsub; subst hacc; exact hu
    | error f =>
      simp only [afterLoad, hrb, Option.some.injEq] at hu
      exact hu

private theorem sS_req_regs :
    dstRegAt 381 = 1799 ∧ dstRegAt 383 = 1085 ∧ dstRegAt 384 = 7516 ∧ dstRegAt 180 = 1073 ∧
    dstRegAt 193 = 64 ∧ dstRegAt 376 = 1798 ∧ dstRegAt 377 = 103 := by
  decide +kernel

private theorem stepAt_q0 {p : Params} {L : Launch} {g w : Nat}
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.q0, v, k⟩ := by
  refine sAt_of_post Shard1.code_load_2 rfl rfl ?_
  intro t e u hat hinv hf
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  subst hk0
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  simp only [accOf] at hacc
  have haddr : t.regs 7515 = some (addrS p.cuQBase (chosen v.sc)) := by
    have := hsr.2.2.2.2.1; simp only [sS_tilesF_regs] at this; exact this
  dsimp only [Shard1.instr_load_2] at hf
  obtain ⟨bs, he, hcont⟩ := sS_fires_load32_cont hf (by simpa using hsub) hacc haddr
  cases hrb : rebuild 3 bs with
  | error f =>
    rw [hrb] at hcont
    exact .fault (by simp [code, succ, he, hrb]) (by rw [hcont])
  | ok val =>
    rw [hrb] at hcont; subst hcont
    cases val with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        refine .here (C := code p L g w) (d' := D.mk' .q1 { v with sc := { v.sc with c0 := x } })
          (by simp [code, succ, he, hrb, word32]) ?_ (.inl rfl)
        refine ⟨by simp only [PTX.next, setReg, hpc, Site.pc],
          by simp [PTX.next, setReg, hflt], by simp [PTX.next, setReg, hsub],
          by simp [PTX.next, setReg, hacc, accOf],
          startRegs_frame hst (fun r hr => by
            simp only [PTX.next, setReg, Function.update]
            have : r ≠ 1799 := by revert hr r; decide +kernel
            simp [this]), ?_⟩
        simp only [SiteRegs, sS_tilesF_regs, sS_req_regs] at hsr ⊢
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hsr
        pcc_post [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, chosen,
          PTX.next, setReg, Function.update]
      · exact .stop (by simp [code, succ, he, hrb, word32, hbw])
    | _ => exact .stop (by simp [code, succ, he, hrb, word32])

private theorem stepAt_q1 {p : Params} {L : Launch} {g w : Nat}
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.q1, v, k⟩ := by
  refine sAt_of_post Shard1.code_load_3 rfl rfl ?_
  intro t e u hat hinv hf
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  subst hk0
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  simp only [accOf] at hacc
  simp only [SiteRegs, sS_tilesF_regs, sS_req_regs] at hsr
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := hsr
  simp only [Site.pc] at hpc
  obtain ⟨-, -, -, -, -, -, hukb⟩ := sS_start_w hst
  dsimp only [Shard1.instr_load_3] at hf
  obtain ⟨bs, he, hcont⟩ := sS_fires_load32_cont hf (by simpa using hsub) hacc h5
  cases hrb : rebuild 3 bs with
  | error f =>
    rw [hrb] at hcont
    exact .fault (by simp [code, succ, he, hrb]) (by rw [hcont])
  | ok val =>
    rw [hrb] at hcont; subst hcont
    cases val with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        refine .lands (C := code p L g w) (d' := D.mk' .uk { v with sc := { v.sc with c1 := x } })
          (by simp [code, succ, he, hrb, word32]) Paths1.path_entry_82_ok ?_
        dsimp only [Lands]
        rw [sS_execPath_next_setReg hflt]
        apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
        · dsimp only [Paths1.path_entry_82]
          pcc_sel [hpc, hsub, hacc, h6, h4, hukb, pcc_arith, r32, i32, b64]
        · refine ⟨rfl, rfl, rfl, rfl, sS_start_over hst, ?_⟩
          simp only [SiteRegs, sS_tilesF_regs, sS_req_regs]
          pcc_post [h1, h2, h3, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, pcc_arith,
            chosen,
            addrS, wideS,
            sub32, r32, i32, w32, b64, Nat.reduceMul, Core.truncBits_64]
      · exact .stop (by simp [code, succ, he, hrb, word32, hbw])
    | _ => exact .stop (by simp [code, succ, he, hrb, word32])


private theorem sS_ofNat64_mod (n : Nat) :
    BitVec.ofNat 64 (n % 18446744073709551616) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; simp

private def sS_ukK1 : List Nat := startRegList ++ [1086, 1801, 1085, 1081, 1082, 1083, 1084, 7168,
  7169, 7170, 7296,
  7297, 1799, 1087, 1798, 1073, 64, 7494, 7492, 7498, 7496, 7295, 7294]

private theorem sS_ukS1 {L : Launch} {g : Nat} {t : TState}
    (hpc : t.pc = 415) (hflt : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    {head rd9 : BitVec 64} {ptb pts : Nat}
    (h7169 : t.regs 7169 = some (w32 head)) (h9534 : t.regs 9534 = some (b64 0))
    (h1059 : t.regs 1059 = some (.bits 16 4)) (h7505 : t.regs 7505 = some (b64 pts))
    (h7297 : t.regs 7297 = some (w64 rd9)) (h7504 : t.regs 7504 = some (b64 ptb)) :
    let r748 := add32 (mulhi head 715827883) (shru (mulhi head 715827883) 31)
    let p109 := scmpi .lt .s head 0 && scmp .ne .b head (mul32 r748 (i32 6))
    ∃ t1, execPath Assumptions.all L g (Paths1.path_entry_91.take 17) t = some t1 ∧
      t1.pc = 432 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      (∀ r ∈ sS_ukK1, t1.regs r = t.regs r) ∧
      t1.regs 1811 = some (w32 (add32 r748 (sel p109 (i32 (-1)) (i32 0)))) ∧
      t1.regs 7520 = some (w64 1) ∧ t1.regs 108 = some (.pred true) ∧
      t1.regs 1044 = some (.bits 16 3) ∧
      t1.regs 7299 = some (w64 (add64 (BitVec.ofNat 64 ptb)
        (shl64 (mul64 (BitVec.ofNat 64 pts) rd9) 2))) := by
  intro r748 p109
  rw [execPath_over hflt]
  apply Exists.intro; constructor
  · dsimp only [Paths1.path_entry_91, List.take]
    pcc_sel [hpc, hsub, hacc, h7169, h9534, h1059, h7505, h7297, h7504, pcc_arith, r32, i32,
      b32, b64]
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact sS_keep (by simp only [List.map_cons, List.map_nil]; decide +kernel)
    all_goals pcc_post [r748, p109, add32, mulhi, shru, mul32, scmpi, scmp, sel, i32, w32, w64,
      r32, add64, shl64, mul64, r64, b64, sS_ofNat64_mod, ge_iff_le, Nat.reduceLeDiff,
      ite_false, Nat.cast_inj, ne_eq]
private def sS_ukK2 : List Nat := sS_ukK1 ++ [7299, 7520, 108, 1044]
private def sS_ukK3 : List Nat := sS_ukK2 ++ [7300, 7301]
private def sS_ukK4 : List Nat := sS_ukK3 ++ [1818]
private def sS_ukK5 : List Nat := sS_ukK4 ++ [1820]
private def sS_ukK6 : List Nat := sS_ukK5 ++ [1088]
private def sS_ukK7 : List Nat := sS_ukK6 ++ [1089]
private def sS_ukK8 : List Nat := sS_ukK7 ++ [1090, 1091, 121]
private def sS_ukK9 : List Nat := sS_ukK8 ++ [1092]
private def sS_ukK10 : List Nat := sS_ukK9 ++ [1093, 1094, 1095, 7302, 7172]
private def sS_ukK11 : List Nat := sS_ukK10 ++ [4, 1096, 1097, 7173]

private theorem sS_ukS2 {L : Launch} {g : Nat} {t : TState}
    (hpc : t.pc = 432) (hflt : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    {r751 : BitVec 64} {hsK kb hsV vb : Nat}
    (h1811 : t.regs 1811 = some (w32 r751)) (h7494 : t.regs 7494 = some (b64 hsK))
    (h7492 : t.regs 7492 = some (b64 kb)) (h7498 : t.regs 7498 = some (b64 hsV))
    (h7496 : t.regs 7496 = some (b64 vb)) :
    ∃ t1, execPath Assumptions.all L g ((Paths1.path_entry_91.drop 17).take 7) t = some t1 ∧
      t1.pc = 439 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      (∀ r ∈ sS_ukK2, t1.regs r = t.regs r) ∧
      t1.regs 7300 = some (w64 (add64 (BitVec.ofNat 64 kb)
        (shl64 (mul64 (BitVec.ofNat 64 hsK) (sext r751)) 1))) ∧
      t1.regs 7301 = some (w64 (add64 (BitVec.ofNat 64 vb)
        (shl64 (mul64 (BitVec.ofNat 64 hsV) (sext r751)) 1))) := by
  rw [execPath_over hflt]
  apply Exists.intro; constructor
  · dsimp only [Paths1.path_entry_91, List.take, List.drop]
    pcc_sel [hpc, hsub, hacc, h1811, h7494, h7492, h7498, h7496, pcc_arith, r32, i32, b32, b64]
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · exact sS_keep (by simp only [List.map_cons, List.map_nil]; decide +kernel)
    all_goals pcc_post [sext, cvtIntBits, add32, mul32, i32, w32, w64,
      r32, add64, shl64, mul64, r64, b64, sS_ofNat64_mod, ge_iff_le, Nat.reduceLeDiff,
      ite_false, Nat.cast_inj, ne_eq]

private theorem sS_ukS3 {L : Launch} {g : Nat} {t : TState}
    (hpc : t.pc = 439) (hflt : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    {x : BitVec 64} (h1086 : t.regs 1086 = some (w32 x)) :
    ∃ t1, execPath Assumptions.all L g ((Paths1.path_entry_91.drop 24).take 10) t = some t1 ∧
      t1.pc = 449 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      (∀ r ∈ sS_ukK3, t1.regs r = t.regs r) ∧
      t1.regs 1818 = some (w32 (add32 (cdivS x) (sel (cdivP x) (i32 1) (i32 0)))) := by
  rw [execPath_over hflt]
  apply Exists.intro; constructor
  · dsimp only [Paths1.path_entry_91, List.take, List.drop]
    pcc_sel [hpc, hsub, hacc, h1086, pcc_arith, r32, i32, b32, b64]
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
    · exact sS_keep (by simp only [List.map_cons, List.map_nil]; decide +kernel)
    all_goals pcc_post [cdivS, cdivP, shrs, shru, andi, scmpi, scmp, sel, add32, i32, w32,
      r32, add64, shl64, mul64, r64, b64, sS_ofNat64_mod, ge_iff_le, Nat.reduceLeDiff,
      ite_false, Nat.cast_inj, ne_eq]

private theorem sS_ukS4a {L : Launch} {g : Nat} {t : TState}
    (hpc : t.pc = 449) (hflt : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    {x r741 c01 : BitVec 64} (h1086 : t.regs 1086 = some (w32 x))
    (h1801 : t.regs 1801 = some (w32 r741)) (h1085 : t.regs 1085 = some (w32 c01)) :
    ∃ t1, execPath Assumptions.all L g ((Paths1.path_entry_91.drop 34).take 2) t = some t1 ∧
      t1.pc = 451 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      (∀ r ∈ sS_ukK4, t1.regs r = t.regs r) ∧
      t1.regs 1820 = some (w32 (add32 (add32 r741 x) c01)) := by
  rw [execPath_over hflt]
  apply Exists.intro; constructor
  · dsimp only [Paths1.path_entry_91, List.take, List.drop]
    pcc_sel [hpc, hsub, hacc, h1086, h1801, h1085, pcc_arith, r32, i32, b32, b64]
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
    · exact sS_keep (by simp only [List.map_cons, List.map_nil]; decide +kernel)
    all_goals pcc_post [add32, i32, w32,
      r32, add64, shl64, mul64, r64, b64, sS_ofNat64_mod, ge_iff_le, Nat.reduceLeDiff,
      ite_false, Nat.cast_inj, ne_eq]

private theorem sS_ukAddi {L : Launch} {g : Nat} {t : TState} {pc d s : Nat} {k : Int}
    {r : BitVec 64}
    (hpc : t.pc = pc) (hflt : t.fault = none) (hlt : pc < 1907)
    (hs : t.regs s = some (w32 r)) :
    execPath Assumptions.all L g
      [(pc, ⟨none, .int ⟨.add, .int .s 32, false, [some d], [.reg s, .imm k]⟩⟩)] t =
      some (PTX.next (setReg t d (w32 (addi r k)))) := by
  apply execPath_one_local hpc hflt rfl rfl hlt
  simp [execLocal, Op.rule, IntInstr.rule, execInt, DType.width,
    bind, Except.bind, pure, Except.pure, readBits, readValue, readReg, hs, addi, w32,
    r32, i32]

private theorem sS_ukCdiv {L : Launch} {g : Nat} {t : TState}
    {path : List (Nat × Instr)} (hpath : path = (Paths1.path_entry_91.drop 37).take 10)
    (hpc : t.pc = 452) (hflt : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    {y : BitVec 64} (h1821 : t.regs 1821 = some (w32 y)) :
    ∃ t1, execPath Assumptions.all L g path t = some t1 ∧
      t1.pc = 462 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      (∀ r ∈ sS_ukK5, t1.regs r = t.regs r) ∧
      t1.regs 1828 = some (w32 (add32 (cdivS y) (sel (cdivP y) (i32 1) (i32 0)))) := by
  subst hpath
  rw [execPath_over hflt]
  apply Exists.intro; constructor
  · dsimp only [Paths1.path_entry_91, List.take, List.drop]
    pcc_sel [hpc, hsub, hacc, h1821, pcc_arith, r32, i32, b32, b64]
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
    · exact sS_keep (by simp only [List.map_cons, List.map_nil]; decide +kernel)
    all_goals pcc_post [cdivS, cdivP, shrs, shru, andi, scmpi, scmp, sel, add32, i32, w32,
      r32, add64, shl64, mul64, r64, b64, sS_ofNat64_mod, ge_iff_le, Nat.reduceLeDiff,
      ite_false, Nat.cast_inj, ne_eq]

private theorem sS_ukCdiv2 {L : Launch} {g : Nat} {t : TState}
    {path : List (Nat × Instr)} (hpath : path = (Paths1.path_entry_91.drop 49).take 10)
    (hpc : t.pc = 464) (hflt : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    {y : BitVec 64} (h1829 : t.regs 1829 = some (w32 y)) :
    ∃ t1, execPath Assumptions.all L g path t = some t1 ∧
      t1.pc = 474 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      (∀ r ∈ sS_ukK6, t1.regs r = t.regs r) ∧
      t1.regs 1836 = some (w32 (add32 (cdivS y) (sel (cdivP y) (i32 1) (i32 0)))) := by
  subst hpath
  rw [execPath_over hflt]
  apply Exists.intro; constructor
  · dsimp only [Paths1.path_entry_91, List.take, List.drop]
    pcc_sel [hpc, hsub, hacc, h1829, pcc_arith, r32, i32, b32, b64]
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
    · exact sS_keep (by simp only [List.map_cons, List.map_nil]; decide +kernel)
    all_goals pcc_post [cdivS, cdivP, shrs, shru, andi, scmpi, scmp, sel, add32, i32, w32,
      r32, add64, shl64, mul64, r64, b64, sS_ofNat64_mod, ge_iff_le, Nat.reduceLeDiff,
      ite_false, Nat.cast_inj, ne_eq]


private theorem sS_ukS4c {L : Launch} {g : Nat} {t : TState}
    (hpc : t.pc = 462) (hflt : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    {a b : BitVec 64} (h1818 : t.regs 1818 = some (w32 a)) (h1828 : t.regs 1828 = some (w32 b)) :
    ∃ t1, execPath Assumptions.all L g ((Paths1.path_entry_91.drop 47).take 1) t = some t1 ∧
      t1.pc = 463 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      (∀ r ∈ sS_ukK5, t1.regs r = t.regs r) ∧ t1.regs 1088 = some (w32 (min32 a b)) := by
  rw [execPath_over hflt]
  apply Exists.intro; constructor
  · dsimp only [Paths1.path_entry_91, List.take, List.drop]
    pcc_sel [hpc, hsub, hacc, h1818, h1828, pcc_arith, r32, i32, b32, b64]
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
    · exact sS_keep (by simp only [List.map_cons, List.map_nil]; decide +kernel)
    all_goals pcc_post [min32, sS_min_beq_max, sel, i32, w32,
      r32, add64, shl64, mul64, r64, b64, sS_ofNat64_mod, ge_iff_le, Nat.reduceLeDiff,
      ite_false, Nat.cast_inj, ne_eq]

private theorem sS_ukShl {L : Launch} {g : Nat} {t : TState} {pc d s : Nat} {k : Nat}
    {r : BitVec 64}
    (hpc : t.pc = pc) (hflt : t.fault = none) (hlt : pc < 1907)
    (hs : t.regs s = some (w32 r)) :
    execPath Assumptions.all L g
      [(pc, ⟨none, .int ⟨.shl, .int .b 32, false, [some d], [.reg s, .imm (k : Int)]⟩⟩)] t =
      some (PTX.next (setReg t d (w32 (shl r k)))) := by
  apply execPath_one_local hpc hflt rfl rfl hlt
  simp [execLocal, Op.rule, IntInstr.rule, execInt, DType.width,
    bind, Except.bind, pure, Except.pure, readBits, readReg, hs, shl, w32,
    r32, i32]

private theorem sS_ukS5b {L : Launch} {g : Nat} {t : TState}
    (hpc : t.pc = 474) (hflt : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    {q r758 r28 : BitVec 64} (h1836 : t.regs 1836 = some (w32 q))
    (h1818 : t.regs 1818 = some (w32 r758)) (h1088 : t.regs 1088 = some (w32 r28)) :
    ∃ t1, execPath Assumptions.all L g ((Paths1.path_entry_91.drop 59).take 2) t = some t1 ∧
      t1.pc = 476 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      (∀ r ∈ sS_ukK6, t1.regs r = t.regs r) ∧
      t1.regs 1089 = some (w32 (sub32 (min32 r758 q) r28)) := by
  rw [execPath_over hflt]
  apply Exists.intro; constructor
  · dsimp only [Paths1.path_entry_91, List.take, List.drop]
    pcc_sel [hpc, hsub, hacc, h1836, h1818, h1088, sS_min_beq_max, pcc_arith, r32, i32, b32,
      b64]
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
    · exact sS_keep (by simp only [List.map_cons, List.map_nil]; decide +kernel)
    all_goals pcc_post [min32, sS_min_beq_max, sub32, sel, i32, w32,
      r32, add64, shl64, mul64, r64, b64, sS_ofNat64_mod, ge_iff_le, Nat.reduceLeDiff,
      ite_false, Nat.cast_inj, ne_eq]

private theorem sS_ukS5c {L : Launch} {g : Nat} {t : TState}
    (hpc : t.pc = 476) (hflt : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    {z r28 : BitVec 64} (h1089 : t.regs 1089 = some (w32 z))
    (h1088 : t.regs 1088 = some (w32 r28)) :
    ∃ t1, execPath Assumptions.all L g ((Paths1.path_entry_91.drop 61).take 3) t = some t1 ∧
      t1.pc = 479 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      (∀ r ∈ sS_ukK7, t1.regs r = t.regs r) ∧
      t1.regs 1090 = some (w32 (max32 z (i32 0))) ∧
      t1.regs 121 = some (.pred (scmpi .gt .s r28 0)) ∧
      t1.regs 1091 = some (w32 (addi r28 (-1))) := by
  rw [execPath_over hflt]
  apply Exists.intro; constructor
  · dsimp only [Paths1.path_entry_91, List.take, List.drop]
    rw [execPath_core_eq (by decide +kernel)]
    iterate 3 pcc_unroll_step [hpc, hsub, hacc, h1089, h1088, w32, decide_true, decide_false]
    rfl
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · exact sS_keep (by simp only [List.map_cons, List.map_nil]; decide +kernel)
    all_goals pcc_post [addi, max32, scmpi, scmp, sel, add32, i32, w32,
      r32, add64, shl64, mul64, r64, b64, sS_ofNat64_mod, ge_iff_le, Nat.reduceLeDiff,
      ite_false, Nat.cast_inj, ne_eq]

private theorem sS_ukS6 {L : Launch} {g : Nat} {t : TState}
    (hpc : t.pc = 480) (hflt : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    {r32v a81 a82 : BitVec 64} {p119 : Bool} (h121 : t.regs 121 = some (.pred p119))
    (h1092 : t.regs 1092 = some (w32 r32v)) (h108 : t.regs 108 = some (.pred true))
    (h1044 : t.regs 1044 = some (.bits 16 3)) (h1081 : t.regs 1081 = some (w32 a81))
    (h1082 : t.regs 1082 = some (w32 a82)) (h7520 : t.regs 7520 = some (w64 1)) :
    ∃ t1, execPath Assumptions.all L g (Paths1.path_entry_91.drop 65) t = some t1 ∧
      t1.pc = 488 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      (∀ r ∈ sS_ukK9, t1.regs r = t.regs r) ∧
      t1.regs 1093 = some (w32 (i32 1)) ∧ t1.regs 1094 = some (w32 (i32 3)) ∧
      t1.regs 1095 = some (w32 (or32 (add32 a81 a82) (sel p119 r32v (i32 0)))) ∧
      t1.regs 7302 = some (b64 1) ∧ t1.regs 7172 = some (w32 (i32 0)) ∧
      t1.regs 772 = some (.pred true) := by
  rw [execPath_over hflt]
  apply Exists.intro; constructor
  · dsimp only [Paths1.path_entry_91, List.drop]
    pcc_sel [hpc, hsub, hacc, h121, h1092, h108, h1044, h1081, h1082, h7520, pcc_arith, r32,
      i32, b32, b64]
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact sS_keep (by simp only [List.map_cons, List.map_nil]; decide +kernel)
    all_goals pcc_post [or32, add32, sel, i32, w32,
      r32, add64, shl64, mul64, r64, b64, sS_ofNat64_mod, ge_iff_le, Nat.reduceLeDiff,
      ite_false, Nat.cast_inj, ne_eq]

private theorem sS_ukD1 {L : Launch} {g : Nat} {t : TState}
    (hpc : t.pc = 488) (hflt : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    {r35 x : BitVec 64} (h772 : t.regs 772 = some (.pred true))
    (h7172 : t.regs 7172 = some (w32 (i32 0))) (h1095 : t.regs 1095 = some (w32 r35))
    (h7302 : t.regs 7302 = some (b64 1)) (h1093 : t.regs 1093 = some (w32 (i32 1)))
    (h1094 : t.regs 1094 = some (w32 (i32 3))) (h1086 : t.regs 1086 = some (w32 x)) :
    ∃ t1, execPath Assumptions.all L g (Paths1.path_entry_92.take 12) t = some t1 ∧
      t1.pc = 500 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      (∀ r ∈ sS_ukK10, t1.regs r = t.regs r) ∧
      t1.regs 4 = some (.pred true) ∧
      t1.regs 1096 = some (w32 (add32 r35 (shl (i32 0) 6))) ∧
      t1.regs 1097 = some (w32 (pgIdx (add32 r35 (shl (i32 0) 6)))) ∧
      t1.regs 122 = some (.pred (scmp .ge .s (add32 r35 (shl (i32 0) 6)) x)) ∧
      t1.regs 7173 = some (w32 (i32 0)) := by
  rw [execPath_over hflt]
  apply Exists.intro; constructor
  · dsimp only [Paths1.path_entry_92, List.take]
    pcc_sel [hpc, hsub, hacc, h772, h7172, h1095, h7302, h1093, h1094, h1086, setDst,
      PTX.next, pcc_arith, r32, i32, b32, b64]
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact sS_keep (by simp only [List.map_cons, List.map_nil]; decide +kernel)
    all_goals pcc_post [pgIdx, hiWord, shrur, zext, sub32, add32, shl, scmp, sel, i32, w32,
      r32, add64, shl64, mul64, r64, b64, sS_ofNat64_mod, ge_iff_le, Nat.reduceLeDiff,
      ite_false, Nat.cast_inj, ne_eq]

private theorem sS_ukD2St {L : Launch} {g : Nat} {t : TState}
    (hpc : t.pc = 500) (hflt : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (h122 : t.regs 122 = some (.pred true)) (h7172 : t.regs 7172 = some (w32 (i32 0)))
    (h7295 : t.regs 7295 = some (b64 (L.localBase + 96))) :
    ∃ t1, execPath Assumptions.all L g (Paths1.path_entry_92.drop 12 ++ Paths1.path_entry_94)
        t = some t1 ∧
      t1.pc = 506 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      (∀ r ∈ sS_ukK11, t1.regs r = t.regs r) ∧
      t1.regs 7532 = some (w64 (wideU4 (i32 0))) ∧
      t1.regs 7533 = some (w64 (add64 (lb L 96) (wideU4 (i32 0)))) := by
  rw [execPath_over hflt]
  apply Exists.intro; constructor
  · dsimp only [Paths1.path_entry_92, Paths1.path_entry_94, List.drop]
    simp only [List.cons_append, List.nil_append]
    pcc_sel [hpc, hsub, hacc, h122, h7172, h7295, pcc_arith, r32, i32, b32, b64]
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · exact sS_keep (by simp only [List.map_cons, List.map_nil]; decide +kernel)
    all_goals pcc_post [wideU4, mulWide, lb, add64, i32, w32, w64,
      r32, add64, shl64, mul64, r64, b64, sS_ofNat64_mod, ge_iff_le, Nat.reduceLeDiff,
      ite_false, Nat.cast_inj, ne_eq]

private theorem sS_ukD2Ld {L : Launch} {g : Nat} {t : TState}
    (hpc : t.pc = 500) (hflt : t.fault = none) (_hsub : t.sub = 0) (_hacc : t.acc = [])
    {r1 rd11 : BitVec 64}
    (h122 : t.regs 122 = some (.pred false)) (h1097 : t.regs 1097 = some (w32 r1))
    (h7299 : t.regs 7299 = some (w64 rd11)) :
    ∃ t1, execPath Assumptions.all L g (Paths1.path_entry_92.drop 12 ++ Paths1.path_entry_93)
        t = some t1 ∧
      t1.pc = 503 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      (∀ r ∈ sS_ukK11, t1.regs r = t.regs r) ∧
      t1.regs 7531 = some (w64 (add64 rd11 (wide4 r1))) := by
  rw [execPath_over hflt]
  apply Exists.intro; constructor
  · dsimp only [Paths1.path_entry_92, Paths1.path_entry_93, List.drop]
    simp only [List.cons_append, List.nil_append]
    pcc_sel [hpc, h122, h1097, h7299, pcc_arith, r32, i32, b32, b64]
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
    · exact sS_keep (by simp only [List.map_cons, List.map_nil]; decide +kernel)
    all_goals pcc_post [wide4, mulWide, add64, i32, w32, w64,
      r32, add64, shl64, mul64, r64, b64, sS_ofNat64_mod, ge_iff_le, Nat.reduceLeDiff,
      ite_false, Nat.cast_inj, ne_eq]

private theorem sS_mem {K : List Nat} {t t' : TState} (h : ∀ r ∈ K, t'.regs r = t.regs r) {r : Nat}
    (hr : r ∈ K) : t'.regs r = t.regs r := h r hr

private theorem sS_path91_split : Paths1.path_entry_91 =
    Paths1.path_entry_91.take 17 ++ (Paths1.path_entry_91.drop 17).take 7 ++
    (Paths1.path_entry_91.drop 24).take 10 ++ (Paths1.path_entry_91.drop 34).take 2 ++
    (Paths1.path_entry_91.drop 36).take 1 ++ (Paths1.path_entry_91.drop 37).take 10 ++
    (Paths1.path_entry_91.drop 47).take 1 ++ (Paths1.path_entry_91.drop 48).take 1 ++
    (Paths1.path_entry_91.drop 49).take 10 ++ (Paths1.path_entry_91.drop 59).take 2 ++
    (Paths1.path_entry_91.drop 61).take 3 ++ (Paths1.path_entry_91.drop 64).take 1 ++
    Paths1.path_entry_91.drop 65 := by rfl

private theorem sS_p91_451 : (Paths1.path_entry_91.drop 36).take 1 =
    [(451, ⟨none, .int ⟨.add, .int .s 32, false, [some 1821], [.reg 1820, .imm 256]⟩⟩)] := rfl
private theorem sS_p91_463 : (Paths1.path_entry_91.drop 48).take 1 =
    [(463, ⟨none, .int ⟨.add, .int .s 32, false, [some 1829], [.reg 1820, .imm 128]⟩⟩)] := rfl
private theorem sS_p91_479 : (Paths1.path_entry_91.drop 64).take 1 =
    [(479, ⟨none, .int ⟨.shl, .int .b 32, false, [some 1092],
      [.reg 1091, .imm ((7 : Nat) : Int)]⟩⟩)] :=
  rfl

private theorem sS_uk_B {L : Launch} {g : Nat} {t : TState}
    (hpc : t.pc = 415) (hflt : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    {head rd9 x r741 c01 a81 a82 : BitVec 64} {ptb pts hsK kb hsV vb : Nat}
    (h7169 : t.regs 7169 = some (w32 head)) (h9534 : t.regs 9534 = some (b64 0))
    (h1059 : t.regs 1059 = some (.bits 16 4)) (h7505 : t.regs 7505 = some (b64 pts))
    (h7297 : t.regs 7297 = some (w64 rd9)) (h7504 : t.regs 7504 = some (b64 ptb))
    (h7494 : t.regs 7494 = some (b64 hsK)) (h7492 : t.regs 7492 = some (b64 kb))
    (h7498 : t.regs 7498 = some (b64 hsV)) (h7496 : t.regs 7496 = some (b64 vb))
    (h1086 : t.regs 1086 = some (w32 x)) (h1801 : t.regs 1801 = some (w32 r741))
    (h1085 : t.regs 1085 = some (w32 c01)) (h1081 : t.regs 1081 = some (w32 a81))
    (h1082 : t.regs 1082 = some (w32 a82)) :
    let r748 := add32 (mulhi head 715827883) (shru (mulhi head 715827883) 31)
    let p109 := scmpi .lt .s head 0 && scmp .ne .b head (mul32 r748 (i32 6))
    let r751 := add32 r748 (sel p109 (i32 (-1)) (i32 0))
    let r758 := add32 (cdivS x) (sel (cdivP x) (i32 1) (i32 0))
    let r760 := add32 (add32 r741 x) c01
    let r761 := addi r760 256
    let r28 := min32 r758 (add32 (cdivS r761) (sel (cdivP r761) (i32 1) (i32 0)))
    let r769 := addi r760 128
    let r29 := sub32 (min32 r758 (add32 (cdivS r769) (sel (cdivP r769) (i32 1) (i32 0)))) r28
    let p119 := scmpi .gt .s r28 0
    let r31 := addi r28 (-1)
    let r32 := shl r31 7
    ∃ t1, execPath Assumptions.all L g Paths1.path_entry_91 t = some t1 ∧
      t1.pc = 488 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      (∀ r ∈ sS_ukK1, t1.regs r = t.regs r) ∧
      t1.regs 7299 = some (w64 (add64 (BitVec.ofNat 64 ptb)
        (shl64 (mul64 (BitVec.ofNat 64 pts) rd9) 2))) ∧
      t1.regs 7300 = some (w64 (add64 (BitVec.ofNat 64 kb)
        (shl64 (mul64 (BitVec.ofNat 64 hsK) (sext r751)) 1))) ∧
      t1.regs 7301 = some (w64 (add64 (BitVec.ofNat 64 vb)
        (shl64 (mul64 (BitVec.ofNat 64 hsV) (sext r751)) 1))) ∧
      t1.regs 1088 = some (w32 r28) ∧ t1.regs 1089 = some (w32 r29) ∧
      t1.regs 1090 = some (w32 (max32 r29 (i32 0))) ∧ t1.regs 121 = some (.pred p119) ∧
      t1.regs 1091 = some (w32 r31) ∧ t1.regs 1092 = some (w32 r32) ∧
      t1.regs 1093 = some (w32 (i32 1)) ∧ t1.regs 1094 = some (w32 (i32 3)) ∧
      t1.regs 1095 = some (w32 (or32 (add32 a81 a82) (sel p119 r32 (i32 0)))) ∧
      t1.regs 7302 = some (b64 1) ∧ t1.regs 7172 = some (w32 (i32 0)) ∧
      t1.regs 772 = some (.pred true) := by
  intro r748 p109 r751 r758 r760 r761 r28 r769 r29 p119 r31 r32
  obtain ⟨t1, hx1, hpc1, hf1, hs1, ha1, hk1, h1811, h7520, h108, h1044, h7299⟩ :=
    sS_ukS1 (L := L) (g := g) hpc hflt hsub hacc h7169 h9534 h1059 h7505 h7297 h7504
  obtain ⟨t2, hx2, hpc2, hf2, hs2, ha2, hk2, h7300, h7301⟩ :=
    sS_ukS2 (L := L) (g := g) (hsK := hsK) (kb := kb) (hsV := hsV) (vb := vb) hpc1 hf1 hs1 ha1
      h1811 ((sS_mem hk1 (by decide)).trans h7494) ((sS_mem hk1 (by decide)).trans h7492)
      ((sS_mem hk1 (by decide)).trans h7498) ((sS_mem hk1 (by decide)).trans h7496)
  have k12 : ∀ r ∈ sS_ukK1, t2.regs r = t.regs r := fun r hr =>
    (hk2 r (by simp [sS_ukK2, hr])).trans (hk1 r hr)
  obtain ⟨t3, hx3, hpc3, hf3, hs3, ha3, hk3, h1818⟩ :=
    sS_ukS3 (L := L) (g := g) hpc2 hf2 hs2 ha2 ((sS_mem k12 (by decide)).trans h1086)
  have k13 : ∀ r ∈ sS_ukK1, t3.regs r = t.regs r := fun r hr =>
    (hk3 r (by simp [sS_ukK3, sS_ukK2, hr])).trans (k12 r hr)
  obtain ⟨t4, hx4, hpc4, hf4, hs4, ha4, hk4, h1820⟩ :=
    sS_ukS4a (L := L) (g := g) hpc3 hf3 hs3 ha3 ((sS_mem k13 (by decide)).trans h1086)
      ((sS_mem k13 (by decide)).trans h1801) ((sS_mem k13 (by decide)).trans h1085)
  have hx5 := sS_ukAddi (L := L) (g := g) (d := 1821) (k := 256) hpc4 hf4 (by decide) h1820
  let t5 := PTX.next (setReg t4 1821 (w32 (addi r760 256)))
  have hpc5 : t5.pc = 452 := by simp [t5, PTX.next, setReg, hpc4]
  have hk5 : ∀ r ∈ sS_ukK5, t5.regs r = t4.regs r := fun r hr => by
    simp only [t5, PTX.next, setReg]
    rw [Function.update_of_ne (by revert r; decide)]
  obtain ⟨t6, hx6, hpc6, hf6, hs6, ha6, hk6, h1828⟩ :=
    sS_ukCdiv (L := L) (g := g) (y := addi r760 256) rfl hpc5 hf4 hs4 ha4
      (by simp [t5, PTX.next, setReg])
  have k16 : ∀ r ∈ sS_ukK5, t6.regs r = t4.regs r := fun r hr => (hk6 r hr).trans (hk5 r hr)
  have k14 : ∀ r ∈ sS_ukK1, t4.regs r = t.regs r := fun r hr =>
    (hk4 r (by simp [sS_ukK4, sS_ukK3, sS_ukK2, hr])).trans (k13 r hr)
  obtain ⟨t7, hx7, hpc7, hf7, hs7, ha7, hk7, h1088⟩ :=
    sS_ukS4c (L := L) (g := g) hpc6 hf6 hs6 ha6
      ((sS_mem k16 (by decide)).trans ((sS_mem hk4 (by decide)).trans h1818)) h1828
  have hx8 := sS_ukAddi (L := L) (g := g) (d := 1829) (k := 128) hpc7 hf7 (by decide)
    ((sS_mem hk7 (by decide)).trans ((sS_mem k16 (by decide)).trans h1820))
  let t8 := PTX.next (setReg t7 1829 (w32 (addi r760 128)))
  have hpc8 : t8.pc = 464 := by simp [t8, PTX.next, setReg, hpc7]
  have hk8 : ∀ r ∈ sS_ukK6, t8.regs r = t7.regs r := fun r hr => by
    simp only [t8, PTX.next, setReg]
    rw [Function.update_of_ne (by revert r; decide)]
  obtain ⟨t9, hx9, hpc9, hf9, hs9, ha9, hk9, h1836⟩ :=
    sS_ukCdiv2 (L := L) (g := g) (y := addi r760 128) rfl hpc8 hf7 hs7 ha7
      (by simp [t8, PTX.next, setReg])
  have k79 : ∀ r ∈ sS_ukK6, t9.regs r = t7.regs r := fun r hr => (hk9 r hr).trans (hk8 r hr)
  have h1818' : t7.regs 1818 = some (w32 r758) :=
    (sS_mem hk7 (by decide)).trans ((sS_mem k16 (by decide)).trans
      ((sS_mem hk4 (by decide)).trans h1818))
  obtain ⟨t10, hx10, hpc10, hf10, hs10, ha10, hk10, h1089⟩ :=
    sS_ukS5b (L := L) (g := g) hpc9 hf9 hs9 ha9 h1836
      ((sS_mem k79 (by decide)).trans h1818') ((sS_mem k79 (by decide)).trans h1088)
  obtain ⟨t11, hx11, hpc11, hf11, hs11, ha11, hk11, h1090, h121, h1091⟩ :=
    sS_ukS5c (L := L) (g := g) hpc10 hf10 hs10 ha10 h1089
      ((sS_mem hk10 (by decide)).trans ((sS_mem k79 (by decide)).trans h1088))
  have hx12 := sS_ukShl (L := L) (g := g) (d := 1092) (k := 7) hpc11 hf11 (by decide) h1091
  let t12 := PTX.next (setReg t11 1092 (w32 (shl r31 7)))
  have hpc12 : t12.pc = 480 := by simp [t12, PTX.next, setReg, hpc11]
  have hk12 : ∀ r ∈ sS_ukK8, t12.regs r = t11.regs r := fun r hr => by
    simp only [t12, PTX.next, setReg]
    rw [Function.update_of_ne (by revert r; decide)]
  have m23 : ∀ {r}, r ∈ sS_ukK2 → r ∈ sS_ukK3 := fun h => List.mem_append_left _ h
  have m34 : ∀ {r}, r ∈ sS_ukK3 → r ∈ sS_ukK4 := fun h => List.mem_append_left _ h
  have m45 : ∀ {r}, r ∈ sS_ukK4 → r ∈ sS_ukK5 := fun h => List.mem_append_left _ h
  have m56 : ∀ {r}, r ∈ sS_ukK5 → r ∈ sS_ukK6 := fun h => List.mem_append_left _ h
  have m67 : ∀ {r}, r ∈ sS_ukK6 → r ∈ sS_ukK7 := fun h => List.mem_append_left _ h
  have m78 : ∀ {r}, r ∈ sS_ukK7 → r ∈ sS_ukK8 := fun h => List.mem_append_left _ h
  have m12 : ∀ {r}, r ∈ sS_ukK1 → r ∈ sS_ukK2 := fun h => List.mem_append_left _ h
  -- frames back to t4 (for K4 regs), t3 (K3), t2 (K2), t1 (K1 via K2)
  have F4 : ∀ r ∈ sS_ukK4, t12.regs r = t4.regs r := fun r hr =>
    (hk12 r (m78 (m67 (m56 (m45 hr))))).trans ((hk11 r (m67 (m56 (m45 hr)))).trans
    ((hk10 r (m56 (m45 hr))).trans ((k79 r (m56 (m45 hr))).trans
    ((hk7 r (m45 hr)).trans (k16 r (m45 hr))))))
  have F3 : ∀ r ∈ sS_ukK3, t12.regs r = t3.regs r := fun r hr =>
    (F4 r (m34 hr)).trans (hk4 r (m34 hr))
  have F2 : ∀ r ∈ sS_ukK2, t12.regs r = t2.regs r := fun r hr =>
    (F3 r (m23 hr)).trans (hk3 r (m23 hr))
  have F1 : ∀ r ∈ sS_ukK2, t12.regs r = t1.regs r := fun r hr =>
    (F2 r hr).trans (hk2 r hr)
  have F0 : ∀ r ∈ sS_ukK1, t12.regs r = t.regs r := fun r hr =>
    (F1 r (m12 hr)).trans (hk1 r hr)
  obtain ⟨t13, hx13, hpc13, hf13, hs13, ha13, hk13, h1093, h1094, h1095, h7302, h7172,
    h772⟩ := sS_ukS6 (L := L) (g := g) (r32v := shl r31 7) hpc12 hf11 hs11 ha11
      ((sS_mem hk12 (by decide)).trans h121) (by simp [t12, PTX.next, setReg])
      ((sS_mem F1 (by decide)).trans h108) ((sS_mem F1 (by decide)).trans h1044)
      ((sS_mem F0 (by decide)).trans h1081) ((sS_mem F0 (by decide)).trans h1082)
      ((sS_mem F1 (by decide)).trans h7520)
  have m89 : ∀ {r}, r ∈ sS_ukK8 → r ∈ sS_ukK9 := fun h => List.mem_append_left _ h
  refine ⟨t13, ?_, hpc13, hf13, hs13, ha13, fun r hr => (hk13 r (m89 (m78 (m67 (m56 (m45 (m34
    (m23 (m12 hr))))))))).trans (F0 r hr), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h1093, h1094,
    h1095, h7302, h7172, h772⟩
  · rw [sS_path91_split, sS_p91_451, sS_p91_463, sS_p91_479]
    simp only [execPath_append, hx1, Option.bind_some, hx2, hx3, hx4, hx5]
    rw [hx6, Option.bind_some, hx7, Option.bind_some, hx8, Option.bind_some, hx9,
      Option.bind_some, hx10, Option.bind_some, hx11, Option.bind_some, hx12, Option.bind_some]
    exact hx13
  · exact (hk13 _ (by decide)).trans ((F1 _ (by decide)).trans h7299)
  · exact (hk13 _ (by decide)).trans ((F3 _ (by decide)).trans ((hk3 _ (by decide)).trans h7300))
  · exact (hk13 _ (by decide)).trans ((F3 _ (by decide)).trans ((hk3 _ (by decide)).trans h7301))
  · exact (hk13 _ (by decide)).trans ((hk12 _ (by decide)).trans ((hk11 _ (by decide)).trans
      ((hk10 _ (by decide)).trans ((k79 _ (by decide)).trans h1088))))
  · exact (hk13 _ (by decide)).trans ((hk12 _ (by decide)).trans ((hk11 _ (by decide)).trans
      h1089))
  · exact (hk13 _ (by decide)).trans ((hk12 _ (by decide)).trans h1090)
  · exact (hk13 _ (by decide)).trans ((hk12 _ (by decide)).trans h121)
  · exact (hk13 _ (by decide)).trans ((hk12 _ (by decide)).trans h1091)
  · exact (hk13 _ (by decide)).trans (by simp [t12, PTX.next, setReg, r32])

private def sS_ukKeep : List Nat :=
  startRegList ++ [7168, 7169, 7170, 7296, 7297, 1081, 1082, 1083, 1084, 1085, 1799, 1798,
    1073, 64]

private theorem sS_uk_u1 {L : Launch} {g : Nat} {t : TState} {x : BitVec 64}
    (hpc : t.pc = 385) (hflt : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    {row c0 : BitVec 64}
    (hrow : t.regs 7168 = some (w32 row)) (hc0 : t.regs 1799 = some (w32 c0))
    (h1798 : t.regs 1798 = some (b32 16)) (h103 : t.regs 103 = some (.pred false)) :
    ∃ t1, execPath Assumptions.all L g (Paths1.path_entry_83 ++ Paths1.path_entry_84 ++
        Paths1.path_entry_85 ++ Paths1.path_entry_86 ++ Paths1.path_entry_87 ++
        Paths1.path_entry_87 ++ Paths1.path_entry_87) (PTX.next (setReg t 1086 (w32 x))) =
        some t1 ∧ t1.pc = 402 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      (∀ r ∈ sS_ukKeep, t1.regs r = t.regs r) ∧
      t1.regs 1086 = some (w32 x) ∧ t1.regs 1059 = some (.bits 16 4) ∧
      t1.regs 1801 = some (w32 (shl row 8)) ∧ t1.regs 1087 = some (w32 (add32 c0 (shl row 8)))
      := by
  rw [sS_execPath_next_setReg hflt]
  apply Exists.intro; constructor
  · dsimp only [Paths1.path_entry_83, Paths1.path_entry_84, Paths1.path_entry_85,
      Paths1.path_entry_86, Paths1.path_entry_87]
    simp only [List.cons_append, List.nil_append]
    pcc_sel [hpc, hsub, hacc, hrow, hc0, h1798, h103, pcc_arith, r32, i32, b32, b64]
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [sS_ukKeep, startRegList, List.cons_append, List.nil_append,
        List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
        PTX.V5.Tactics.reduceToRegsOver]
    · pcc_post [w32]
    · simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl
    · pcc_post [w32, shl, r32, pcc_arith]
    · pcc_post [w32, shl, add32, r32, pcc_arith]

private def sS_ukKeep2 : List Nat := sS_ukKeep ++ [1086, 1087, 1801, 1059]



private theorem sS_intDiv_u_0_16 : intDiv .u 32 (truncBits 32 0#64)
    (truncBits 32 16#64) = .ok 0 := by
  rfl

private theorem sS_uk_u2 {L : Launch} {g : Nat} {t : TState}
    (hpc : t.pc = 402) (hflt : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (h1059 : t.regs 1059 = some (.bits 16 4)) (h1798 : t.regs 1798 = some (b32 16))
    (h7296 : t.regs 7296 = some (b64 16)) :
    ∃ t1, execPath Assumptions.all L g (Paths1.path_entry_88 ++ Paths1.path_entry_89) t =
        some t1 ∧ t1.pc = 415 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      (∀ r ∈ sS_ukKeep2, t1.regs r = t.regs r) ∧ t1.regs 1059 = some (.bits 16 4) ∧
      t1.regs 9534 = some (b64 0) := by
  rw [execPath_over hflt]
  apply Exists.intro; constructor
  · dsimp only [Paths1.path_entry_88, Paths1.path_entry_89]
    simp only [List.cons_append, List.nil_append]
    rw [execPath_core_eq (by decide +kernel)]
    iterate 9 pcc_unroll_step [hpc, hsub, hacc, h1059, h1798, h7296, pcc_arith, r32, i32, b32,
      b64, w32, w64, decide_true, decide_false]
    simp only [truncBits, BitVec.reduceToNat, BitVec.reduceAnd, Nat.reducePow, Nat.reduceMod,
      BitVec.reduceSub, Nat.reduceLeDiff, BitVec.reduceHShiftLeft, ↓reduceIte, Nat.one_mul,
      BitVec.toNat_ofNat, decide_false, ne_eq, not_true_eq_false, Nat.cast_zero]
    apply sS_execPath_cons_div_u32_ok rfl rfl
    · simp only [PTX.readBits, PTX.readReg, PTX.V5.Tactics.reduceToRegsOver, bind, Except.bind,
        pure, Except.pure]; rfl
    · simp only [PTX.readBits, PTX.readReg, PTX.V5.Tactics.reduceToRegsOver, bind, Except.bind,
        pure, Except.pure, h1798, b32]; rfl
    · exact sS_intDiv_u_0_16
    · pcc_sel []
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · exact sS_keep (by simp only [List.map_cons, List.map_nil]; decide +kernel)
    · pcc_post [h1059]
    · pcc_post [b64]

private theorem sS_uk_A {L : Launch} {g : Nat} {t : TState} {x : BitVec 64}
    (hpc : t.pc = 385) (hflt : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    {row c0 : BitVec 64}
    (hrow : t.regs 7168 = some (w32 row)) (hc0 : t.regs 1799 = some (w32 c0))
    (h1798 : t.regs 1798 = some (b32 16)) (h103 : t.regs 103 = some (.pred false))
    (h7296 : t.regs 7296 = some (b64 16)) :
    ∃ t1, execPath Assumptions.all L g (Paths1.path_entry_83 ++ Paths1.path_entry_84 ++
        Paths1.path_entry_85 ++ Paths1.path_entry_86 ++ Paths1.path_entry_87 ++
        Paths1.path_entry_87 ++ Paths1.path_entry_87 ++
        (Paths1.path_entry_88 ++ Paths1.path_entry_89)) (PTX.next (setReg t 1086 (w32 x))) =
        some t1 ∧ t1.pc = 415 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      (∀ r ∈ sS_ukKeep, t1.regs r = t.regs r) ∧
      t1.regs 1086 = some (w32 x) ∧ t1.regs 1059 = some (.bits 16 4) ∧
      t1.regs 1801 = some (w32 (shl row 8)) ∧
      t1.regs 1087 = some (w32 (add32 c0 (shl row 8))) ∧ t1.regs 9534 = some (b64 0) := by
  obtain ⟨t1, hx1, hpc1, hf1, hs1, ha1, hk1, h1086, h1059, h1801, h1087⟩ :=
    sS_uk_u1 (L := L) (g := g) (x := x) hpc hflt hsub hacc hrow hc0 h1798 h103
  obtain ⟨t2, hx2, hpc2, hf2, hs2, ha2, hk2, h1059', h9534⟩ :=
    sS_uk_u2 (L := L) (g := g) hpc1 hf1 hs1 ha1 h1059
      ((hk1 _ (by decide)).trans h1798) ((hk1 _ (by decide)).trans h7296)
  refine ⟨t2, ?_, hpc2, hf2, hs2, ha2, fun r hr => (hk2 r (by
    simp only [sS_ukKeep2, List.mem_append]; exact .inl hr)).trans (hk1 r hr),
    (hk2 _ (by decide)).trans h1086, h1059',
    (hk2 _ (by decide)).trans h1801, (hk2 _ (by decide)).trans h1087, h9534⟩
  rw [execPath_append, hx1, Option.bind_some, hx2]

private theorem sS_uk_req_regs :
    dstRegAt 290 = 7168 ∧ dstRegAt 291 = 7169 ∧ dstRegAt 178 = 7170 ∧ dstRegAt 384 = 7516 ∧
    dstRegAt 381 = 1799 ∧ dstRegAt 383 = 1085 ∧ dstRegAt 355 = 7296 ∧ dstRegAt 378 = 7297 ∧
    dstRegAt 357 = 1081 ∧ dstRegAt 359 = 1082 ∧ dstRegAt 366 = 1083 ∧ dstRegAt 370 = 1084 ∧
    dstRegAt 180 = 1073 ∧ dstRegAt 193 = 64 ∧ dstRegAt 376 = 1798 ∧ dstRegAt 377 = 103 := by
  decide +kernel

private theorem sS_uk_setup {p : Params} {L : Launch} {g : Nat} {V' : V} {t : TState}
    (h1087 : t.regs 1087 = some (w32 (add32 V'.sc.c0 V'.su.r741)))
    (h1086 : t.regs 1086 = some (w32 V'.ukw)) (h7169 : t.regs 7169 = some (w32 V'.co.head))
    (h7170 : t.regs 7170 = some (w32 (chosen V'.sc))) (h7296 : t.regs 7296 = some (b64 16))
    (h7299 : t.regs 7299 = some (w64 V'.su.rd11)) (h7300 : t.regs 7300 = some (w64 V'.su.rd12))
    (h7301 : t.regs 7301 = some (w64 V'.su.rd13)) (h1088 : t.regs 1088 = some (w32 V'.su.r28))
    (h1089 : t.regs 1089 = some (w32 V'.su.r29))
    (h1090 : t.regs 1090 = some (w32 (max32 V'.su.r29 (i32 0))))
    (h121 : t.regs 121 = some (.pred V'.su.p119)) (h1091 : t.regs 1091 = some (w32 V'.su.r31))
    (h1092 : t.regs 1092 = some (w32 V'.su.r32)) (h1093 : t.regs 1093 = some (w32 (i32 1)))
    (h1094 : t.regs 1094 = some (w32 (i32 3))) (h1095 : t.regs 1095 = some (w32 V'.su.r35))
    (h7302 : t.regs 7302 = some (b64 1))
    (h1081 : t.regs 1081 = some (w32 (andi (shru (tidW L g) 3) 7)))
    (h1082 : t.regs 1082 = some (w32 (andi (shl (tidW L g) 3) 56)))
    (h1083 : t.regs 1083 = some (w32 (swz (addi (rowBase L g) 68608))))
    (h1084 : t.regs 1084 = some (w32 (swz (addi (rowBase L g) 69632))))
    (h1073 : t.regs 1073 = some (w32 (laneW L g)))
    (h64 : t.regs 64 = some (.pred (skipFirst p L g))) :
    SetupRegs p L g V' t := by
  simp only [SetupRegs, rSetup_eq]
  exact ⟨h1087, h1086, h7169, h7170, h7296, h7299, h7300, h7301, h1088, h1089, h1090, h121,
    h1091, h1092, h1093, h1094, h1095, h7302, h1081, h1082, h1083, h1084, h1073, h64⟩

private def sS_ukPA : List (Nat × Instr) := Paths1.path_entry_83 ++ Paths1.path_entry_84 ++
  Paths1.path_entry_85 ++ Paths1.path_entry_86 ++ Paths1.path_entry_87 ++
  Paths1.path_entry_87 ++ Paths1.path_entry_87 ++ (Paths1.path_entry_88 ++ Paths1.path_entry_89)

private theorem sS_uk_AB {p : Params} {L : Launch} {g w : Nat} {v : V} {t : TState} {x : BitVec 64}
    (hpc : t.pc = 385) (hflt : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hst : StartRegs p L g w t) (h1798 : t.regs 1798 = some (b32 16))
    (h103 : t.regs 103 = some (.pred false)) (hrow : t.regs 7168 = some (w32 v.co.row))
    (hhead : t.regs 7169 = some (w32 v.co.head))
    (hch : t.regs 7170 = some (w32 (chosen v.sc)))
    (hc0 : t.regs 1799 = some (w32 v.sc.c0))
    (hc01 : t.regs 1085 = some (w32 (sub32 v.sc.c0 v.sc.c1)))
    (h16 : t.regs 7296 = some (b64 16))
    (hrd9 : t.regs 7297 = some (MemExt.same.extendBits 64
      (cvtIntBits false .s 64 .s 32 (r32 (chosen v.sc)))))
    (h1081 : t.regs 1081 = some (w32 (andi (shru (tidW L g) 3) 7)))
    (h1082 : t.regs 1082 = some (w32 (andi (shl (tidW L g) 3) 56)))
    (h1083 : t.regs 1083 = some (w32 (swz (addi (rowBase L g) 68608))))
    (h1084 : t.regs 1084 = some (w32 (swz (addi (rowBase L g) 69632))))
    (hlane : t.regs 1073 = some (w32 (laneW L g)))
    (hsk : t.regs 64 = some (.pred (skipFirst p L g))) :
    ∃ t1 t2, execPath Assumptions.all L g sS_ukPA (PTX.next (setReg t 1086 (Value.bits 32 x)))
        = some t1 ∧ execPath Assumptions.all L g Paths1.path_entry_91 t1 = some t2 ∧
      t2.pc = 488 ∧ t2.fault = none ∧ t2.sub = 0 ∧ t2.acc = [] ∧ StartRegs p L g w t2 ∧
      SetupRegs p L g (withSetup p L g { v with ukw := x }) t2 ∧
      t2.regs 772 = some (.pred true) ∧ t2.regs 7172 = some (w32 (i32 0)) := by
  obtain ⟨h7505, h7504, h7494, h7492, h7498, h7496⟩ :
      t.regs 7505 = some (b64 p.pageTableStride) ∧ t.regs 7504 = some (b64 p.pageTableBase) ∧
      t.regs 7494 = some (b64 p.kLayout.headStride) ∧
      t.regs 7492 = some (b64 p.kLayout.base) ∧
      t.regs 7498 = some (b64 p.vLayout.headStride) ∧
      t.regs 7496 = some (b64 p.vLayout.base) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h5, -, h2, -, h9, -, h7, -, -, -, h15, h14,
      -⟩ := hst
    simp only [rStart_eq] at *
    exact ⟨h14, h15, h2, h5, h7, h9⟩
  obtain ⟨t1, hxA, hpc1, hf1, hs1, ha1, hkA, h1086, h1059, h1801, h1087, h9534⟩ :=
    sS_uk_A (L := L) (g := g) (x := x) hpc hflt hsub hacc hrow hc0 h1798 h103 h16
  obtain ⟨t2, hxB, hpc2, hf2, hs2, ha2, hkB, h7299, h7300, h7301, h1088, h1089, h1090,
    h121, h1091, h1092, h1093, h1094, h1095, h7302, h7172, h772⟩ :=
    sS_uk_B (L := L) (g := g) (rd9 := sext (chosen v.sc)) hpc1 hf1 hs1 ha1
      ((hkA _ (by decide +kernel)).trans hhead) h9534 h1059
      ((hkA _ (by decide +kernel)).trans h7505)
      ((hkA _ (by decide +kernel)).trans hrd9) ((hkA _ (by decide +kernel)).trans h7504)
      ((hkA _ (by decide +kernel)).trans h7494) ((hkA _ (by decide +kernel)).trans h7492)
      ((hkA _ (by decide +kernel)).trans h7498) ((hkA _ (by decide +kernel)).trans h7496)
      h1086 h1801 ((hkA _ (by decide +kernel)).trans hc01)
      ((hkA _ (by decide +kernel)).trans h1081) ((hkA _ (by decide +kernel)).trans h1082)
  have FA : ∀ r ∈ sS_ukK1, r ∈ sS_ukKeep → t2.regs r = t.regs r := fun r hr hr' =>
    (hkB r hr).trans (hkA r hr')
  refine ⟨t1, t2, hxA, hxB, hpc2, hf2, hs2, ha2, startRegs_frame hst (fun r hr =>
    FA r (by simp [sS_ukK1, hr]) (by simp [sS_ukKeep, hr])), ?_, h772, h7172⟩
  exact sS_uk_setup ((hkB _ (by decide +kernel)).trans h1087)
    ((hkB _ (by decide +kernel)).trans h1086)
    (FA _ (by decide +kernel) (by decide +kernel) |>.trans hhead)
    (FA _ (by decide +kernel) (by decide +kernel) |>.trans hch)
    (FA _ (by decide +kernel) (by decide +kernel) |>.trans h16) h7299 h7300 h7301 h1088 h1089
    h1090 h121 h1091 h1092 h1093 h1094 h1095 h7302
    (FA _ (by decide +kernel) (by decide +kernel) |>.trans h1081)
    (FA _ (by decide +kernel) (by decide +kernel) |>.trans h1082)
    (FA _ (by decide +kernel) (by decide +kernel) |>.trans h1083)
    (FA _ (by decide +kernel) (by decide +kernel) |>.trans h1084)
    (FA _ (by decide +kernel) (by decide +kernel) |>.trans hlane)
    (FA _ (by decide +kernel) (by decide +kernel) |>.trans hsk)

private theorem sS_uk_setupK {p : Params} {L : Launch} {g : Nat} {V' : V} {t t' : TState}
    (h : SetupRegs p L g V' t) (hk : ∀ r ∈ sS_ukK11, t'.regs r = t.regs r) :
    SetupRegs p L g V' t' :=
  setupRegs_frame h (fun r hr => hk r (List.all_eq_true.mp
    (by decide +kernel : setupRegList.all (fun r => decide (r ∈ sS_ukK11))) r hr
    |> of_decide_eq_true))

private theorem sS_uk_startK {p : Params} {L : Launch} {g w : Nat} {t t' : TState}
    (h : StartRegs p L g w t) (hk : ∀ r ∈ sS_ukK11, t'.regs r = t.regs r) :
    StartRegs p L g w t' :=
  startRegs_frame h (fun r hr => hk r (List.all_eq_true.mp
    (by decide +kernel : startRegList.all (fun r => decide (r ∈ sS_ukK11))) r hr
    |> of_decide_eq_true))

private theorem sS_uk_brSt {p : Params} {L : Launch} {g w : Nat} {V' : V} {t3 : TState}
    (hpc3 : t3.pc = 500) (hf3 : t3.fault = none) (hs3 : t3.sub = 0) (ha3 : t3.acc = [])
    (hst3 : StartRegs p L g w t3) (hsu3 : SetupRegs p L g V' t3)
    (h122 : t3.regs 122 = some (.pred true)) (h7172 : t3.regs 7172 = some (w32 (i32 0)))
    (h4 : t3.regs 4 = some (.pred true))
    (h1096 : t3.regs 1096 = some (w32 (row0 p L g V' .prime 0)))
    (h1097 : t3.regs 1097 = some (w32 (pgIdx (row0 p L g V' .prime 0))))
    (h7173 : t3.regs 7173 = some (w32 (i32 0))) :
    ∃ t4, execPath Assumptions.all L g (Paths1.path_entry_92.drop 12 ++ Paths1.path_entry_94)
        t3 = some t4 ∧ AtD p L g w (D.mk' (.pgSt .prime 0) { V' with pw := i32 0 }) t4 := by
  have h7295 : t3.regs 7295 = some (b64 (L.localBase + 96)) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h23, -⟩ := hst3
    simpa only [rStart_eq] using h23
  obtain ⟨t4, hxD, hpc4, hf4, hs4, ha4, hkD, h7532, h7533⟩ :=
    sS_ukD2St (L := L) (g := g) hpc3 hf3 hs3 ha3 h122 h7172 h7295
  refine ⟨t4, hxD, by simpa [Site.pc] using hpc4, hf4, by simpa using hs4,
    by simpa [accOf] using ha4, sS_uk_startK hst3 hkD, sS_uk_setupK hsu3 hkD, nofun, nofun, ?_⟩
  unfold PgRegsAt
  dsimp only
  exact ⟨(hkD _ (by decide +kernel)).trans h7172, (hkD _ (by decide +kernel)).trans h4,
    (hkD _ (by decide +kernel)).trans h1096, (hkD _ (by decide +kernel)).trans h1097,
    fun h => absurd h (by decide),
    fun _ => ⟨(hkD _ (by decide +kernel)).trans h7173, h7532, h7533⟩,
    fun h => absurd h (by decide)⟩

private theorem sS_uk_brLd {p : Params} {L : Launch} {g w : Nat} {V' : V} {t3 : TState}
    (hpc3 : t3.pc = 500) (hf3 : t3.fault = none) (hs3 : t3.sub = 0) (ha3 : t3.acc = [])
    (hst3 : StartRegs p L g w t3) (hsu3 : SetupRegs p L g V' t3)
    (h122 : t3.regs 122 = some (.pred false)) (h7172 : t3.regs 7172 = some (w32 (i32 0)))
    (h4 : t3.regs 4 = some (.pred true))
    (h1096 : t3.regs 1096 = some (w32 (row0 p L g V' .prime 0)))
    (h1097 : t3.regs 1097 = some (w32 (pgIdx (row0 p L g V' .prime 0)))) :
    ∃ t4, execPath Assumptions.all L g (Paths1.path_entry_92.drop 12 ++ Paths1.path_entry_93)
        t3 = some t4 ∧ AtD p L g w (D.mk' (.pgLd .prime 0) V') t4 := by
  have h7299 : t3.regs 7299 = some (w64 V'.su.rd11) := by
    obtain ⟨-, -, -, -, -, h, -⟩ := hsu3
    simpa only [rSetup_eq] using h
  obtain ⟨t4, hxD, hpc4, hf4, hs4, ha4, hkD, h7531⟩ :=
    sS_ukD2Ld (L := L) (g := g) hpc3 hf3 hs3 ha3 h122 h1097 h7299
  refine ⟨t4, hxD, by simpa [Site.pc] using hpc4, hf4, by simpa using hs4,
    by simpa [accOf] using ha4, sS_uk_startK hst3 hkD, sS_uk_setupK hsu3 hkD, nofun, nofun, ?_⟩
  unfold PgRegsAt
  dsimp only
  exact ⟨(hkD _ (by decide +kernel)).trans h7172, (hkD _ (by decide +kernel)).trans h4,
    (hkD _ (by decide +kernel)).trans h1096, (hkD _ (by decide +kernel)).trans h1097,
    fun _ => h7531, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

private theorem sS_uk_pathA : checkCodeTable kernel (sS_ukPA ++ Paths1.path_entry_91 ++
    Paths1.path_entry_92) := by
  refine Step.checkCodeTable_append (Step.checkCodeTable_append ?_
    Paths1.path_entry_91_ok) Paths1.path_entry_92_ok
  dsimp only [sS_ukPA]
  exact Step.checkCodeTable_append (Step.checkCodeTable_append (Step.checkCodeTable_append
    (Step.checkCodeTable_append (Step.checkCodeTable_append (Step.checkCodeTable_append
    (Step.checkCodeTable_append Paths1.path_entry_83_ok Paths1.path_entry_84_ok)
    Paths1.path_entry_85_ok) Paths1.path_entry_86_ok) Paths1.path_entry_87_ok)
    Paths1.path_entry_87_ok) Paths1.path_entry_87_ok)
    (Step.checkCodeTable_append Paths1.path_entry_88_ok Paths1.path_entry_89_ok)

private theorem sS_uk_split (P : List (Nat × Instr)) : sS_ukPA ++ Paths1.path_entry_91 ++
    Paths1.path_entry_92 ++ P = sS_ukPA ++ Paths1.path_entry_91 ++
    Paths1.path_entry_92.take 12 ++ (Paths1.path_entry_92.drop 12 ++ P) := by
  simp only [List.append_assoc]
  rw [← List.append_assoc (List.take 12 _), List.take_append_drop]

private theorem sS_stepAt_uk_of {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2}
    (hx : ∀ t, AtD p L g w ⟨.uk, v, 0⟩ t →
      t.regs 1798 = some (b32 16) ∧ t.regs 103 = some (.pred false)) :
    SAt (code p L g w) ⟨.uk, v, k⟩ := by
  refine sAt_of_post Shard1.code_load_4 rfl rfl ?_
  intro t e u hat hinv hf
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  subst hk0
  obtain ⟨h1798, h103⟩ := hx t hat
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  simp only [accOf] at hacc
  simp only [SiteRegs, sS_uk_req_regs] at hsr
  obtain ⟨hrow, hhead, hch, hadr, hc0, hc01, h16, hrd9, h1081, h1082, h1083, h1084, hlane,
    hsk, -, -⟩ := hsr
  simp only [Site.pc] at hpc
  dsimp only [Shard1.instr_load_4] at hf
  obtain ⟨bs, he, hcont⟩ := sS_fires_load32_cont hf (by simpa using hsub) hacc hadr
  cases hrb : rebuild 3 bs with
  | error f =>
    rw [hrb] at hcont
    exact .fault (by simp [code, succ, he, hrb]) (by rw [hcont])
  | ok val =>
    rw [hrb] at hcont; subst hcont
    cases val with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        obtain ⟨t1, t2, hxA, hxB, hpc2, hf2, hs2, ha2, hst2, hsu2, h772, h7172⟩ :=
          sS_uk_AB (v := v) (x := x) hpc hflt (by simpa using hsub) hacc hst h1798 h103 hrow
            hhead hch hc0 hc01 h16 hrd9 h1081 h1082 h1083 h1084 hlane hsk
        have hsu2' := hsu2
        simp only [SetupRegs, rSetup_eq] at hsu2'
        obtain ⟨-, h1086, -, -, -, -, -, -, -, -, -, -, -, -, h1093, h1094, h1095, h7302, -⟩ :=
          hsu2'
        obtain ⟨t3, hxC, hpc3, hf3, hs3, ha3, hkC, h4, h1096, h1097, h122, h7173⟩ :=
          sS_ukD1 (L := L) (g := g) hpc2 hf2 hs2 ha2 h772 h7172 h1095 h7302 h1093 h1094 h1086
        have hst3 := startRegs_frame hst2 (fun r hr => hkC r (List.all_eq_true.mp
          (by decide +kernel : startRegList.all (fun r => decide (r ∈ sS_ukK10))) r hr
          |> of_decide_eq_true))
        have hsu3 := setupRegs_frame hsu2 (fun r hr => hkC r (List.all_eq_true.mp
          (by decide +kernel : setupRegList.all (fun r => decide (r ∈ sS_ukK10))) r hr
          |> of_decide_eq_true))
        have h7172' := (hkC _ (by decide +kernel)).trans h7172
        have hn : (code p L g w).next ⟨.uk, v, 0⟩ e = some (some (pgEnter p L g
            (D.mk' .uk (withSetup p L g { v with ukw := x })) .prime 0)) := by
          simp [code, succ, he, hrb, word32]
        have h122' : t3.regs 122 = some (.pred (rowCond p L g
            (withSetup p L g { v with ukw := x }) .prime 0)) := h122
        have hx3 : execPath Assumptions.all L g (sS_ukPA ++ Paths1.path_entry_91 ++
            Paths1.path_entry_92.take 12) (PTX.next (setReg t 1086 (Value.bits 32 x))) =
            some t3 := by
          rw [execPath_append, execPath_append, hxA, Option.bind_some, hxB, Option.bind_some,
            hxC]
        cases hrc : rowCond p L g (withSetup p L g { v with ukw := x }) .prime 0 with
        | true =>
          rw [hrc] at h122'
          obtain ⟨t4, hxD, hat4⟩ := sS_uk_brSt hpc3 hf3 hs3 ha3 hst3 hsu3 h122' h7172' h4 h1096
            h1097 h7173
          refine .lands (path := sS_ukPA ++ Paths1.path_entry_91 ++ Paths1.path_entry_92 ++
            Paths1.path_entry_94) (C := code p L g w) (d' := D.mk' (.pgSt .prime 0)
              { withSetup p L g { v with ukw := x } with pw := i32 0 })
            (by rw [hn]; simp [pgEnter, hrc]) (Step.checkCodeTable_append sS_uk_pathA
              Paths1.path_entry_94_ok) ⟨t4, ?_, hat4, .inl rfl⟩
          rw [sS_uk_split, execPath_append, hx3, Option.bind_some, hxD]
        | false =>
          rw [hrc] at h122'
          obtain ⟨t4, hxD, hat4⟩ := sS_uk_brLd hpc3 hf3 hs3 ha3 hst3 hsu3 h122' h7172' h4 h1096
            h1097
          refine .lands (path := sS_ukPA ++ Paths1.path_entry_91 ++ Paths1.path_entry_92 ++
            Paths1.path_entry_93) (C := code p L g w) (d' := D.mk' (.pgLd .prime 0)
              (withSetup p L g { v with ukw := x }))
            (by rw [hn]; simp [pgEnter, hrc]) (Step.checkCodeTable_append sS_uk_pathA
              Paths1.path_entry_93_ok) ⟨t4, ?_, hat4, .inl rfl⟩
          rw [sS_uk_split, execPath_append, hx3, Option.bind_some, hxD]
      · exact .stop (by simp [code, succ, he, hrb, word32, hbw])
    | _ => exact .stop (by simp [code, succ, he, hrb, word32])

private theorem stepAt_uk {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.uk, v, k⟩ :=
  sS_stepAt_uk_of fun t hat => by
    obtain ⟨-, -, -, -, -, hsr⟩ := hat
    simp only [SiteRegs, sS_uk_req_regs] at hsr
    exact ⟨hsr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩


private theorem sP_regs_eq :
    dstRegAt 486 = 7172 ∧ dstRegAt 488 = 4 ∧ dstRegAt 490 = 1096 ∧ dstRegAt 497 = 1097 ∧
    dstRegAt 502 = 7531 ∧ dstRegAt 499 = 7173 ∧ dstRegAt 504 = 7532 ∧ dstRegAt 505 = 7533 ∧
    dstRegAt 507 = 7534 ∧ dstRegAt 510 = 1847 ∧
    dstRegAt 921 = 8 ∧ dstRegAt 919 = 7175 ∧ dstRegAt 918 = 1118 ∧ dstRegAt 929 = 1120 ∧
    dstRegAt 936 = 1121 ∧ dstRegAt 945 = 7650 ∧ dstRegAt 938 = 7176 ∧ dstRegAt 947 = 7651 ∧
    dstRegAt 948 = 7652 ∧ dstRegAt 950 = 7653 ∧ dstRegAt 952 = 1975 ∧
    dstRegAt 1401 = 11 ∧ dstRegAt 1399 = 7182 ∧ dstRegAt 1398 = 1148 ∧ dstRegAt 1403 = 1149 ∧
    dstRegAt 1410 = 1150 ∧ dstRegAt 1415 = 7765 ∧ dstRegAt 1412 = 7183 ∧ dstRegAt 1417 = 7766 ∧
    dstRegAt 1418 = 7767 ∧ dstRegAt 1420 = 7768 ∧ dstRegAt 1422 = 2137 := by
  decide +kernel

private theorem sP_sub_mul16 (r0 r1 : BitVec 64) :
    truncBits 32 (truncBits 32 r0 -
      truncBits 32 (truncBits 32 r1 * truncBits 32 (truncBits 64 16#64))) =
      sub32 r0 (mul32 r1 (i32 16)) := by
  simp only [sub32, mul32, r32, truncBits_idem]; rfl

private theorem sP_sub_mul (r0 r1 c : BitVec 64) :
    truncBits 32 (truncBits 32 r0 - truncBits 32 (truncBits 32 r1 * truncBits 32 c)) =
      sub32 r0 (mul32 r1 c) := by
  simp only [sub32, mul32, r32, truncBits_idem]

private theorem sP_fixed_over {m : List (Nat × Value)} {base : Nat → Option Value}
    (h : packetFixedRegs.all (freshFrom (m.map Prod.fst)) = true := by
      simp only [List.map_cons, List.map_nil]; decide +kernel) :
    ∀ r ∈ packetFixedRegs, toRegsOver m base r = base r :=
  fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp h r hr)

private theorem sP_stepAt_pgSt_prime {p : Params} {L : Launch} {g w : Nat} {it : Fin 2} {v : V}
    {k : Fin 2} : SAt (code p L g w) ⟨.pgSt .prime it, v, k⟩ := by
  refine sAt_of_post (hcode := Shard1.code_store_0) rfl rfl fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  obtain ⟨hpc, hft, hsub, hacc, hst, hsu, -, -, hpg⟩ := hat
  simp only [PgRegsAt, sP_regs_eq] at hpg
  obtain ⟨h486, h488, h490, h497, -, h1, -⟩ := hpg
  obtain ⟨h499, h504, h505⟩ := h1 (by decide)
  have hsub0 : t.sub = 0 := by rw [hsub, hk0]; rfl
  dsimp only [Shard1.instr_store_0] at hf
  rcases fires_st_local_or_ub (hf := hf) rfl rfl rfl rfl rfl rfl rfl rfl
    (.inl rfl) rfl rfl rfl hsub0 h505 h499 with ⟨v', -, he, hu⟩ | ⟨f, he, hu⟩
  · obtain rfl := Option.some.inj hu
    have h7294 : t.regs 7294 = some (b64 (L.localBase + 64)) := by
      have := hst.2.2.2.2.2.2.2.2.2.2.1; simp only [rStart_eq] at this; exact this
    have h7296 : t.regs 7296 = some (b64 16) := by
      have := hsu.2.2.2.2.1; simp only [rSetup_eq] at this; exact this
    refine PostS.lands (d' := D.mk' (.rwSt .prime it) v) (by simp [code, succ])
      Paths1.path_entry_95_ok ?_
    rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
    simp only [Site.pc] at hpc hft hsub0 hacc
    subst hpc hft hsub0
    dsimp only at h486 h488 h490 h497 h499 h504 h505 h7294 h7296 hst hsu
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · simp only [afterStore, List.length_singleton, Nat.zero_add, Nat.lt_irrefl, ↓reduceIte]
      rw [execPath_over rfl]
      dsimp only [Paths1.path_entry_95]
      pcc_loader [h7294, h504, h7296, h497, h490]
    · refine ⟨rfl, rfl, rfl, by simp [hacc, hk0, accOf], startRegs_over hst, ?_⟩
      refine ⟨setupRegs_over hsu, ?_, ?_, ?_⟩
      · intro h; cases h
      · intro h; cases h
      simp only [PgRegsAt, sP_regs_eq]
      refine ⟨?_, ?_, ?_, ?_, fun h => absurd h (by decide), fun _ => ⟨?_, ?_, ?_⟩,
        fun _ => ⟨?_, ?_⟩⟩
      all_goals first
        | (pcc_post [h486, h488, h490, h497, h499, h504, h505]; done)
        | (pcc_read_eval []; simp only [w32, sP_sub_mul16])
  · cases hu

private theorem sP_stepAt_pgSt_warm {p : Params} {L : Launch} {g w : Nat} {it : Fin 2} {v : V}
    {k : Fin 2} : SAt (code p L g w) ⟨.pgSt .warm it, v, k⟩ := by
  refine sAt_of_post (hcode := Shard1.code_store_4) rfl rfl fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  obtain ⟨hpc, hft, hsub, hacc, hst, hsu, hwr, -, hpg⟩ := hat
  have hW := hwr rfl
  simp only [PgRegsAt, sP_regs_eq] at hpg
  obtain ⟨h921, h919, h918, h929, h936, -, h1, -⟩ := hpg
  obtain ⟨h938, h947, h948⟩ := h1 (by decide)
  have hsub0 : t.sub = 0 := by rw [hsub, hk0]; rfl
  dsimp only [Shard1.instr_store_4] at hf
  rcases fires_st_local_or_ub (hf := hf) rfl rfl rfl rfl rfl rfl rfl rfl
    (.inl rfl) rfl rfl rfl hsub0 h948 h938 with ⟨v', -, he, hu⟩ | ⟨f, he, hu⟩
  · obtain rfl := Option.some.inj hu
    have h7294 : t.regs 7294 = some (b64 (L.localBase + 64)) := by
      have := hst.2.2.2.2.2.2.2.2.2.2.1; simp only [rStart_eq] at this; exact this
    have h1663 : t.regs 1663 = some (b32 16) := by
      have := hst.2.2.2.1; simp only [rStart_eq] at this; exact this
    refine PostS.lands (d' := D.mk' (.rwSt .warm it) v) (by simp [code, succ])
      Paths1.path_entry_206_ok ?_
    rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
    simp only [Site.pc] at hpc hft hsub0 hacc
    subst hpc hft hsub0
    dsimp only at h921 h919 h918 h929 h936 h938 h947 h948 h7294 h1663 hst hsu hW
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · simp only [afterStore, List.length_singleton, Nat.zero_add, Nat.lt_irrefl, ↓reduceIte]
      rw [execPath_over rfl]
      dsimp only [Paths1.path_entry_206]
      pcc_loader [h7294, h947, h1663, h936, h929]
    · refine ⟨rfl, rfl, rfl, by simp [hacc, hk0, accOf], startRegs_over hst, ?_⟩
      refine ⟨setupRegs_over hsu, fun _ => warmRegs_frame hW sP_fixed_over, ?_, ?_⟩
      · intro h; cases h
      simp only [PgRegsAt, sP_regs_eq]
      refine ⟨?_, ?_, ?_, ?_, ?_, fun h => absurd h (by decide), fun _ => ⟨?_, ?_, ?_⟩,
        fun _ => ⟨?_, ?_⟩⟩
      all_goals first
        | (pcc_post [h921, h919, h918, h929, h936, h938, h947, h948]; done)
        | (pcc_read_eval []; simp only [w32, sP_sub_mul])
  · cases hu

private theorem sP_stepAt_pgSt_steady {p : Params} {L : Launch} {g w : Nat} {it : Fin 2} {v : V}
    {k : Fin 2} : SAt (code p L g w) ⟨.pgSt .steady it, v, k⟩ := by
  refine sAt_of_post (hcode := Shard1.code_store_8) rfl rfl fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  obtain ⟨hpc, hft, hsub, hacc, hst, hsu, -, hsr, hpg⟩ := hat
  have hS := hsr rfl
  simp only [PgRegsAt, sP_regs_eq] at hpg
  obtain ⟨h1401, h1399, h1398, h1403, h1410, -, h1, -⟩ := hpg
  obtain ⟨h1412, h1417, h1418⟩ := h1 (by decide)
  have hsub0 : t.sub = 0 := by rw [hsub, hk0]; rfl
  dsimp only [Shard1.instr_store_8] at hf
  rcases fires_st_local_or_ub (hf := hf) rfl rfl rfl rfl rfl rfl rfl rfl
    (.inl rfl) rfl rfl rfl hsub0 h1418 h1412 with ⟨v', -, he, hu⟩ | ⟨f, he, hu⟩
  · obtain rfl := Option.some.inj hu
    have h7294 : t.regs 7294 = some (b64 (L.localBase + 64)) := by
      have := hst.2.2.2.2.2.2.2.2.2.2.1; simp only [rStart_eq] at this; exact this
    have h1663 : t.regs 1663 = some (b32 16) := by
      have := hst.2.2.2.1; simp only [rStart_eq] at this; exact this
    refine PostS.lands (d' := D.mk' (.rwSt .steady it) v) (by simp [code, succ])
      Paths1.path_entry_311_ok ?_
    rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
    simp only [Site.pc] at hpc hft hsub0 hacc
    subst hpc hft hsub0
    dsimp only at h1401 h1399 h1398 h1403 h1410 h1412 h1417 h1418 h7294 h1663 hst hsu hS
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · simp only [afterStore, List.length_singleton, Nat.zero_add, Nat.lt_irrefl, ↓reduceIte]
      rw [execPath_over rfl]
      dsimp only [Paths1.path_entry_311]
      pcc_loader [h7294, h1417, h1663, h1410, h1403]
    · refine ⟨rfl, rfl, rfl, by simp [hacc, hk0, accOf], startRegs_over hst, ?_⟩
      refine ⟨setupRegs_over hsu, ?_, fun _ => steadyRegs_frame hS sP_fixed_over, ?_⟩
      · intro h; cases h
      simp only [PgRegsAt, sP_regs_eq]
      refine ⟨?_, ?_, ?_, ?_, ?_, fun h => absurd h (by decide), fun _ => ⟨?_, ?_, ?_⟩,
        fun _ => ⟨?_, ?_⟩⟩
      all_goals first
        | (pcc_post [h1401, h1399, h1398, h1403, h1410, h1412, h1417, h1418]; done)
        | (pcc_read_eval []; simp only [w32, sP_sub_mul])
  · cases hu


private theorem sP_update_over (regs : Nat → Option Value) (r : Nat) (x : Value) :
    Function.update regs r (some x) = toRegsOver [(r, x)] regs := by
  funext y; by_cases h : y = r <;> simp [Function.update, toRegsOver, h]

private theorem sP_stepAt_pgLd_prime {p : Params} {L : Launch} {g w : Nat} {it : Fin 2} {v : V}
    {k : Fin 2} : SAt (code p L g w) ⟨.pgLd .prime it, v, k⟩ := by
  refine sAt_of_post (hcode := Shard1.code_load_5) rfl rfl fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  obtain ⟨hpc, hft, hsub, hacc, hst, hsu, -, -, hpg⟩ := hat
  simp only [PgRegsAt, sP_regs_eq] at hpg
  obtain ⟨h486, h488, h490, h497, h0, -, -⟩ := hpg
  have h502 := h0 rfl
  have hsub0 : t.sub = 0 := by rw [hsub, hk0]; rfl
  dsimp only [Shard1.instr_load_5] at hf
  rcases fires_ld_global_or_ub (hf := hf) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsub0
    h502 with ⟨bs, he, hu⟩ | ⟨f, he, hu⟩
  · obtain rfl := Option.some.inj hu
    cases hrb : rebuild 3 bs with
    | error f =>
      exact PostS.fault (f := f) (by simp [code, succ, he, hrb]) (by simp [afterLoad, hrb])
    | ok val =>
      cases val with
      | bits bw x =>
        by_cases hbw : bw = 32
        · subst hbw
          have h7295 : t.regs 7295 = some (b64 (L.localBase + 96)) := by
            have := hst.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rStart_eq] at this; exact this
          refine PostS.lands (d' := D.mk' (.pgSt .prime it) { v with pw := x })
            (by simp [code, succ, he, hrb, word32]) Paths1.path_entry_94_ok ?_
          rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
          simp only [Site.pc] at hpc hft hsub0 hacc
          have hacc0 : acc = [] := by simp [hacc, hk0, accOf]
          subst hpc hft hsub0 hacc0
          dsimp only at h486 h488 h490 h497 h7295 hst hsu
          apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
          · simp only [afterLoad, hrb, List.length_singleton, Nat.zero_add, Nat.lt_irrefl,
              ↓reduceIte, setRegs, setReg, List.nil_append, sP_update_over]
            dsimp only [Paths1.path_entry_94]
            pcc_loader [h7295, h486]
          · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
            refine ⟨setupRegs_over hsu, ?_, ?_, ?_⟩
            · intro h; cases h
            · intro h; cases h
            simp only [PgRegsAt, sP_regs_eq]
            refine ⟨?_, ?_, ?_, ?_, fun h => absurd h (by decide), fun _ => ⟨?_, ?_, ?_⟩,
              fun h => absurd h (by decide)⟩
            all_goals first
              | (pcc_post [h486, h488, h490, h497]; done)
              | (pcc_read_eval []
                 simp only [w64, add64, r64, lb, wideU4, mulWide, r32, i32, truncBits_idem,
                   Nat.reduceMul]
                 try rfl)
        · exact PostS.stop (by simp [code, succ, he, hrb, word32, hbw])
      | _ => exact PostS.stop (by simp [code, succ, he, hrb, word32])
  · cases hu

private theorem sP_stepAt_pgLd_warm {p : Params} {L : Launch} {g w : Nat} {it : Fin 2} {v : V}
    {k : Fin 2} : SAt (code p L g w) ⟨.pgLd .warm it, v, k⟩ := by
  refine sAt_of_post (hcode := Shard1.code_load_14) rfl rfl fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  obtain ⟨hpc, hft, hsub, hacc, hst, hsu, hwr, -, hpg⟩ := hat
  have hW := hwr rfl
  simp only [PgRegsAt, sP_regs_eq] at hpg
  obtain ⟨h921, h919, h918, h929, h936, h0, -, -⟩ := hpg
  have h945 := h0 rfl
  have hsub0 : t.sub = 0 := by rw [hsub, hk0]; rfl
  dsimp only [Shard1.instr_load_14] at hf
  rcases fires_ld_global_or_ub (hf := hf) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsub0
    h945 with ⟨bs, he, hu⟩ | ⟨f, he, hu⟩
  · obtain rfl := Option.some.inj hu
    cases hrb : rebuild 3 bs with
    | error f =>
      exact PostS.fault (f := f) (by simp [code, succ, he, hrb]) (by simp [afterLoad, hrb])
    | ok val =>
      cases val with
      | bits bw x =>
        by_cases hbw : bw = 32
        · subst hbw
          have h7295 : t.regs 7295 = some (b64 (L.localBase + 96)) := by
            have := hst.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rStart_eq] at this; exact this
          refine PostS.lands (d' := D.mk' (.pgSt .warm it) { v with pw := x })
            (by simp [code, succ, he, hrb, word32]) Paths1.path_entry_205_ok ?_
          rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
          simp only [Site.pc] at hpc hft hsub0 hacc
          have hacc0 : acc = [] := by simp [hacc, hk0, accOf]
          subst hpc hft hsub0 hacc0
          dsimp only at h921 h919 h918 h929 h936 h7295 hst hsu hW
          apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
          · simp only [afterLoad, hrb, List.length_singleton, Nat.zero_add, Nat.lt_irrefl,
              ↓reduceIte, setRegs, setReg, List.nil_append, sP_update_over]
            dsimp only [Paths1.path_entry_205]
            pcc_loader [h7295, h919]
          · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
            refine ⟨setupRegs_over hsu, fun _ => warmRegs_frame hW sP_fixed_over, ?_, ?_⟩
            · intro h; cases h
            simp only [PgRegsAt, sP_regs_eq]
            refine ⟨?_, ?_, ?_, ?_, ?_, fun h => absurd h (by decide), fun _ => ⟨?_, ?_, ?_⟩,
              fun h => absurd h (by decide)⟩
            all_goals first
              | (pcc_post [h921, h919, h918, h929, h936]; done)
              | (pcc_read_eval []
                 simp only [w64, add64, r64, lb, wideU4, mulWide, r32, i32, truncBits_idem,
                   Nat.reduceMul]
                 try rfl)
        · exact PostS.stop (by simp [code, succ, he, hrb, word32, hbw])
      | _ => exact PostS.stop (by simp [code, succ, he, hrb, word32])
  · cases hu

private theorem sP_stepAt_pgLd_steady {p : Params} {L : Launch} {g w : Nat} {it : Fin 2} {v : V}
    {k : Fin 2} : SAt (code p L g w) ⟨.pgLd .steady it, v, k⟩ := by
  refine sAt_of_post (hcode := Shard1.code_load_23) rfl rfl fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  obtain ⟨hpc, hft, hsub, hacc, hst, hsu, -, hsr, hpg⟩ := hat
  have hS := hsr rfl
  simp only [PgRegsAt, sP_regs_eq] at hpg
  obtain ⟨h1401, h1399, h1398, h1403, h1410, h0, -, -⟩ := hpg
  have h1415 := h0 rfl
  have hsub0 : t.sub = 0 := by rw [hsub, hk0]; rfl
  dsimp only [Shard1.instr_load_23] at hf
  rcases fires_ld_global_or_ub (hf := hf) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsub0
    h1415 with ⟨bs, he, hu⟩ | ⟨f, he, hu⟩
  · obtain rfl := Option.some.inj hu
    cases hrb : rebuild 3 bs with
    | error f =>
      exact PostS.fault (f := f) (by simp [code, succ, he, hrb]) (by simp [afterLoad, hrb])
    | ok val =>
      cases val with
      | bits bw x =>
        by_cases hbw : bw = 32
        · subst hbw
          have h7295 : t.regs 7295 = some (b64 (L.localBase + 96)) := by
            have := hst.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rStart_eq] at this; exact this
          refine PostS.lands (d' := D.mk' (.pgSt .steady it) { v with pw := x })
            (by simp [code, succ, he, hrb, word32]) Paths1.path_entry_310_ok ?_
          rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
          simp only [Site.pc] at hpc hft hsub0 hacc
          have hacc0 : acc = [] := by simp [hacc, hk0, accOf]
          subst hpc hft hsub0 hacc0
          dsimp only at h1401 h1399 h1398 h1403 h1410 h7295 hst hsu hS
          apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
          · simp only [afterLoad, hrb, List.length_singleton, Nat.zero_add, Nat.lt_irrefl,
              ↓reduceIte, setRegs, setReg, List.nil_append, sP_update_over]
            dsimp only [Paths1.path_entry_310]
            pcc_loader [h7295, h1399]
          · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
            refine ⟨setupRegs_over hsu, ?_, fun _ => steadyRegs_frame hS sP_fixed_over, ?_⟩
            · intro h; cases h
            simp only [PgRegsAt, sP_regs_eq]
            refine ⟨?_, ?_, ?_, ?_, ?_, fun h => absurd h (by decide), fun _ => ⟨?_, ?_, ?_⟩,
              fun h => absurd h (by decide)⟩
            all_goals first
              | (pcc_post [h1401, h1399, h1398, h1403, h1410]; done)
              | (pcc_read_eval []
                 simp only [w64, add64, r64, lb, wideU4, mulWide, r32, i32, truncBits_idem,
                   Nat.reduceMul]
                 try rfl)
        · exact PostS.stop (by simp [code, succ, he, hrb, word32, hbw])
      | _ => exact PostS.stop (by simp [code, succ, he, hrb, word32])
  · cases hu


private theorem sP_stepAt_rwSt_prime1 {p : Params} {L : Launch} {g w : Nat} {v : V}
    {k : Fin 2} : SAt (code p L g w) ⟨.rwSt .prime 1, v, k⟩ := by
  refine sAt_of_post (hcode := Shard1.code_store_1) rfl rfl fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  obtain ⟨hpc, hft, hsub, hacc, hst, hsu, -, -, hpg⟩ := hat
  simp only [PgRegsAt, sP_regs_eq] at hpg
  obtain ⟨-, h488, -, -, -, -, h2⟩ := hpg
  obtain ⟨h507, h510⟩ := h2 (by decide)
  have hsub0 : t.sub = 0 := by rw [hsub, hk0]; rfl
  dsimp only [Shard1.instr_store_1] at hf
  rcases fires_st_local_or_ub (hf := hf) rfl rfl rfl rfl rfl rfl rfl rfl
    (.inl rfl) rfl rfl rfl hsub0 h507 h510 with ⟨v', -, he, hu⟩ | ⟨f, he, hu⟩
  · obtain rfl := Option.some.inj hu
    have h2535 : t.regs 2535 = some (b32 L.sharedBase) := by
      have := hst.2.2.2.2.1; simp only [rStart_eq] at this; exact this
    refine PostS.lands (d' := D.mk' (.slot .prime false) v) (by simp [code, succ])
      (Step.checkCodeTable_append Paths1.path_entry_96_ok Paths1.path_entry_97_ok) ?_
    rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
    simp only [Site.pc] at hpc hft hsub0 hacc
    have hacc0 : acc = [] := by simp [hacc, hk0, accOf]
    subst hpc hft hsub0 hacc0
    dsimp only at h488 h2535 hst hsu
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · simp only [afterStore, List.length_singleton, Nat.zero_add, Nat.lt_irrefl, ↓reduceIte]
      rw [execPath_over rfl]
      dsimp only [Paths1.path_entry_96, Paths1.path_entry_97, List.append]
      pcc_loader [h488, h2535]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
      refine ⟨setupRegs_over hsu, ?_⟩
      simp only [slotPc]
      pcc_post []
  · cases hu


private theorem sP_over_over (m1 m2 : List (Nat × Value)) (base : Nat → Option Value) :
    toRegsOver m2 (toRegsOver m1 base) = toRegsOver (m2 ++ m1) base := by
  funext r
  induction m2 with
  | nil => rfl
  | cons hd tl ih => simp only [toRegsOver, List.cons_append, ih]

private theorem sP_s_beq : (some IType.s == some IType.s) = true := rfl

private theorem sP_row0_pw {p : Params} {L : Launch} {g : Nat} {v : V} {per : Per} {it : Fin 2}
    {x : BitVec 64} : row0 p L g { v with pw := x } per it = row0 p L g v per it := by
  cases per <;> rfl

private theorem sP_row0_trunc {p : Params} {L : Launch} {g : Nat} {v : V} {per : Per} {it : Fin 2} :
    truncBits 32 (row0 p L g v per it) = row0 p L g v per it := by
  cases per <;> simp only [row0, add32, truncBits_idem]

private theorem sP_row0_prime1 {p : Params} {L : Launch} {g : Nat} {v : V} :
    truncBits 32 (truncBits 32 v.su.r35 + truncBits 32
      (if 32 ≤ (truncBits 32 (BitVec.ofInt 64 6)).toNat then 0 else
        truncBits 32 (truncBits 32 (BitVec.ofInt 64 1) <<<
          (truncBits 32 (BitVec.ofInt 64 6)).toNat)))
      = row0 p L g v .prime 1 := by
  simp only [row0, add32, shl, r32, i32, truncBits_idem, Fin.val_one, Nat.cast_one, ge_iff_le]

private theorem sP_p0T {p : Params} {L : Launch} {g w : Nat} {v : V} {t0 : TState}
    (hpc : t0.pc = 512) (hft : t0.fault = none) (hsub : t0.sub = 0) (hacc : t0.acc = [])
    (hst : StartRegs p L g w t0) (hsu : SetupRegs p L g v t0)
    (h488 : t0.regs 4 = some (.pred true)) (hrc : rowCond p L g v .prime 1 = true) :
    Lands (code p L g w) (Paths1.path_entry_96 ++ (Paths1.path_entry_92 ++
      Paths1.path_entry_94)) (D.mk' (.pgSt .prime 1) { v with pw := i32 0 }) t0 := by
  have h1095 : t0.regs 1095 = some (w32 v.su.r35) := by
    have := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rSetup_eq] at this; exact this
  have h1086 : t0.regs 1086 = some (w32 v.ukw) := by
    have := hsu.2.1; simp only [rSetup_eq] at this; exact this
  have h1093 : t0.regs 1093 = some (w32 (i32 1)) := by
    have := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rSetup_eq] at this; exact this
  have h1094 : t0.regs 1094 = some (w32 (i32 3)) := by
    have := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rSetup_eq] at this; exact this
  have h7302 : t0.regs 7302 = some (b64 1) := by
    have := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rSetup_eq] at this; exact this
  have h7295 : t0.regs 7295 = some (b64 (L.localBase + 96)) := by
    have := hst.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rStart_eq] at this; exact this
  rcases t0 with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only at hpc hft hsub hacc
  subst hpc hft hsub hacc
  dsimp only at h488 h1095 h1086 h1093 h1094 h7302 h7295 hst hsu
  apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
  · rw [execPath_over rfl]
    dsimp only [Paths1.path_entry_96, Paths1.path_entry_92, Paths1.path_entry_94,
      List.append]
    pcc_loader [h488, h1095, h1086, h1093, h1094, h7302, setDst]
    rw [sP_row0_prime1 (p := p) (L := L) (g := g)]
    simp only [rowCond, ↓reduceIte, scmp, PTX.compare, r32, sP_row0_trunc, ge_iff_le] at hrc
    simp only [hrc, Bool.bne_false, ↓reduceIte]
    pcc_loader [h7295]
  · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
    refine ⟨setupRegs_over hsu, ?_, ?_, ?_⟩
    · intro h; cases h
    · intro h; cases h
    simp only [PgRegsAt, sP_regs_eq]
    refine ⟨?_, ?_, ?_, ?_, fun h => absurd h (by decide), fun _ => ⟨?_, ?_, ?_⟩,
      fun h => absurd h (by decide)⟩
    all_goals first
      | (pcc_post []; done)
      | (pcc_read_eval []
         simp only [w32, pgIdx, hiWord, shrur, add32, sub32, r32, i32, zext, mul64, r64,
           truncBits_idem, sP_row0_trunc, Nat.reducePow, Core.truncBits_64, ge_iff_le,
           sP_row0_pw])

private theorem sP_p0F {p : Params} {L : Launch} {g w : Nat} {v : V} {t0 : TState}
    (hpc : t0.pc = 512) (hft : t0.fault = none) (hsub : t0.sub = 0) (hacc : t0.acc = [])
    (hst : StartRegs p L g w t0) (hsu : SetupRegs p L g v t0)
    (h488 : t0.regs 4 = some (.pred true)) (hrc : rowCond p L g v .prime 1 = false) :
    Lands (code p L g w) (Paths1.path_entry_96 ++ (Paths1.path_entry_92 ++
      Paths1.path_entry_93)) (D.mk' (.pgLd .prime 1) v) t0 := by
  have h1095 : t0.regs 1095 = some (w32 v.su.r35) := by
    have := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rSetup_eq] at this; exact this
  have h1086 : t0.regs 1086 = some (w32 v.ukw) := by
    have := hsu.2.1; simp only [rSetup_eq] at this; exact this
  have h1093 : t0.regs 1093 = some (w32 (i32 1)) := by
    have := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rSetup_eq] at this; exact this
  have h1094 : t0.regs 1094 = some (w32 (i32 3)) := by
    have := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rSetup_eq] at this; exact this
  have h7302 : t0.regs 7302 = some (b64 1) := by
    have := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rSetup_eq] at this; exact this
  have h7299 : t0.regs 7299 = some (w64 v.su.rd11) := by
    have := hsu.2.2.2.2.2.1; simp only [rSetup_eq] at this; exact this
  rcases t0 with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only at hpc hft hsub hacc
  subst hpc hft hsub hacc
  dsimp only at h488 h1095 h1086 h1093 h1094 h7302 h7299 hst hsu
  apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
  · rw [execPath_over rfl]
    dsimp only [Paths1.path_entry_96, Paths1.path_entry_92, Paths1.path_entry_93,
      List.append]
    simp only [rowCond, ↓reduceIte, scmp, PTX.compare, r32, sP_row0_trunc, ge_iff_le] at hrc
    pcc_loader [h488, h1095, h1086, h1093, h1094, h7302, setDst]
    rw [sP_row0_prime1 (p := p) (L := L) (g := g)]
    simp only [hrc, Bool.bne_false, Bool.false_eq_true, ↓reduceIte]
    pcc_loader [h7299]
  · simp only [sP_over_over, List.cons_append, List.nil_append]
    refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
    refine ⟨setupRegs_over hsu, ?_, ?_, ?_⟩
    · intro h; cases h
    · intro h; cases h
    simp only [PgRegsAt, sP_regs_eq]
    refine ⟨?_, ?_, ?_, ?_, fun _ => ?_, fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩
    all_goals first
      | (pcc_post []; done)
      | (pcc_read_eval []
         simp only [w32, w64, pgIdx, hiWord, shrur, add32, sub32, r32, i32, zext, mul64, r64,
           add64, wide4, mulWide, truncBits_idem, sP_row0_trunc, Nat.reduceMul,
           Nat.reducePow, Core.truncBits_64, ge_iff_le, sP_s_beq, ↓reduceIte])

private theorem sP_slotw_eq :
    mbarAddrAt 960 = 1976 ∧ dstRegAt 958 = 1122 ∧ dstRegAt 371 = 7179 ∧
    mbarAddrAt 1430 = 2138 ∧ dstRegAt 1428 = 1151 := by
  decide +kernel

private def sP_warmList : List Nat :=
    [913, 675, 916, 371, 374, 907, 912, 906, 538, 926].map dstRegAt

private theorem sP_warm_frame {L : Launch} {g w : Nat} {v : V} {t t' : TState}
    (h : WarmRegs L g w v t) (heq : ∀ r ∈ sP_warmList, t'.regs r = t.regs r) :
    WarmRegs L g w v t' := by
  obtain ⟨h1, h2, h3, ⟨hr1, hr2⟩, h4, h5, h6, h7, h8⟩ := h
  exact ⟨(heq _ (by simp [sP_warmList])).trans h1, (heq _ (by simp [sP_warmList])).trans h2,
    (heq _ (by simp [sP_warmList])).trans h3,
    ⟨(heq _ (by simp [sP_warmList])).trans hr1, (heq _ (by simp [sP_warmList])).trans hr2⟩,
    (heq _ (by simp [sP_warmList])).trans h4, (heq _ (by simp [sP_warmList])).trans h5,
    (heq _ (by simp [sP_warmList])).trans h6, (heq _ (by simp [sP_warmList])).trans h7,
    (heq _ (by simp [sP_warmList])).trans h8⟩

private theorem sP_warm_over {m : List (Nat × Value)} {base : Nat → Option Value}
    (h : sP_warmList.all (freshFrom (m.map Prod.fst)) = true := by
      simp only [List.map_cons, List.map_nil]; decide +kernel) :
    ∀ r ∈ sP_warmList, toRegsOver m base r = base r :=
  fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp h r hr)

private def sP_steadyList : List Nat :=
  [1354, 371, 374, 907, 1396, 1397, 1387, 1389, 1390, 1394, 1395].map dstRegAt

private theorem sP_steady_frame {p : Params} {L : Launch} {g : Nat} {v : V} {t t' : TState}
    (h : SteadyRegs p L g v t) (heq : ∀ r ∈ sP_steadyList, t'.regs r = t.regs r) :
    SteadyRegs p L g v t' := by
  obtain ⟨h1, ⟨hr1, hr2⟩, h2, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨(heq _ (by simp [sP_steadyList])).trans h1,
    ⟨(heq _ (by simp [sP_steadyList])).trans hr1, (heq _ (by simp [sP_steadyList])).trans hr2⟩,
    (heq _ (by simp [sP_steadyList])).trans h2,
    (heq _ (by simp [sP_steadyList])).trans h4, (heq _ (by simp [sP_steadyList])).trans h5,
    (heq _ (by simp [sP_steadyList])).trans h6, (heq _ (by simp [sP_steadyList])).trans h7,
    (heq _ (by simp [sP_steadyList])).trans h8, (heq _ (by simp [sP_steadyList])).trans h9,
    (heq _ (by simp [sP_steadyList])).trans h10⟩

private theorem sP_steady_over {m : List (Nat × Value)} {base : Nat → Option Value}
    (h : sP_steadyList.all (freshFrom (m.map Prod.fst)) = true := by
      simp only [List.map_cons, List.map_nil]; decide +kernel) :
    ∀ r ∈ sP_steadyList, toRegsOver m base r = base r :=
  fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp h r hr)

private theorem sP_stepAt_rwSt_warm1 {p : Params} {L : Launch} {g w : Nat} {v : V}
    {k : Fin 2} : SAt (code p L g w) ⟨.rwSt .warm 1, v, k⟩ := by
  refine sAt_of_post (hcode := Shard1.code_store_5) rfl rfl fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  obtain ⟨hpc, hft, hsub, hacc, hst, hsu, hwr, -, hpg⟩ := hat
  have hW := hwr rfl
  simp only [PgRegsAt, sP_regs_eq] at hpg
  obtain ⟨h921, -, -, -, -, -, -, h2⟩ := hpg
  obtain ⟨h950, h952⟩ := h2 (by decide)
  have hsub0 : t.sub = 0 := by rw [hsub, hk0]; rfl
  dsimp only [Shard1.instr_store_5] at hf
  rcases fires_st_local_or_ub (hf := hf) rfl rfl rfl rfl rfl rfl rfl rfl
    (.inl rfl) rfl rfl rfl hsub0 h950 h952 with ⟨v', -, he, hu⟩ | ⟨f, he, hu⟩
  · obtain rfl := Option.some.inj hu
    have h2535 : t.regs 2535 = some (b32 L.sharedBase) := by
      have := hst.2.2.2.2.1; simp only [rStart_eq] at this; exact this
    have h7179 : t.regs 7179 = some (w32 v.slot) := by
      have := hW.2.2.2.1.1; simp only [sP_slotw_eq] at this; exact this
    refine PostS.lands (d' := D.mk' (.slot .warm false) v) (by simp [code, succ])
      (Step.checkCodeTable_append Paths1.path_entry_207_ok Paths1.path_entry_208_ok) ?_
    rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
    simp only [Site.pc] at hpc hft hsub0 hacc
    have hacc0 : acc = [] := by simp [hacc, hk0, accOf]
    subst hpc hft hsub0 hacc0
    dsimp only at h921 h2535 h7179 hst hsu hW
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · simp only [afterStore, List.length_singleton, Nat.zero_add, Nat.lt_irrefl, ↓reduceIte]
      rw [execPath_over rfl]
      dsimp only [Paths1.path_entry_207, Paths1.path_entry_208, List.append]
      pcc_loader [h921, h2535, h7179]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
      refine ⟨setupRegs_over hsu, sP_warm_frame hW sP_warm_over, ?_⟩
      simp only [sP_slotw_eq, slotPc]
      refine ⟨?_, ?_⟩
      all_goals first
        | (pcc_post []; done)
        | (pcc_read_eval []
           simp only [w32, addi, add32, shl, r32, i32, sbW, truncBits_idem, ge_iff_le])
  · cases hu

private theorem sP_stepAt_rwSt_steady1 {p : Params} {L : Launch} {g w : Nat} {v : V}
    {k : Fin 2} : SAt (code p L g w) ⟨.rwSt .steady 1, v, k⟩ := by
  refine sAt_of_post (hcode := Shard1.code_store_9) rfl rfl fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  obtain ⟨hpc, hft, hsub, hacc, hst, hsu, -, hsr, hpg⟩ := hat
  have hW := hsr rfl
  simp only [PgRegsAt, sP_regs_eq] at hpg
  obtain ⟨h921, -, -, -, -, -, -, h2⟩ := hpg
  obtain ⟨h950, h952⟩ := h2 (by decide)
  have hsub0 : t.sub = 0 := by rw [hsub, hk0]; rfl
  dsimp only [Shard1.instr_store_9] at hf
  rcases fires_st_local_or_ub (hf := hf) rfl rfl rfl rfl rfl rfl rfl rfl
    (.inl rfl) rfl rfl rfl hsub0 h950 h952 with ⟨v', -, he, hu⟩ | ⟨f, he, hu⟩
  · obtain rfl := Option.some.inj hu
    have h2535 : t.regs 2535 = some (b32 L.sharedBase) := by
      have := hst.2.2.2.2.1; simp only [rStart_eq] at this; exact this
    have h7179 : t.regs 7179 = some (w32 v.slot) := by
      have := hW.2.1.1; simp only [sP_slotw_eq] at this; exact this
    refine PostS.lands (d' := D.mk' (.slot .steady false) v) (by simp [code, succ])
      (Step.checkCodeTable_append Paths1.path_entry_312_ok Paths1.path_entry_313_ok) ?_
    rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
    simp only [Site.pc] at hpc hft hsub0 hacc
    have hacc0 : acc = [] := by simp [hacc, hk0, accOf]
    subst hpc hft hsub0 hacc0
    dsimp only at h921 h2535 h7179 hst hsu hW
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · simp only [afterStore, List.length_singleton, Nat.zero_add, Nat.lt_irrefl, ↓reduceIte]
      rw [execPath_over rfl]
      dsimp only [Paths1.path_entry_312, Paths1.path_entry_313, List.append]
      pcc_loader [h921, h2535, h7179]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
      refine ⟨setupRegs_over hsu, sP_steady_frame hW sP_steady_over, ?_⟩
      simp only [sP_slotw_eq, slotPc]
      refine ⟨?_, ?_⟩
      all_goals first
        | (pcc_post []; done)
        | (pcc_read_eval []
           simp only [w32, addi, add32, shl, r32, i32, sbW, truncBits_idem, ge_iff_le])
  · cases hu


private theorem sP_execPath_append {L : Launch} {g : Nat} {p1 p2 : List (Nat × Instr)}
    {t t1 t2 : TState} (h1 : execPath Assumptions.all L g p1 t = some t1)
    (h2 : execPath Assumptions.all L g p2 t1 = some t2) :
    execPath Assumptions.all L g (p1 ++ p2) t = some t2 := by
  rw [execPath_append, h1, Option.bind_some, h2]

private def sP_warmList0 : List Nat := [913, 675, 916, 371, 374, 907, 912, 906, 538].map dstRegAt

private theorem sP_warm_frame0 {L : Launch} {g w : Nat} {v : V} {t t' : TState}
    (h : WarmRegs L g w v t) (heq : ∀ r ∈ sP_warmList0, t'.regs r = t.regs r)
    (h926 : t'.regs 1119 = some (w32 (andi (shl (tidW L g) 3) 56))) :
    WarmRegs L g w v t' := by
  obtain ⟨h1, h2, h3, ⟨hr1, hr2⟩, h4, h5, h6, h7, -⟩ := h
  exact ⟨(heq _ (by simp [sP_warmList0])).trans h1, (heq _ (by simp [sP_warmList0])).trans h2,
    (heq _ (by simp [sP_warmList0])).trans h3,
    ⟨(heq _ (by simp [sP_warmList0])).trans hr1, (heq _ (by simp [sP_warmList0])).trans hr2⟩,
    (heq _ (by simp [sP_warmList0])).trans h4, (heq _ (by simp [sP_warmList0])).trans h5,
    (heq _ (by simp [sP_warmList0])).trans h6, (heq _ (by simp [sP_warmList0])).trans h7,
    by rw [show dstRegAt 926 = 1119 by decide +kernel]; exact h926⟩

private theorem sP_warm_over0 {m : List (Nat × Value)} {base : Nat → Option Value}
    (h : sP_warmList0.all (freshFrom (m.map Prod.fst)) = true := by
      simp only [List.map_cons, List.map_nil]; decide +kernel) :
    ∀ r ∈ sP_warmList0, toRegsOver m base r = base r :=
  fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp h r hr)

private theorem sP_row0_warm1 {p : Params} {L : Launch} {g : Nat} {v : V} {x918 : BitVec 64}
    (hx : shl (sub32 v.r56 v.rnd) 7 = x918) :
    truncBits 32 (truncBits 32 (truncBits 32 (truncBits 32 (truncBits 32
      (if 32 ≤ (truncBits 32 (BitVec.ofInt 64 3)).toNat then 0
        else truncBits 32 (BitVec.ofNat 64 (g % L.block)) >>>
          (truncBits 32 (BitVec.ofInt 64 3)).toNat) &&& truncBits 32 (BitVec.ofInt 64 7)) |||
      truncBits 32 (truncBits 32
        (if 32 ≤ (truncBits 32 (BitVec.ofInt 64 3)).toNat then 0
          else truncBits 32 (truncBits 32 (BitVec.ofNat 64 (g % L.block)) <<<
            (truncBits 32 (BitVec.ofInt 64 3)).toNat)) &&& truncBits 32 (BitVec.ofInt 64 56))) +
      truncBits 32 x918) +
      truncBits 32 (if 32 ≤ (truncBits 32 (BitVec.ofInt 64 6)).toNat then 0
        else truncBits 32 (truncBits 32 (BitVec.ofInt 64 1) <<<
          (truncBits 32 (BitVec.ofInt 64 6)).toNat))) = row0 p L g v .warm 1 := by
  subst hx
  simp only [row0, add32, or32, andi, shl, shru, sub32, r32, i32, tidW, truncBits_idem,
    ge_iff_le, Fin.val_one, Nat.cast_one]

private theorem sP_w0T {p : Params} {L : Launch} {g w : Nat} {v : V} {t0 : TState}
    (hpc : t0.pc = 954) (hft : t0.fault = none) (hsub : t0.sub = 0) (hacc : t0.acc = [])
    (hst : StartRegs p L g w t0) (hsu : SetupRegs p L g v t0) (hW : WarmRegs L g w v t0)
    (h921 : t0.regs 8 = some (.pred true))
    (h918 : t0.regs 1118 = some (w32 (shl (sub32 v.r56 v.rnd) 7)))
    (hrc : rowCond p L g v .warm 1 = true) :
    Lands (code p L g w) (Paths1.path_entry_207 ++ (Paths1.path_entry_203 ++
      Paths1.path_entry_205)) (D.mk' (.pgSt .warm 1) { v with pw := i32 0 }) t0 := by
  have h1061 : t0.regs 1061 = some (b32 (g % L.block)) := by
    have := hst.1; simp only [rStart_eq] at this; exact this
  have h1663 : t0.regs 1663 = some (b32 16) := by
    have := hst.2.2.2.1; simp only [rStart_eq] at this; exact this
  have h1086 : t0.regs 1086 = some (w32 v.ukw) := by
    have := hsu.2.1; simp only [rSetup_eq] at this; exact this
  have h1093 : t0.regs 1093 = some (w32 (i32 1)) := by
    have := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rSetup_eq] at this; exact this
  have h1094 : t0.regs 1094 = some (w32 (i32 3)) := by
    have := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rSetup_eq] at this; exact this
  have h7302 : t0.regs 7302 = some (b64 1) := by
    have := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rSetup_eq] at this; exact this
  have h7295 : t0.regs 7295 = some (b64 (L.localBase + 96)) := by
    have := hst.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rStart_eq] at this; exact this
  generalize hx : shl (sub32 v.r56 v.rnd) 7 = x918 at h918
  rcases t0 with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only at hpc hft hsub hacc
  subst hpc hft hsub hacc
  dsimp only at h921 h918 h1061 h1663 h1086 h1093 h1094 h7302 h7295 hst hsu hW
  apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
  · rw [execPath_over rfl]
    dsimp only [Paths1.path_entry_207, Paths1.path_entry_203, Paths1.path_entry_205,
      List.append]
    pcc_loader [h921, h918, h1061, h1086, h1093, h1094, h7302, setDst]
    rw [sP_row0_warm1 (p := p) hx]
    simp only [rowCond, reduceCtorEq, ↓reduceIte, geW_eq, scmp, PTX.compare, r32,
      sP_row0_trunc, ge_iff_le] at hrc
    simp only [hrc, Bool.bne_false, ↓reduceIte]
    pcc_loader [h7295]
  · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
    refine ⟨setupRegs_over hsu, fun _ => sP_warm_frame0 hW sP_warm_over0 ?_, ?_, ?_⟩
    rotate_left
    · intro h; cases h
    simp only [PgRegsAt, sP_regs_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, fun h => absurd h (by decide), fun _ => ⟨?_, ?_, ?_⟩,
      fun h => absurd h (by decide)⟩
    all_goals first
      | (pcc_post []; done)
      | (pcc_read_eval []
         simp only [w32, pgIdx, hiWord, shrur, add32, sub32, r32, i32, zext, mul64, r64,
           truncBits_idem, sP_row0_trunc, Nat.reducePow, Core.truncBits_64, ge_iff_le,
           sP_row0_pw]
         done)
      | (pcc_read_eval []
         rw [← hx] at h918; simpa only [w32, sub32, r32] using h918)

private theorem sP_w0F {p : Params} {L : Launch} {g w : Nat} {v : V} {t0 : TState}
    (hpc : t0.pc = 954) (hft : t0.fault = none) (hsub : t0.sub = 0) (hacc : t0.acc = [])
    (hst : StartRegs p L g w t0) (hsu : SetupRegs p L g v t0) (hW : WarmRegs L g w v t0)
    (h921 : t0.regs 8 = some (.pred true))
    (h918 : t0.regs 1118 = some (w32 (shl (sub32 v.r56 v.rnd) 7)))
    (hrc : rowCond p L g v .warm 1 = false) :
    Lands (code p L g w) (Paths1.path_entry_207 ++ (Paths1.path_entry_203 ++
      Paths1.path_entry_204)) (D.mk' (.pgLd .warm 1) v) t0 := by
  have h1061 : t0.regs 1061 = some (b32 (g % L.block)) := by
    have := hst.1; simp only [rStart_eq] at this; exact this
  have h1663 : t0.regs 1663 = some (b32 16) := by
    have := hst.2.2.2.1; simp only [rStart_eq] at this; exact this
  have h1086 : t0.regs 1086 = some (w32 v.ukw) := by
    have := hsu.2.1; simp only [rSetup_eq] at this; exact this
  have h1093 : t0.regs 1093 = some (w32 (i32 1)) := by
    have := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rSetup_eq] at this; exact this
  have h1094 : t0.regs 1094 = some (w32 (i32 3)) := by
    have := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rSetup_eq] at this; exact this
  have h7302 : t0.regs 7302 = some (b64 1) := by
    have := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rSetup_eq] at this; exact this
  have h7170 : t0.regs 7170 = some (w32 (chosen v.sc)) := by
    have := hsu.2.2.2.1; simp only [rSetup_eq] at this; exact this
  have h7504 : t0.regs 7504 = some (b64 p.pageTableBase) := by
    have := hst.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    simp only [rStart_eq] at this; exact this
  have h7505 : t0.regs 7505 = some (b64 p.pageTableStride) := by
    have := hst.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    simp only [rStart_eq] at this; exact this
  generalize hx : shl (sub32 v.r56 v.rnd) 7 = x918 at h918
  rcases t0 with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only at hpc hft hsub hacc
  subst hpc hft hsub hacc
  dsimp only at h921 h918 h1061 h1663 h1086 h1093 h1094 h7302 h7170 h7504 h7505 hst hsu hW
  apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
  · rw [execPath_over rfl]
    dsimp only [Paths1.path_entry_207, Paths1.path_entry_203, Paths1.path_entry_204,
      List.append]
    pcc_loader [h921, h918, h1061, h1086, h1093, h1094, h7302, setDst]
    rw [sP_row0_warm1 (p := p) hx]
    simp only [rowCond, reduceCtorEq, ↓reduceIte, geW_eq, scmp, PTX.compare, r32,
      sP_row0_trunc, ge_iff_le] at hrc
    simp only [hrc, Bool.bne_false, Bool.false_eq_true, ↓reduceIte]
    pcc_loader [h7170, h7504, h7505]
  · simp only [sP_over_over, List.cons_append, List.nil_append]
    refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
    refine ⟨setupRegs_over hsu, fun _ => sP_warm_frame0 hW sP_warm_over0 ?_, ?_, ?_⟩
    rotate_left
    · intro h; cases h
    simp only [PgRegsAt, sP_regs_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ => ?_, fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩
    · pcc_post []
    · pcc_post []
    · pcc_read_eval []
      rw [← hx] at h918; simpa only [w32, sub32, r32] using h918
    · pcc_post []
    · pcc_read_eval []
      simp only [w32, pgIdx, hiWord, shrur, add32, sub32, r32, i32, zext, mul64, r64,
        truncBits_idem, sP_row0_trunc, Nat.reducePow, Core.truncBits_64]
    · pcc_read_eval []
      simp only [w64, pgIdx, hiWord, shrur, add32, sub32, r32, i32, zext, mul64, r64,
        add64, wide4, mulWide, sext, shl64, truncBits_idem, sP_row0_trunc, Nat.reduceMul,
        Nat.reducePow, Core.truncBits_64, sP_s_beq, ↓reduceIte]
    · pcc_post []

private theorem sP_afterStore1 (t : TState) (x : Opnd) (hsub : t.sub = 0) :
    afterStore t [x] = { t with pc := t.pc + 1, sub := 0 } := by
  simp [afterStore, hsub]

private theorem sP_stepAt_rwSt_prime0 {p : Params} {L : Launch} {g w : Nat} {v : V}
    {k : Fin 2} : SAt (code p L g w) ⟨.rwSt .prime 0, v, k⟩ := by
  refine sAt_of_post (hcode := Shard1.code_store_1) rfl rfl fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  obtain ⟨hpc, hft, hsub, hacc, hst, hsu, -, -, hpg⟩ := hat
  simp only [PgRegsAt, sP_regs_eq] at hpg
  obtain ⟨-, h488, -, -, -, -, h2⟩ := hpg
  obtain ⟨h507, h510⟩ := h2 (by decide)
  have hsub0 : t.sub = 0 := by rw [hsub, hk0]; rfl
  have hacc0 : t.acc = [] := by simp [hacc, hk0, accOf]
  dsimp only [Shard1.instr_store_1] at hf
  rcases fires_st_local_or_ub (hf := hf) rfl rfl rfl rfl rfl rfl rfl rfl
    (.inl rfl) rfl rfl rfl hsub0 h507 h510 with ⟨v', -, he, hu⟩ | ⟨f, he, hu⟩
  · obtain rfl := Option.some.inj hu
    have hpcs : t.pc = 511 := hpc
    have h488' : t.regs 4 = some (.pred true) := by simpa using h488
    by_cases hrc : rowCond p L g v .prime 1 = true
    · refine PostS.lands (by simp [code, succ, pgEnter, hrc])
        (Step.checkCodeTable_append Paths1.path_entry_96_ok
          (Step.checkCodeTable_append Paths1.path_entry_92_ok Paths1.path_entry_94_ok))
        (sP_p0T ?_ ?_ ?_ ?_ ?_ ?_ ?_ hrc)
      all_goals simp only [sP_afterStore1 _ _ hsub0]
      exacts [by rw [hpcs], hft, hacc0, startRegs_frame hst fun _ _ => rfl,
        setupRegs_frame hsu fun _ _ => rfl, h488']
    · have hrc' : rowCond p L g v .prime 1 = false := by simpa using hrc
      refine PostS.lands (by simp [code, succ, pgEnter, hrc'])
        (Step.checkCodeTable_append Paths1.path_entry_96_ok
          (Step.checkCodeTable_append Paths1.path_entry_92_ok Paths1.path_entry_93_ok))
        (sP_p0F ?_ ?_ ?_ ?_ ?_ ?_ ?_ hrc')
      all_goals simp only [sP_afterStore1 _ _ hsub0]
      exacts [by rw [hpcs], hft, hacc0, startRegs_frame hst fun _ _ => rfl,
        setupRegs_frame hsu fun _ _ => rfl, h488']
  · cases hu

private theorem sP_stepAt_rwSt_warm0 {p : Params} {L : Launch} {g w : Nat} {v : V}
    {k : Fin 2} : SAt (code p L g w) ⟨.rwSt .warm 0, v, k⟩ := by
  refine sAt_of_post (hcode := Shard1.code_store_5) rfl rfl fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  obtain ⟨hpc, hft, hsub, hacc, hst, hsu, hwr, -, hpg⟩ := hat
  have hW := hwr rfl
  simp only [PgRegsAt, sP_regs_eq] at hpg
  obtain ⟨h921, -, h918, -, -, -, -, h2⟩ := hpg
  obtain ⟨h950, h952⟩ := h2 (by decide)
  have hsub0 : t.sub = 0 := by rw [hsub, hk0]; rfl
  have hacc0 : t.acc = [] := by simp [hacc, hk0, accOf]
  dsimp only [Shard1.instr_store_5] at hf
  rcases fires_st_local_or_ub (hf := hf) rfl rfl rfl rfl rfl rfl rfl rfl
    (.inl rfl) rfl rfl rfl hsub0 h950 h952 with ⟨v', -, he, hu⟩ | ⟨f, he, hu⟩
  · obtain rfl := Option.some.inj hu
    have hpcs : t.pc = 953 := hpc
    have h921' : t.regs 8 = some (.pred true) := by simpa using h921
    by_cases hrc : rowCond p L g v .warm 1 = true
    · refine PostS.lands (by simp [code, succ, pgEnter, hrc])
        (Step.checkCodeTable_append Paths1.path_entry_207_ok
          (Step.checkCodeTable_append Paths1.path_entry_203_ok Paths1.path_entry_205_ok))
        (sP_w0T ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hrc)
      all_goals simp only [sP_afterStore1 _ _ hsub0]
      exacts [by rw [hpcs], hft, hacc0, startRegs_frame hst fun _ _ => rfl,
        setupRegs_frame hsu fun _ _ => rfl, warmRegs_frame hW fun _ _ => rfl, h921', h918]
    · have hrc' : rowCond p L g v .warm 1 = false := by simpa using hrc
      refine PostS.lands (by simp [code, succ, pgEnter, hrc'])
        (Step.checkCodeTable_append Paths1.path_entry_207_ok
          (Step.checkCodeTable_append Paths1.path_entry_203_ok Paths1.path_entry_204_ok))
        (sP_w0F ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hrc')
      all_goals simp only [sP_afterStore1 _ _ hsub0]
      exacts [by rw [hpcs], hft, hacc0, startRegs_frame hst fun _ _ => rfl,
        setupRegs_frame hsu fun _ _ => rfl, warmRegs_frame hW fun _ _ => rfl, h921', h918]
  · cases hu

private theorem sP_row0_steady1 {p : Params} {L : Launch} {g : Nat} {v : V} {x : BitVec 64}
    (hx : or32 (or32 (andi (shru (tidW L g) 3) 7) (andi (shl (tidW L g) 3) 56))
      (shl (sub32 v.r56 v.rnd) 7) = x) :
    truncBits 32 (truncBits 32 x +
      truncBits 32 (if 32 ≤ (truncBits 32 (BitVec.ofInt 64 6)).toNat then 0
        else truncBits 32 (truncBits 32 (BitVec.ofInt 64 1) <<<
          (truncBits 32 (BitVec.ofInt 64 6)).toNat))) = row0 p L g v .steady 1 := by
  subst hx
  simp only [row0, add32, or32, andi, shl, shru, sub32, r32, i32, tidW, truncBits_idem,
    ge_iff_le, Fin.val_one, Nat.cast_one]

private theorem sP_s0T {p : Params} {L : Launch} {g w : Nat} {v : V} {t0 : TState}
    (hpc : t0.pc = 1424) (hft : t0.fault = none) (hsub : t0.sub = 0) (hacc : t0.acc = [])
    (hst : StartRegs p L g w t0) (hsu : SetupRegs p L g v t0) (hS : SteadyRegs p L g v t0)
    (h1401 : t0.regs 11 = some (.pred true))
    (h1398 : t0.regs 1148 = some (w32 (or32 (or32 (andi (shru (tidW L g) 3) 7)
      (andi (shl (tidW L g) 3) 56)) (shl (sub32 v.r56 v.rnd) 7))))
    (hrc : rowCond p L g v .steady 1 = true) :
    Lands (code p L g w) (Paths1.path_entry_312 ++ (Paths1.path_entry_308 ++
      Paths1.path_entry_310)) (D.mk' (.pgSt .steady 1) { v with pw := i32 0 }) t0 := by
  have h1061 : t0.regs 1061 = some (b32 (g % L.block)) := by
    have := hst.1; simp only [rStart_eq] at this; exact this
  have h1663 : t0.regs 1663 = some (b32 16) := by
    have := hst.2.2.2.1; simp only [rStart_eq] at this; exact this
  have h1086 : t0.regs 1086 = some (w32 v.ukw) := by
    have := hsu.2.1; simp only [rSetup_eq] at this; exact this
  have h1093 : t0.regs 1093 = some (w32 (i32 1)) := by
    have := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rSetup_eq] at this; exact this
  have h1094 : t0.regs 1094 = some (w32 (i32 3)) := by
    have := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rSetup_eq] at this; exact this
  have h7302 : t0.regs 7302 = some (b64 1) := by
    have := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rSetup_eq] at this; exact this
  have h7295 : t0.regs 7295 = some (b64 (L.localBase + 96)) := by
    have := hst.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rStart_eq] at this; exact this
  generalize hx : or32 (or32 (andi (shru (tidW L g) 3) 7) (andi (shl (tidW L g) 3) 56))
    (shl (sub32 v.r56 v.rnd) 7) = x1398 at h1398
  rcases t0 with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only at hpc hft hsub hacc
  subst hpc hft hsub hacc
  dsimp only at h1401 h1398 h1061 h1663 h1086 h1093 h1094 h7302 h7295 hst hsu hS
  apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
  · rw [execPath_over rfl]
    dsimp only [Paths1.path_entry_312, Paths1.path_entry_308, Paths1.path_entry_310,
      List.append]
    pcc_loader [h1401, h1398, h1061, h1086, h1093, h1094, h7302, setDst]
    rw [sP_row0_steady1 (p := p) hx]
    simp only [rowCond, reduceCtorEq, ↓reduceIte, geW_eq, scmp, PTX.compare, r32,
      sP_row0_trunc, ge_iff_le] at hrc
    simp only [hrc, Bool.bne_false, ↓reduceIte]
    pcc_loader [h7295]
  · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
    refine ⟨setupRegs_over hsu, ?_, fun _ => steadyRegs_frame hS sP_fixed_over, ?_⟩
    · intro h; cases h
    simp only [PgRegsAt, sP_regs_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, fun h => absurd h (by decide), fun _ => ⟨?_, ?_, ?_⟩,
      fun h => absurd h (by decide)⟩
    all_goals first
      | (pcc_post []; done)
      | (pcc_read_eval []
         simp only [w32, pgIdx, hiWord, shrur, add32, sub32, r32, i32, zext, mul64, r64,
           truncBits_idem, sP_row0_trunc, Nat.reducePow, Core.truncBits_64, ge_iff_le,
           sP_row0_pw]
         done)
      | (pcc_read_eval []
         rw [← hx] at h1398; simpa only [w32, or32, andi, shru, shl, sub32, r32] using h1398)

private theorem sP_s0F {p : Params} {L : Launch} {g w : Nat} {v : V} {t0 : TState}
    (hpc : t0.pc = 1424) (hft : t0.fault = none) (hsub : t0.sub = 0) (hacc : t0.acc = [])
    (hst : StartRegs p L g w t0) (hsu : SetupRegs p L g v t0) (hS : SteadyRegs p L g v t0)
    (h1401 : t0.regs 11 = some (.pred true))
    (h1398 : t0.regs 1148 = some (w32 (or32 (or32 (andi (shru (tidW L g) 3) 7)
      (andi (shl (tidW L g) 3) 56)) (shl (sub32 v.r56 v.rnd) 7))))
    (hrc : rowCond p L g v .steady 1 = false) :
    Lands (code p L g w) (Paths1.path_entry_312 ++ (Paths1.path_entry_308 ++
      Paths1.path_entry_309)) (D.mk' (.pgLd .steady 1) v) t0 := by
  have h1061 : t0.regs 1061 = some (b32 (g % L.block)) := by
    have := hst.1; simp only [rStart_eq] at this; exact this
  have h1663 : t0.regs 1663 = some (b32 16) := by
    have := hst.2.2.2.1; simp only [rStart_eq] at this; exact this
  have h1086 : t0.regs 1086 = some (w32 v.ukw) := by
    have := hsu.2.1; simp only [rSetup_eq] at this; exact this
  have h1093 : t0.regs 1093 = some (w32 (i32 1)) := by
    have := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rSetup_eq] at this; exact this
  have h1094 : t0.regs 1094 = some (w32 (i32 3)) := by
    have := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rSetup_eq] at this; exact this
  have h7302 : t0.regs 7302 = some (b64 1) := by
    have := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rSetup_eq] at this; exact this
  have h7763 : t0.regs 7763 = some (w64 (ptRow p v)) := by
    have := hS.2.2.2.2.2.2.2.2.1
    rwa [show dstRegAt 1394 = 7763 by decide +kernel] at this
  generalize hx : or32 (or32 (andi (shru (tidW L g) 3) 7) (andi (shl (tidW L g) 3) 56))
    (shl (sub32 v.r56 v.rnd) 7) = x1398 at h1398
  rcases t0 with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only at hpc hft hsub hacc
  subst hpc hft hsub hacc
  dsimp only at h1401 h1398 h1061 h1663 h1086 h1093 h1094 h7302 h7763 hst hsu hS
  apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
  · rw [execPath_over rfl]
    dsimp only [Paths1.path_entry_312, Paths1.path_entry_308, Paths1.path_entry_309,
      List.append]
    pcc_loader [h1401, h1398, h1061, h1086, h1093, h1094, h7302, setDst]
    rw [sP_row0_steady1 (p := p) hx]
    simp only [rowCond, reduceCtorEq, ↓reduceIte, geW_eq, scmp, PTX.compare, r32,
      sP_row0_trunc, ge_iff_le] at hrc
    simp only [hrc, Bool.bne_false, Bool.false_eq_true, ↓reduceIte]
    pcc_loader [h7763]
  · simp only [sP_over_over, List.cons_append, List.nil_append]
    refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
    refine ⟨setupRegs_over hsu, ?_, fun _ => steadyRegs_frame hS sP_fixed_over, ?_⟩
    · intro h; cases h
    simp only [PgRegsAt, sP_regs_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ => ?_, fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩
    · pcc_post []
    · pcc_post []
    · pcc_read_eval []
      rw [← hx] at h1398; simpa only [w32, or32, andi, shru, shl, sub32, r32] using h1398
    · pcc_post []
    · pcc_read_eval []
      simp only [w32, pgIdx, hiWord, shrur, add32, sub32, r32, i32, zext, mul64, r64,
        truncBits_idem, sP_row0_trunc, Nat.reducePow, Core.truncBits_64]
    · pcc_read_eval []
      simp only [w64, pgIdx, hiWord, shrur, add32, sub32, r32, i32, zext, mul64, r64,
        add64, wide4, mulWide, sext, shl64, truncBits_idem, sP_row0_trunc, Nat.reduceMul,
        Nat.reducePow, Core.truncBits_64, sP_s_beq, ↓reduceIte]

private theorem sP_stepAt_rwSt_steady0 {p : Params} {L : Launch} {g w : Nat} {v : V}
    {k : Fin 2} : SAt (code p L g w) ⟨.rwSt .steady 0, v, k⟩ := by
  refine sAt_of_post (hcode := Shard1.code_store_9) rfl rfl fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  obtain ⟨hpc, hft, hsub, hacc, hst, hsu, -, hsr, hpg⟩ := hat
  have hS := hsr rfl
  simp only [PgRegsAt, sP_regs_eq] at hpg
  obtain ⟨h1401, -, h1398, -, -, -, -, h2⟩ := hpg
  obtain ⟨h1420, h1422⟩ := h2 (by decide)
  have hsub0 : t.sub = 0 := by rw [hsub, hk0]; rfl
  have hacc0 : t.acc = [] := by simp [hacc, hk0, accOf]
  dsimp only [Shard1.instr_store_9] at hf
  rcases fires_st_local_or_ub (hf := hf) rfl rfl rfl rfl rfl rfl rfl rfl
    (.inl rfl) rfl rfl rfl hsub0 h1420 h1422 with ⟨v', -, he, hu⟩ | ⟨f, he, hu⟩
  · obtain rfl := Option.some.inj hu
    have hpcs : t.pc = 1423 := hpc
    have h1401' : t.regs 11 = some (.pred true) := by simpa using h1401
    by_cases hrc : rowCond p L g v .steady 1 = true
    · refine PostS.lands (by simp [code, succ, pgEnter, hrc])
        (Step.checkCodeTable_append Paths1.path_entry_312_ok
          (Step.checkCodeTable_append Paths1.path_entry_308_ok Paths1.path_entry_310_ok))
        (sP_s0T ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hrc)
      all_goals simp only [sP_afterStore1 _ _ hsub0]
      exacts [by rw [hpcs], hft, hacc0, startRegs_frame hst fun _ _ => rfl,
        setupRegs_frame hsu fun _ _ => rfl, steadyRegs_frame hS fun _ _ => rfl, h1401', h1398]
    · have hrc' : rowCond p L g v .steady 1 = false := by simpa using hrc
      refine PostS.lands (by simp [code, succ, pgEnter, hrc'])
        (Step.checkCodeTable_append Paths1.path_entry_312_ok
          (Step.checkCodeTable_append Paths1.path_entry_308_ok Paths1.path_entry_309_ok))
        (sP_s0F ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hrc')
      all_goals simp only [sP_afterStore1 _ _ hsub0]
      exacts [by rw [hpcs], hft, hacc0, startRegs_frame hst fun _ _ => rfl,
        setupRegs_frame hsu fun _ _ => rfl, steadyRegs_frame hS fun _ _ => rfl, h1401', h1398]
  · cases hu

private theorem sP_ptA :
    dstRegAt 520 = 9535 ∧ dstRegAt 522 = 5 ∧ dstRegAt 523 = 7535 ∧ dstRegAt 524 = 7536 ∧
    dstRegAt 525 = 7537 ∧ dstRegAt 526 = 7538 ∧ dstRegAt 527 = 7539 ∧ dstRegAt 531 = 7543 ∧
    dstRegAt 533 = 7545 := by
  decide +kernel

private theorem sP_sz_over {K : Nat} {m : List (Nat × Value)} {base : Nat → Option Value}
    (j : Fin 16)
    (h : (List.finRange 16).all (fun j => freshFrom (m.map Prod.fst) (cpAsyncSzAt (cpPc K j)))
      = true := by simp only [List.map_cons, List.map_nil]; decide +kernel) :
    toRegsOver m base (cpAsyncSzAt (cpPc K j)) = base (cpAsyncSzAt (cpPc K j)) :=
  toRegsOver_of_fresh (List.all_eq_true.mp h j (List.mem_finRange j))

private theorem sP_toPtP {p : Params} {L : Launch} {g w : Nat} {v : V} {per : Per} {half : Bool}
    {it it' : Fin 2} {k0 k' : Fin 2} {t t' : TState}
    (hsr : SiteRegs p L g w ⟨.ptS per half it, v, k0⟩ t)
    (hfix : ∀ r ∈ packetFixedRegs, t'.regs r = t.regs r)
    (hsz : half → ∀ j : Fin 16,
      t'.regs (cpAsyncSzAt (cpPc (pk per false) j)) = t.regs (cpAsyncSzAt (cpPc (pk per false) j)))
    (hpt : PtRegsAt p L v (pk per half) it' 0 t') :
    SiteRegs p L g w ⟨.ptP per half it', v, k'⟩ t' := by
  have hx := ptAux_frame ⟨hsr.1, hsr.2.2⟩ hfix hsz
  exact ⟨hx.1, hpt, hx.2⟩

private theorem sP_ptS0_it0 {p : Params} {L : Launch} {g w : Nat} {v : V} {t : TState}
    (hat : AtD p L g w ⟨.ptS .prime false 0, v, 0⟩ t) :
    Lands (code p L g w) (Paths1.path_entry_104 ++ Paths1.path_entry_101)
      (D.mk' (.ptP .prime false 1) v) { t with pc := t.pc + 1, sub := 0 } := by
  obtain ⟨hpc, hft, hsub, hacc, hst, hsr⟩ := hat
  have hpt := hsr.2.1
  simp only [PtRegsAt, pk, ptPPc, List.getD_cons_zero, Nat.reduceSub, Nat.reduceAdd,
    sP_ptA] at hpt
  obtain ⟨h520, h522, h523, h524, -, -⟩ := hpt
  have h7295 : t.regs 7295 = some (b64 (L.localBase + 96)) := by
    have := hst.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rStart_eq] at this; exact this
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only [Site.pc, pk, ptPPc] at hpc hft hacc hsub
  subst hpc hft hsub
  dsimp only at h520 h522 h523 h524 h7295 hst hsr hacc
  apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
  · rw [execPath_over rfl]
    dsimp only [Paths1.path_entry_104, Paths1.path_entry_101, List.append]
    pcc_loader [h522, h7295]
  · refine ⟨rfl, rfl, rfl, hacc, startRegs_over hst,
      sP_toPtP hsr sP_fixed_over (fun h => absurd h (by decide)) ?_⟩
    simp only [PtRegsAt, pk, ptPPc, List.getD_cons_zero, Nat.reduceSub, Nat.reduceAdd, sP_ptA]
    refine ⟨?_, ?_, ?_, ?_, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    all_goals pcc_post []

private theorem sP_lwA : srcRegAt 549 2 = 124 ∧ dstRegAt 541 = 1852 ∧ dstRegAt 538 = 123 := by
  decide +kernel

private theorem sP_execInstr_selp_b32 {L : Launch} {g d p : Nat} {a b : Opnd} {t : TState}
    {c : Bool} {va vb : BitVec 64}
    (hf : t.fault = none)
    (hloc : (Op.int ⟨.selp, .int .b 32, false, [some d], [a, b, .reg p]⟩).isLocal = true)
    (hp : readReg t p = .ok (.pred c))
    (ha : readValue L g t 32 a = .ok (.bits 32 va))
    (hb : readValue L g t 32 b = .ok (.bits 32 vb)) :
    execInstr [] L g ⟨none, .int ⟨.selp, .int .b 32, false, [some d], [a, b, .reg p]⟩⟩ t =
      some (PTX.next (setReg t d (.bits 32 (if c = true then va else vb)))) := by
  apply execInstr_unguarded hf hloc
  rw [execLocalA_nil, execLocal_selp (by rfl)]
  simp only [execMove, hp, bind, Except.bind]
  cases c <;> simp [DType.width, ha, hb, Value.bytes, pure, Except.pure]

private theorem sP_execPath_cons_selp {L : Launch} {g pc pc0 sub d p : Nat} {a b : Opnd}
    {rest : List (Nat × Instr)} {m : List (Nat × Value)} {regs : Nat → Option Value}
    {cf : Option Bool} {acc : List Value} {t' : TState} {c : Bool} {va vb : BitVec 64}
    (hpc : pc = pc0)
    (hloc : (Op.int ⟨.selp, .int .b 32, false, [some d], [a, b, .reg p]⟩).isLocal = true)
    (hp : readReg ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ p = .ok (.pred c))
    (ha : readValue L g ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ 32 a = .ok (.bits 32 va))
    (hb : readValue L g ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ 32 b = .ok (.bits 32 vb))
    (hrest : execPath [] L g rest
      ⟨pc + 1, toRegsOver (insReg d (.bits 32 (if c = true then va else vb)) m) regs,
        cf, sub, acc, none⟩ = some t') :
    execPath [] L g
      ((pc0, ⟨none, .int ⟨.selp, .int .b 32, false, [some d], [a, b, .reg p]⟩⟩) :: rest)
      ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ = some t' := by
  have hx := sP_execInstr_selp_b32 (L := L) (g := g) rfl hloc hp ha hb
  simp only [PTX.next, setReg_mk_toRegsOver] at hx
  exact (execPath_cons_some hpc hx).trans hrest

local macro "sP_selp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    apply sP_execPath_cons_selp
    (on_goal 1 => first | rfl | omega)
    (on_goal 1 => rfl)
    (on_goal 1 =>
      simp only [PTX.readReg, PTX.V5.Tactics.reduceToRegsOver, PTX.V5.Cert.toRegsOver_nil,
        $ts,*]; rfl)
    (on_goal 1 =>
      simp only [PTX.readValue, PTX.readBits, PTX.readReg, PTX.V5.Tactics.reduceToRegsOver,
        PTX.V5.Cert.toRegsOver_nil, bind, Except.bind, pure, Except.pure, $ts,*]; rfl)
    (on_goal 1 =>
      simp only [PTX.readValue, PTX.readBits, PTX.readReg, PTX.V5.Tactics.reduceToRegsOver,
        PTX.V5.Cert.toRegsOver_nil, bind, Except.bind, pure, Except.pure, $ts,*]; rfl)
    (try simp only [PTX.V5.Tactics.reduceInsReg])))

private theorem sP_ptS0_it1 {p : Params} {L : Launch} {g w : Nat} {v : V} {t : TState}
    (hat : AtD p L g w ⟨.ptS .prime false 1, v, 0⟩ t) :
    Lands (code p L g w) (Paths1.path_entry_104 ++ Paths1.path_entry_105)
      (D.mk' (.lw .prime false 0) v) { t with pc := t.pc + 1, sub := 0 } := by
  obtain ⟨hpc, hft, hsub, hacc, hst, hsr⟩ := hat
  have hpt := hsr.2.1
  have hsu := hsr.1
  simp only [PtRegsAt, pk, ptPPc, List.getD_cons_zero, Nat.reduceSub, Nat.reduceAdd,
    sP_ptA] at hpt
  obtain ⟨-, h522, -, -, -, -⟩ := hpt
  have h1062 : t.regs 1062 = some (b32 w) := by
    have := hst.2.1; simp only [rStart_eq] at this; exact this
  have h1081 : t.regs 1081 = some (w32 (andi (shru (tidW L g) 3) 7)) := by
    have := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rSetup_eq] at this; exact this
  have h1092 : t.regs 1092 = some (w32 v.su.r32) := by
    have := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rSetup_eq] at this; exact this
  have h1086 : t.regs 1086 = some (w32 v.ukw) := by
    have := hsu.2.1; simp only [rSetup_eq] at this; exact this
  have h121 : t.regs 121 = some (.pred v.su.p119) := by
    have := hsu.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rSetup_eq] at this; exact this
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only [Site.pc, pk, ptPPc, List.getD_cons_zero, Nat.reduceAdd] at hpc hft hacc hsub
  have hacc' : acc = [] := by simpa [accOf] using hacc
  subst hpc hft hsub hacc'
  dsimp only at h522 h1062 h1081 h1092 h1086 h121 hst hsu
  apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
  · rw [execPath_over rfl]
    dsimp only [Paths1.path_entry_104, Paths1.path_entry_105, List.append]
    pcc_loader [h522, h1062, h1081, h1092, h1086]
    sP_selp [h121]
    pcc_loader []
  · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ⟨setupRegs_over hsu,
      fun j hj => absurd hj (Nat.not_lt_zero _), ?_, ?_⟩, ?_, fun h => absurd h (by decide)⟩
    all_goals simp only [sP_lwA, cpPc, pk, List.getD_cons_zero, Fin.val_zero, Nat.reduceSub,
      Nat.reduceMul]
    · pcc_read_eval []
      cases hc : v.su.p119 <;> simp [hc, lenPrime, sel, sub32, add32, r32, i32, w32,
        truncBits_idem]
    · simp only [not14, scmpi_eq_setp, compare, warpW]
      pcc_read_eval []
    · intro _
      pcc_read_eval []
      cases hc : v.su.p119 <;> simp [hc, lenPrime, sel, sub32, add32, r32, i32,
        truncBits_idem, scmpi_eq_setp, compare]

private theorem sP_stepAt_ptS0 {p : Params} {L : Launch} {g w : Nat} {it : Fin 2} {v : V}
    {k : Fin 2} : SAt (code p L g w) ⟨.ptS .prime false it, v, k⟩ := by
  refine sAt_of_post (hcode := Shard1.code_store_2) rfl rfl fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  subst hk0
  have hpt := hat.2.2.2.2.2.2.1
  simp only [PtRegsAt, pk, ptPPc, List.getD_cons_zero, Nat.reduceSub, Nat.reduceAdd,
    sP_ptA] at hpt
  obtain ⟨h531, h533⟩ := (hpt.2.2.2.2.2 (by decide)).2
  have hsub0 : t.sub = 0 := hat.2.2.1
  dsimp only [Shard1.instr_store_2] at hf
  rcases fires_st_local_or_ub (hf := hf) rfl rfl rfl rfl rfl rfl rfl rfl
    (.inr rfl) rfl rfl rfl hsub0 h533 h531 with ⟨v', -, he, hu⟩ | ⟨f, he, hu⟩
  · obtain rfl := Option.some.inj hu
    rw [sP_afterStore1 _ _ hsub0]
    fin_cases it
    · exact PostS.lands (by simp [code, succ])
        (Step.checkCodeTable_append Paths1.path_entry_104_ok Paths1.path_entry_101_ok)
        (sP_ptS0_it0 hat)
    · exact PostS.lands (by simp [code, succ, pkStart])
        (Step.checkCodeTable_append Paths1.path_entry_104_ok Paths1.path_entry_105_ok)
        (sP_ptS0_it1 hat)
  · cases hu


private theorem sP_ptB :
    dstRegAt 785 = 9536 ∧ dstRegAt 787 = 6 ∧ dstRegAt 788 = 7599 ∧ dstRegAt 789 = 7600 ∧
    dstRegAt 790 = 7601 ∧ dstRegAt 791 = 7602 ∧ dstRegAt 792 = 7603 ∧ dstRegAt 796 = 7607 ∧
    dstRegAt 798 = 7609 ∧ dstRegAt 803 = 164 ∧ dstRegAt 538 = 123 ∧ dstRegAt 675 = 7177 := by
  decide +kernel

private theorem sP_ptS1_it0 {p : Params} {L : Launch} {g w : Nat} {v : V} {t : TState}
    (hat : AtD p L g w ⟨.ptS .prime true 0, v, 0⟩ t) :
    Lands (code p L g w) (Paths1.path_entry_182 ++ Paths1.path_entry_179)
      (D.mk' (.ptP .prime true 1) v) { t with pc := t.pc + 1, sub := 0 } := by
  obtain ⟨hpc, hft, hsub, hacc, hst, hsr⟩ := hat
  have hpt := hsr.2.1
  simp only [PtRegsAt, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceSub,
    Nat.reduceAdd, sP_ptB] at hpt
  obtain ⟨-, h522, -, -, -, -⟩ := hpt
  have h7295 : t.regs 7295 = some (b64 (L.localBase + 96)) := by
    have := hst.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rStart_eq] at this; exact this
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only [Site.pc, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd]
    at hpc hft hacc hsub
  subst hpc hft hsub
  dsimp only at h522 h7295 hst hsr hacc
  apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
  · rw [execPath_over rfl]
    dsimp only [Paths1.path_entry_182, Paths1.path_entry_179, List.append]
    pcc_loader [h522, h7295]
  · refine ⟨rfl, rfl, rfl, hacc, startRegs_over hst,
      sP_toPtP hsr sP_fixed_over (fun _ j => sP_sz_over j) ?_⟩
    simp only [PtRegsAt, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceSub,
      Nat.reduceAdd, sP_ptB]
    refine ⟨?_, ?_, ?_, ?_, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    all_goals pcc_post []

private theorem sP_ptS1_it1 {p : Params} {L : Launch} {g w : Nat} {v : V} {t : TState}
    (hat : AtD p L g w ⟨.ptS .prime true 1, v, 0⟩ t) :
    Lands (code p L g w) (Paths1.path_entry_182 ++ Paths1.path_entry_183)
      (D.mk' (.lw .prime true 0) v) { t with pc := t.pc + 1, sub := 0 } := by
  obtain ⟨hpc, hft, hsub, hacc, hst, hsr⟩ := hat
  have hpt := hsr.2.1
  have hsu := hsr.1
  have hsz := hsr.2.2.1 rfl
  have h538 := (hsr.2.2.2.1 ⟨rfl, rfl⟩).1
  have h675 := (hsr.2.2.2.1 ⟨rfl, rfl⟩).2
  simp only [PtRegsAt, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceSub,
    Nat.reduceAdd, sP_ptB] at hpt
  obtain ⟨-, h522, -, -, -, -⟩ := hpt
  have h1089 : t.regs 1089 = some (w32 v.su.r29) := by
    have := hsu.2.2.2.2.2.2.2.2.2.1; simp only [rSetup_eq] at this; exact this
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only [Site.pc, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd]
    at hpc hft hacc hsub
  have hacc' : acc = [] := by simpa [accOf] using hacc
  subst hpc hft hsub hacc'
  simp only [sP_ptB] at h538 h675
  dsimp only at h522 h1089 hst hsu hsz h538 h675
  apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
  · rw [execPath_over rfl]
    dsimp only [Paths1.path_entry_182, Paths1.path_entry_183, List.append]
    pcc_loader [h522, h1089]
  · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ⟨setupRegs_over hsu,
      szReady_frame hsz fun j _ => sP_sz_over j, ?_, ?_, ?_⟩, fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩
    all_goals simp only [sP_ptB]
    · pcc_post [h538]
    · pcc_post [h675]
    · pcc_read_eval []

private theorem sP_stepAt_ptS1 {p : Params} {L : Launch} {g w : Nat} {it : Fin 2} {v : V}
    {k : Fin 2} : SAt (code p L g w) ⟨.ptS .prime true it, v, k⟩ := by
  refine sAt_of_post (hcode := Shard1.code_store_3) rfl rfl
    fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  subst hk0
  have hpt := hat.2.2.2.2.2.2.1
  simp only [PtRegsAt, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceSub,
    Nat.reduceAdd, sP_ptB] at hpt
  obtain ⟨h796, h798⟩ := (hpt.2.2.2.2.2 (by decide)).2
  have hsub0 : t.sub = 0 := hat.2.2.1
  dsimp only [Shard1.instr_store_3] at hf
  rcases fires_st_local_or_ub (hf := hf) rfl rfl rfl rfl rfl rfl rfl rfl
    (.inr rfl) rfl rfl rfl hsub0 h798 h796 with ⟨v', -, he, hu⟩ | ⟨f, he, hu⟩
  · obtain rfl := Option.some.inj hu
    rw [sP_afterStore1 _ _ hsub0]
    fin_cases it
    · exact PostS.lands (by simp [code, succ])
        (Step.checkCodeTable_append Paths1.path_entry_182_ok Paths1.path_entry_179_ok)
        (sP_ptS1_it0 hat)
    · exact PostS.lands (by simp [code, succ, pkStart])
        (Step.checkCodeTable_append Paths1.path_entry_182_ok Paths1.path_entry_183_ok)
        (sP_ptS1_it1 hat)
  · cases hu


private theorem sP_ptF :
    dstRegAt 1614 = 9540 ∧ dstRegAt 1616 = 13 ∧ dstRegAt 1617 = 7813 ∧ dstRegAt 1618 = 7814 ∧
    dstRegAt 1619 = 7815 ∧ dstRegAt 1620 = 7816 ∧ dstRegAt 1621 = 7817 ∧ dstRegAt 1625 = 7821 ∧
    dstRegAt 1627 = 7823 := by
  decide +kernel


private theorem sP_ptS5_it0 {p : Params} {L : Launch} {g w : Nat} {v : V} {t : TState}
    (hat : AtD p L g w ⟨.ptS .steady true 0, v, 0⟩ t) :
    Lands (code p L g w) (Paths1.path_entry_360 ++ Paths1.path_entry_357)
      (D.mk' (.ptP .steady true 1) v) { t with pc := t.pc + 1, sub := 0 } := by
  obtain ⟨hpc, hft, hsub, hacc, hst, hsr⟩ := hat
  have hpt := hsr.2.1
  simp only [PtRegsAt, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceSub,
    Nat.reduceAdd, sP_ptF] at hpt
  obtain ⟨-, h522, -, -, -, -⟩ := hpt
  have h7295 : t.regs 7295 = some (b64 (L.localBase + 96)) := by
    have := hst.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rStart_eq] at this; exact this
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only [Site.pc, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd]
    at hpc hft hacc hsub
  subst hpc hft hsub
  dsimp only at h522 h7295 hst hsr hacc
  apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
  · rw [execPath_over rfl]
    dsimp only [Paths1.path_entry_360, Paths1.path_entry_357, List.append]
    pcc_loader [h522, h7295]
  · refine ⟨rfl, rfl, rfl, hacc, startRegs_over hst,
      sP_toPtP hsr sP_fixed_over (fun _ j => sP_sz_over j) ?_⟩
    simp only [PtRegsAt, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceSub,
    Nat.reduceAdd, sP_ptF]
    refine ⟨?_, ?_, ?_, ?_, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    all_goals pcc_post []

private theorem sP_ptS5_it1 {p : Params} {L : Launch} {g w : Nat} {v : V} {t : TState}
    (hat : AtD p L g w ⟨.ptS .steady true 1, v, 0⟩ t) :
    Lands (code p L g w) Paths1.path_entry_360
      (D.mk' (.lw .steady true 0) v) { t with pc := t.pc + 1, sub := 0 } := by
  obtain ⟨hpc, hft, hsub, hacc, hst, hsr⟩ := hat
  have hpt := hsr.2.1
  have hsu := hsr.1
  have hsz := hsr.2.2.1 rfl
  have hS := hsr.2.2.2.2.2.2.2.1 rfl
  obtain ⟨h1605, h1609, h1607, hrow⟩ := hsr.2.2.2.2.2.2.2.2.2 ⟨rfl, rfl⟩
  simp only [PtRegsAt, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceSub,
    Nat.reduceAdd, sP_ptF] at hpt
  obtain ⟨-, h522, -, -, -, -⟩ := hpt
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only [Site.pc, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd]
    at hpc hft hacc hsub
  have hacc' : acc = [] := by simpa [accOf] using hacc
  subst hpc hft hsub hacc'
  dsimp only at h522 hst hsu hsz hS h1605 h1609 h1607 hrow
  apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
  · rw [execPath_over rfl]
    dsimp only [Paths1.path_entry_360]
    pcc_loader [h522]
  · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ⟨setupRegs_over hsu,
      szReady_frame hsz fun j _ => sP_sz_over j, steadyRegs_frame hS sP_fixed_over,
      ?_, ?_, ?_, steadyRowRegs_frame hrow sP_fixed_over⟩, fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩
    · pcc_post [h1605]
    · pcc_post [h1609]
    · pcc_post [h1607]

private theorem sP_stepAt_ptS5 {p : Params} {L : Launch} {g w : Nat} {it : Fin 2} {v : V}
    {k : Fin 2} : SAt (code p L g w) ⟨.ptS .steady true it, v, k⟩ := by
  refine sAt_of_post (hcode := Shard1.code_store_11) rfl rfl
    fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  subst hk0
  have hpt := hat.2.2.2.2.2.2.1
  simp only [PtRegsAt, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceSub,
    Nat.reduceAdd, sP_ptF] at hpt
  obtain ⟨h1625, h1627⟩ := (hpt.2.2.2.2.2 (by decide)).2
  have hsub0 : t.sub = 0 := hat.2.2.1
  dsimp only [Shard1.instr_store_11] at hf
  rcases fires_st_local_or_ub (hf := hf) rfl rfl rfl rfl rfl rfl rfl rfl
    (.inr rfl) rfl rfl rfl hsub0 h1627 h1625 with ⟨v', -, he, hu⟩ | ⟨f, he, hu⟩
  · obtain rfl := Option.some.inj hu
    rw [sP_afterStore1 _ _ hsub0]
    fin_cases it
    · exact PostS.lands (by simp [code, succ])
        (Step.checkCodeTable_append Paths1.path_entry_360_ok
          Paths1.path_entry_357_ok)
        (sP_ptS5_it0 hat)
    · exact PostS.lands (by simp [code, succ, pkStart])
        Paths1.path_entry_360_ok
        (sP_ptS5_it1 hat)
  · cases hu


private theorem sP_ptD :
    dstRegAt 1209 = 9538 ∧ dstRegAt 1211 = 10 ∧ dstRegAt 1212 = 7708 ∧ dstRegAt 1213 = 7709 ∧
    dstRegAt 1214 = 7710 ∧ dstRegAt 1215 = 7711 ∧ dstRegAt 1216 = 7712 ∧ dstRegAt 1220 = 7716 ∧
    dstRegAt 1222 = 7718 := by
  decide +kernel

private theorem sP_ptD2 : dstRegAt 1227 = 2066 ∧ dstRegAt 1233 = 2072 ∧ dstRegAt 1237 = 2076 ∧
    dstRegAt 1140 = 1139 ∧ dstRegAt 1204 = 1141 ∧ dstRegAt 1142 = 2064 := by
  decide +kernel

private theorem sP_ptS3_it0 {p : Params} {L : Launch} {g w : Nat} {v : V} {t : TState}
    (hat : AtD p L g w ⟨.ptS .warm true 0, v, 0⟩ t) :
    Lands (code p L g w) (Paths1.path_entry_275 ++ Paths1.path_entry_272)
      (D.mk' (.ptP .warm true 1) v) { t with pc := t.pc + 1, sub := 0 } := by
  obtain ⟨hpc, hft, hsub, hacc, hst, hsr⟩ := hat
  have hpt := hsr.2.1
  simp only [PtRegsAt, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceSub,
    Nat.reduceAdd, sP_ptD] at hpt
  obtain ⟨-, h522, -, -, -, -⟩ := hpt
  have h7295 : t.regs 7295 = some (b64 (L.localBase + 96)) := by
    have := hst.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rStart_eq] at this; exact this
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only [Site.pc, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd]
    at hpc hft hacc hsub
  subst hpc hft hsub
  dsimp only at h522 h7295 hst hsr hacc
  apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
  · rw [execPath_over rfl]
    dsimp only [Paths1.path_entry_275, Paths1.path_entry_272, List.append]
    pcc_loader [h522, h7295]
  · refine ⟨rfl, rfl, rfl, hacc, startRegs_over hst,
      sP_toPtP hsr sP_fixed_over (fun _ j => sP_sz_over j) ?_⟩
    simp only [PtRegsAt, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceSub,
    Nat.reduceAdd, sP_ptD]
    refine ⟨?_, ?_, ?_, ?_, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    all_goals pcc_post []

private theorem sP_ptS3_it1 {p : Params} {L : Launch} {g w : Nat} {v : V} {t : TState}
    (hat : AtD p L g w ⟨.ptS .warm true 1, v, 0⟩ t) :
    Lands (code p L g w) (Paths1.path_entry_275 ++ Paths1.path_entry_276)
      (D.mk' (.lw .warm true 0) v) { t with pc := t.pc + 1, sub := 0 } := by
  obtain ⟨hpc, hft, hsub, hacc, hst, hsr⟩ := hat
  have hpt := hsr.2.1
  have hsu := hsr.1
  have hsz := hsr.2.2.1 rfl
  have hW := hsr.2.2.2.2.1 rfl
  obtain ⟨h1140, h1204, h1142⟩ := hsr.2.2.2.2.2.2.1 ⟨rfl, rfl⟩
  simp only [PtRegsAt, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceSub,
    Nat.reduceAdd, sP_ptD] at hpt
  obtain ⟨-, h522, -, -, -, -⟩ := hpt
  have h1061 : t.regs 1061 = some (b32 (g % L.block)) := by
    have := hst.1; simp only [rStart_eq] at this; exact this
  have h2535 : t.regs 2535 = some (b32 L.sharedBase) := by
    have := hst.2.2.2.2.1; simp only [rStart_eq] at this; exact this
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only [Site.pc, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd]
    at hpc hft hacc hsub
  have hacc' : acc = [] := by simpa [accOf] using hacc
  subst hpc hft hsub hacc'
  simp only [sP_ptD2] at h1140 h1204 h1142
  dsimp only at h522 h1061 h2535 hst hsu hsz hW h1140 h1204 h1142
  apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
  · rw [execPath_over rfl]
    dsimp only [Paths1.path_entry_275, Paths1.path_entry_276, List.append]
    pcc_loader [h522, h1061, h2535]
  · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ⟨setupRegs_over hsu,
      szReady_frame hsz fun j _ => sP_sz_over j, sP_warm_frame hW sP_warm_over,
      ?_, ?_, ?_, ?_, ?_, ?_⟩, fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩
    all_goals simp only [sP_ptD2]
    · pcc_post [h1140]
    · pcc_post [h1204]
    · pcc_read_eval []
    · simp only [PTX.V5.Tactics.reduceToRegsOver, swz, xor32, andi, shru, addi, add32, shl,
        r32, i32, sbW, tidW, truncBits_idem, w32]
    · simp only [PTX.V5.Tactics.reduceToRegsOver, swz, xor32, andi, shru, addi, add32, shl,
        r32, i32, sbW, tidW, truncBits_idem, w32]
    · pcc_post [h1142]

private theorem sP_stepAt_ptS3 {p : Params} {L : Launch} {g w : Nat} {it : Fin 2} {v : V}
    {k : Fin 2} : SAt (code p L g w) ⟨.ptS .warm true it, v, k⟩ := by
  refine sAt_of_post (hcode := Shard1.code_store_7) rfl rfl
    fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  subst hk0
  have hpt := hat.2.2.2.2.2.2.1
  simp only [PtRegsAt, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceSub,
    Nat.reduceAdd, sP_ptD] at hpt
  obtain ⟨h1220, h1222⟩ := (hpt.2.2.2.2.2 (by decide)).2
  have hsub0 : t.sub = 0 := hat.2.2.1
  dsimp only [Shard1.instr_store_7] at hf
  rcases fires_st_local_or_ub (hf := hf) rfl rfl rfl rfl rfl rfl rfl rfl
    (.inr rfl) rfl rfl rfl hsub0 h1222 h1220 with ⟨v', -, he, hu⟩ | ⟨f, he, hu⟩
  · obtain rfl := Option.some.inj hu
    rw [sP_afterStore1 _ _ hsub0]
    fin_cases it
    · exact PostS.lands (by simp [code, succ])
        (Step.checkCodeTable_append Paths1.path_entry_275_ok Paths1.path_entry_272_ok)
        (sP_ptS3_it0 hat)
    · exact PostS.lands (by simp [code, succ, pkStart])
        (Step.checkCodeTable_append Paths1.path_entry_275_ok Paths1.path_entry_276_ok)
        (sP_ptS3_it1 hat)
  · cases hu


private theorem sP_ptC :
    dstRegAt 963 = 9537 ∧ dstRegAt 965 = 9 ∧ dstRegAt 966 = 7654 ∧ dstRegAt 967 = 7655 ∧
    dstRegAt 968 = 7656 ∧ dstRegAt 969 = 7657 ∧ dstRegAt 970 = 7658 ∧ dstRegAt 974 = 7662 ∧
    dstRegAt 976 = 7664 := by
  decide +kernel

private theorem sP_ptC2 : dstRegAt 991 = 1988 ∧ dstRegAt 995 = 1992 ∧ dstRegAt 1001 = 1997 ∧
    srcRegAt 1011 2 = 169 ∧ dstRegAt 958 = 1122 ∧ dstRegAt 926 = 1119 ∧ dstRegAt 907 = 1116 ∧
    dstRegAt 913 = 7174 := by
  decide +kernel

private theorem sP_ptS2_it0 {p : Params} {L : Launch} {g w : Nat} {v : V} {t : TState}
    (hat : AtD p L g w ⟨.ptS .warm false 0, v, 0⟩ t) :
    Lands (code p L g w) (Paths1.path_entry_215 ++ Paths1.path_entry_212)
      (D.mk' (.ptP .warm false 1) v) { t with pc := t.pc + 1, sub := 0 } := by
  obtain ⟨hpc, hft, hsub, hacc, hst, hsr⟩ := hat
  have hpt := hsr.2.1
  simp only [PtRegsAt, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceSub,
    Nat.reduceAdd, sP_ptC] at hpt
  obtain ⟨-, h522, -, -, -, -⟩ := hpt
  have h7295 : t.regs 7295 = some (b64 (L.localBase + 96)) := by
    have := hst.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rStart_eq] at this; exact this
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only [Site.pc, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd]
    at hpc hft hacc hsub
  subst hpc hft hsub
  dsimp only at h522 h7295 hst hsr hacc
  apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
  · rw [execPath_over rfl]
    dsimp only [Paths1.path_entry_215, Paths1.path_entry_212, List.append]
    pcc_loader [h522, h7295]
  · refine ⟨rfl, rfl, rfl, hacc, startRegs_over hst,
      sP_toPtP hsr sP_fixed_over (fun h => absurd h (by decide)) ?_⟩
    simp only [PtRegsAt, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceSub,
    Nat.reduceAdd, sP_ptC]
    refine ⟨?_, ?_, ?_, ?_, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    all_goals pcc_post []

private theorem sP_setp1000 {L : Launch} {g : Nat} {m : List (Nat × Value)}
    {regs : Nat → Option Value}
    {cf : Option Bool} {a : BitVec 64} {rest : List (Nat × Instr)} {t' : TState}
    (ha : toRegsOver m regs 1993 = some (w32 a))
    (hrest : execPath [] L g rest
      ⟨1001, toRegsOver ((dstRegAt 1000, .pred (scmpi .lt .s a 0)) :: m) regs,
        cf, 0, [], none⟩ = some t') :
    execPath [] L g ((1000, ⟨none, .int ⟨.setp .lt none, .int .s 32, false, [some 168],
      [.reg 1993, .imm 0]⟩⟩) :: rest) ⟨1000, toRegsOver m regs, cf, 0, [], none⟩ = some t' := by
  pcc_loader [ha]
  exact hrest

private theorem sP_setp1002 {L : Launch} {g : Nat} {m : List (Nat × Value)}
    {regs : Nat → Option Value}
    {cf : Option Bool} {a : BitVec 64} {t' : TState}
    (ha : toRegsOver m regs 1997 = some (w32 a))
    (hrest : some (⟨1003, toRegsOver ((dstRegAt 1002, .pred (scmpi .gt .s a 0)) :: m) regs,
      cf, 0, [], none⟩ : TState) = some t') :
    execPath [] L g [(1002, ⟨none, .int ⟨.setp .gt none, .int .s 32, false, [some 169],
      [.reg 1997, .imm 0]⟩⟩)] ⟨1002, toRegsOver m regs, cf, 0, [], none⟩ = some t' := by
  pcc_loader [ha]
  exact hrest

private theorem sP_ptS2_it1 {p : Params} {L : Launch} {g w : Nat} {v : V} {t : TState}
    (hat : AtD p L g w ⟨.ptS .warm false 1, v, 0⟩ t) :
    Lands (code p L g w) (Paths1.path_entry_215 ++ Paths1.path_entry_216)
      (D.mk' (.lw .warm false 0)
        { v with len := (sel (scmpi .lt .s (startWarm v) 0) (i32 0) (lenWarm L g v)) })
      { t with pc := t.pc + 1, sub := 0 } := by
  obtain ⟨hpc, hft, hsub, hacc, hst, hsr⟩ := hat
  have hpt := hsr.2.1
  have hsu := hsr.1
  have hW := hsr.2.2.2.2.1 rfl
  have h958 := hsr.2.2.2.2.2.1 ⟨rfl, Bool.false_ne_true⟩
  simp only [PtRegsAt, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceSub,
    Nat.reduceAdd, sP_ptC] at hpt
  obtain ⟨-, h522, -, -, -, -⟩ := hpt
  have h1061 : t.regs 1061 = some (b32 (g % L.block)) := by
    have := hst.1; simp only [rStart_eq] at this; exact this
  have h2535 : t.regs 2535 = some (b32 L.sharedBase) := by
    have := hst.2.2.2.2.1; simp only [rStart_eq] at this; exact this
  have h1086 : t.regs 1086 = some (w32 v.ukw) := by
    have := hsu.2.1; simp only [rSetup_eq] at this; exact this
  have h1119 := hW.2.2.2.2.2.2.2.2
  have h1116 := hW.2.2.2.2.1
  have h7174 := hW.1
  simp only [sP_ptC2] at h958 h1119 h1116 h7174
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only [Site.pc, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd]
    at hpc hft hacc hsub
  have hacc' : acc = [] := by simpa [accOf] using hacc
  subst hpc hft hsub hacc'
  dsimp only at h522 h1061 h2535 h1086 h1119 h1116 h7174 h958 hst hsu hW
  apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
  · rw [execPath_over rfl, execPath_core_eq (by decide +kernel),
      ← List.take_append_drop 19 Paths1.path_entry_216]
    generalize hT : List.drop 19 Paths1.path_entry_216 = T
    dsimp only [Paths1.path_entry_215, Paths1.path_entry_216, List.take, List.append]
    pcc_loader [h522, h1061, h2535, h1086, h1119, h1116, h7174]
    subst hT
    dsimp only [Paths1.path_entry_216, List.drop]
    apply sP_setp1000 (by simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl)
    sP_selp []
    apply sP_setp1002 (by simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl)
    rfl
  · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ⟨setupRegs_over hsu,
      fun j hj => absurd hj (Nat.not_lt_zero _), sP_warm_frame hW sP_warm_over,
      ?_, ?_, ?_, ?_⟩, ?_, fun h => absurd h (by decide)⟩
    all_goals simp only [sP_ptC2, cpPc, pk, List.getD_cons_zero, List.getD_cons_succ,
      Fin.val_zero, Nat.reduceSub, Nat.reduceMul]
    · pcc_post [h958]
    · simp only [PTX.V5.Tactics.reduceToRegsOver, swz, xor32, andi, shru, addi, add32, shl, or32,
        rowsAt, r32, i32, sbW, tidW, truncBits_idem, w32]
    · simp only [PTX.V5.Tactics.reduceToRegsOver, swz, xor32, andi, shru, addi, add32, shl, or32,
        rowsAt, r32, i32, sbW, tidW, truncBits_idem, w32]
    · simp only [PTX.V5.Tactics.reduceToRegsOver, sel, scmpi_eq_setp, compare, lenWarm,
        startWarm, sub32, or32, andi, shru, shl, r32, i32, tidW, truncBits_idem, w32]
    · intro _
      simp only [PTX.V5.Tactics.reduceToRegsOver, sel, scmpi_eq_setp, compare, lenWarm,
        startWarm, sub32, or32, andi, shru, shl, r32, i32, tidW, truncBits_idem,
        reduceCtorEq, ↓reduceIte, ge_iff_le, Nat.cast_zero, mul_zero]

private theorem sP_stepAt_ptS2 {p : Params} {L : Launch} {g w : Nat} {it : Fin 2} {v : V}
    {k : Fin 2} : SAt (code p L g w) ⟨.ptS .warm false it, v, k⟩ := by
  refine sAt_of_post (hcode := Shard1.code_store_6) rfl rfl
    fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  subst hk0
  have hpt := hat.2.2.2.2.2.2.1
  simp only [PtRegsAt, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceSub,
    Nat.reduceAdd, sP_ptC] at hpt
  obtain ⟨h974, h976⟩ := (hpt.2.2.2.2.2 (by decide)).2
  have hsub0 : t.sub = 0 := hat.2.2.1
  dsimp only [Shard1.instr_store_6] at hf
  rcases fires_st_local_or_ub (hf := hf) rfl rfl rfl rfl rfl rfl rfl rfl
    (.inr rfl) rfl rfl rfl hsub0 h976 h974 with ⟨v', -, he, hu⟩ | ⟨f, he, hu⟩
  · obtain rfl := Option.some.inj hu
    rw [sP_afterStore1 _ _ hsub0]
    fin_cases it
    · exact PostS.lands (by simp [code, succ])
        (Step.checkCodeTable_append Paths1.path_entry_215_ok Paths1.path_entry_212_ok)
        (sP_ptS2_it0 hat)
    · exact PostS.lands (by simp [code, succ, pkStart])
        (Step.checkCodeTable_append Paths1.path_entry_215_ok Paths1.path_entry_216_ok)
        (sP_ptS2_it1 hat)
  · cases hu


private theorem sP_ptE :
    dstRegAt 1433 = 9539 ∧ dstRegAt 1435 = 12 ∧ dstRegAt 1436 = 7769 ∧ dstRegAt 1437 = 7770 ∧
    dstRegAt 1438 = 7771 ∧ dstRegAt 1439 = 7772 ∧ dstRegAt 1440 = 7773 ∧ dstRegAt 1444 = 7777 ∧
    dstRegAt 1446 = 7779 := by
  decide +kernel

private theorem sP_ptE2 : dstRegAt 1459 = 1152 ∧ dstRegAt 1463 = 1153 ∧ dstRegAt 1467 = 2155 ∧
    srcRegAt 1476 2 = 212 ∧ dstRegAt 1428 = 1151 ∧ dstRegAt 1396 = 1144 ∧ dstRegAt 1397 = 1145 ∧
    dstRegAt 1387 = 1146 ∧ dstRegAt 1389 = 1147 := by
  decide +kernel

private theorem sP_setp1468 {L : Launch} {g : Nat} {m : List (Nat × Value)}
    {regs : Nat → Option Value}
    {cf : Option Bool} {a : BitVec 64} {t' : TState}
    (ha : toRegsOver m regs 2155 = some (w32 a))
    (hrest : some (⟨1469, toRegsOver ((dstRegAt 1468, .pred (scmpi .gt .s a 0)) :: m) regs,
      cf, 0, [], none⟩ : TState) = some t') :
    execPath [] L g [(1468, ⟨none, .int ⟨.setp .gt none, .int .s 32, false, [some 212],
      [.reg 2155, .imm 0]⟩⟩)] ⟨1468, toRegsOver m regs, cf, 0, [], none⟩ = some t' := by
  pcc_loader [ha]
  exact hrest

private theorem sP_ptS4_it0 {p : Params} {L : Launch} {g w : Nat} {v : V} {t : TState}
    (hat : AtD p L g w ⟨.ptS .steady false 0, v, 0⟩ t) :
    Lands (code p L g w) (Paths1.path_entry_320 ++ Paths1.path_entry_317)
      (D.mk' (.ptP .steady false 1) v) { t with pc := t.pc + 1, sub := 0 } := by
  obtain ⟨hpc, hft, hsub, hacc, hst, hsr⟩ := hat
  have hpt := hsr.2.1
  simp only [PtRegsAt, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceSub,
    Nat.reduceAdd, sP_ptE] at hpt
  obtain ⟨-, h522, -, -, -, -⟩ := hpt
  have h7295 : t.regs 7295 = some (b64 (L.localBase + 96)) := by
    have := hst.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rStart_eq] at this; exact this
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only [Site.pc, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd]
    at hpc hft hacc hsub
  subst hpc hft hsub
  dsimp only at h522 h7295 hst hsr hacc
  apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
  · rw [execPath_over rfl]
    dsimp only [Paths1.path_entry_320, Paths1.path_entry_317, List.append]
    pcc_loader [h522, h7295]
  · refine ⟨rfl, rfl, rfl, hacc, startRegs_over hst,
      sP_toPtP hsr sP_fixed_over (fun h => absurd h (by decide)) ?_⟩
    simp only [PtRegsAt, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceSub,
    Nat.reduceAdd, sP_ptE]
    refine ⟨?_, ?_, ?_, ?_, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    all_goals pcc_post []

private theorem sP_ptS4_it1 {p : Params} {L : Launch} {g w : Nat} {v : V} {t : TState}
    (hat : AtD p L g w ⟨.ptS .steady false 1, v, 0⟩ t) :
    Lands (code p L g w) (Paths1.path_entry_320 ++ Paths1.path_entry_321)
      (D.mk' (.lw .steady false 0)
        { v with len := (sel (scmpi .lt .s (startWarm v) 0) (i32 0) (lenSteady L g v)) })
      { t with pc := t.pc + 1, sub := 0 } := by
  obtain ⟨hpc, hft, hsub, hacc, hst, hsr⟩ := hat
  have hpt := hsr.2.1
  have hsu := hsr.1
  have hS := hsr.2.2.2.2.2.2.2.1 rfl
  have h1428 := hsr.2.2.2.2.2.2.2.2.1 ⟨rfl, Bool.false_ne_true⟩
  simp only [PtRegsAt, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceSub,
    Nat.reduceAdd, sP_ptE] at hpt
  obtain ⟨-, h522, -, -, -, -⟩ := hpt
  have h1061 : t.regs 1061 = some (b32 (g % L.block)) := by
    have := hst.1; simp only [rStart_eq] at this; exact this
  have h2535 : t.regs 2535 = some (b32 L.sharedBase) := by
    have := hst.2.2.2.2.1; simp only [rStart_eq] at this; exact this
  have h1086 : t.regs 1086 = some (w32 v.ukw) := by
    have := hsu.2.1; simp only [rSetup_eq] at this; exact this
  have h1144 := hS.2.2.2.1
  have h1145 := hS.2.2.2.2.1
  have h1146 := hS.2.2.2.2.2.1
  have h1147 := hS.2.2.2.2.2.2.1
  simp only [sP_ptE2] at h1428 h1144 h1145 h1146 h1147
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only [Site.pc, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd]
    at hpc hft hacc hsub
  have hacc' : acc = [] := by simpa [accOf] using hacc
  subst hpc hft hsub hacc'
  dsimp only at h522 h1061 h2535 h1086 h1144 h1145 h1146 h1147 h1428 hst hsu hS
  apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
  · rw [execPath_over rfl]
    dsimp only [Paths1.path_entry_320, Paths1.path_entry_321, List.append]
    pcc_loader [h522, h1061, h2535, h1086, h1144, h1145, h1146, h1147]
    sP_selp []
    apply sP_setp1468 (by simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl)
    rfl
  · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ⟨setupRegs_over hsu,
      fun j hj => absurd hj (Nat.not_lt_zero _), sP_steady_frame hS sP_steady_over,
      ?_, ?_, ?_, ?_⟩, ?_, fun h => absurd h (by decide)⟩
    all_goals simp only [sP_ptE2, cpPc, pk, List.getD_cons_zero,
      List.getD_cons_succ, Fin.val_zero, Nat.reduceSub, Nat.reduceMul]
    · pcc_post [h1428]
    · simp only [PTX.V5.Tactics.reduceToRegsOver, sel, scmpi_eq_setp, compare, lenSteady,
        startWarm, sub32, add32, andi, shru, shl, r32, i32, tidW, truncBits_idem, w32,
        ge_iff_le]
      rfl
    · simp only [PTX.V5.Tactics.reduceToRegsOver, swz, xor32, andi, shru, addi, add32, shl, or32,
        rowsAt, r32, i32, sbW, tidW, truncBits_idem, w32]
    · simp only [PTX.V5.Tactics.reduceToRegsOver, swz, xor32, andi, shru, addi, add32, shl, or32,
        rowsAt, r32, i32, sbW, tidW, truncBits_idem, w32]
    · intro _
      simp only [PTX.V5.Tactics.reduceToRegsOver, sel, scmpi_eq_setp, compare, lenSteady,
        startWarm, sub32, add32, andi, shru, shl, r32, i32, tidW, truncBits_idem,
        reduceCtorEq, ↓reduceIte, ge_iff_le, Nat.cast_zero, mul_zero]
      rfl

private theorem sP_stepAt_ptS4 {p : Params} {L : Launch} {g w : Nat} {it : Fin 2} {v : V}
    {k : Fin 2} : SAt (code p L g w) ⟨.ptS .steady false it, v, k⟩ := by
  refine sAt_of_post (hcode := Shard1.code_store_10) rfl rfl
    fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  subst hk0
  have hpt := hat.2.2.2.2.2.2.1
  simp only [PtRegsAt, pk, ptPPc, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceSub,
    Nat.reduceAdd, sP_ptE] at hpt
  obtain ⟨h1444, h1446⟩ := (hpt.2.2.2.2.2 (by decide)).2
  have hsub0 : t.sub = 0 := hat.2.2.1
  dsimp only [Shard1.instr_store_10] at hf
  rcases fires_st_local_or_ub (hf := hf) rfl rfl rfl rfl rfl rfl rfl rfl
    (.inr rfl) rfl rfl rfl hsub0 h1446 h1444 with ⟨v', -, he, hu⟩ | ⟨f, he, hu⟩
  · obtain rfl := Option.some.inj hu
    rw [sP_afterStore1 _ _ hsub0]
    fin_cases it
    · exact PostS.lands (by simp [code, succ])
        (Step.checkCodeTable_append Paths1.path_entry_320_ok Paths1.path_entry_317_ok)
        (sP_ptS4_it0 hat)
    · exact PostS.lands (by simp [code, succ, pkStart])
        (Step.checkCodeTable_append Paths1.path_entry_320_ok Paths1.path_entry_321_ok)
        (sP_ptS4_it1 hat)
  · cases hu



private theorem stepAt_pgLd {p : Params} {L : Launch} {g w : Nat} {per : Per} {it : Fin 2} {v : V}
    {k : Fin 2} : SAt (code p L g w) ⟨.pgLd per it, v, k⟩ := by
  cases per
  · exact sP_stepAt_pgLd_prime
  · exact sP_stepAt_pgLd_warm
  · exact sP_stepAt_pgLd_steady

private theorem stepAt_pgSt {p : Params} {L : Launch} {g w : Nat} {per : Per} {it : Fin 2} {v : V}
    {k : Fin 2} : SAt (code p L g w) ⟨.pgSt per it, v, k⟩ := by
  cases per
  · exact sP_stepAt_pgSt_prime
  · exact sP_stepAt_pgSt_warm
  · exact sP_stepAt_pgSt_steady

private theorem stepAt_rwSt {p : Params} {L : Launch} {g w : Nat} {per : Per} {it : Fin 2} {v : V}
    {k : Fin 2} : SAt (code p L g w) ⟨.rwSt per it, v, k⟩ := by
  fin_cases it <;> cases per
  · exact sP_stepAt_rwSt_prime0
  · exact sP_stepAt_rwSt_warm0
  · exact sP_stepAt_rwSt_steady0
  · exact sP_stepAt_rwSt_prime1
  · exact sP_stepAt_rwSt_warm1
  · exact sP_stepAt_rwSt_steady1

private theorem stepAt_ptS {p : Params} {L : Launch} {g w : Nat} {per : Per} {half : Bool}
    {it : Fin 2}
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.ptS per half it, v, k⟩ := by
  cases per <;> cases half
  · exact sP_stepAt_ptS0
  · exact sP_stepAt_ptS1
  · exact sP_stepAt_ptS2
  · exact sP_stepAt_ptS3
  · exact sP_stepAt_ptS4
  · exact sP_stepAt_ptS5


private theorem sR_if_pos {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by split_ifs; rfl

private theorem sR_if_neg {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by split_ifs; rfl

private theorem sR_natCast_ne (a b : Nat) : ((a : Int) ≠ (b : Int)) ↔ (a ≠ b) :=
  not_congr Int.ofNat_inj

private theorem sR_mod32_mod64 (n : Nat) :
    n % 4294967296 % 18446744073709551616 = n % 4294967296 :=
  Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))

private theorem sR_trunc32_idem (x : BitVec 64) :
    truncBits 32 (truncBits 32 x) = truncBits 32 x := by
  simp [truncBits]

private theorem sR_execPath_ite_true {A : List Assumption} {L : Launch} {g : Nat}
    {path : List (Nat × Instr)} {c : Prop} [Decidable c] {t1 t2 : TState} {r : Option TState}
    (hc : c) (h : execPath A L g path t1 = r) :
    execPath A L g path (if c then t1 else t2) = r := by
  rw [sR_if_pos hc]; exact h

private theorem sR_execPath_ite_false {A : List Assumption} {L : Launch} {g : Nat}
    {path : List (Nat × Instr)} {c : Prop} [Decidable c] {t1 t2 : TState} {r : Option TState}
    (hc : ¬c) (h : execPath A L g path t2 = r) :
    execPath A L g path (if c then t1 else t2) = r := by
  rw [sR_if_neg hc]; exact h

private theorem sR_toSigned32_mod (n : Nat) :
    toSigned 32 (BitVec.ofNat 64 (n % 4294967296)) = toSigned 32 (BitVec.ofNat 64 n) := by
  simp only [toSigned, BitVec.toNat_ofNat, Nat.reducePow, sR_mod32_mod64]
  have h : n % 18446744073709551616 % 4294967296 = n % 4294967296 := by
    rw [Nat.mod_mod_of_dvd _ (by decide)]
  simp only [Nat.mod_mod, h]

private theorem sR_toSigned32_trunc (x : BitVec 64) :
    toSigned 32 (truncBits 32 x) = toSigned 32 x := by
  simp only [toSigned, truncBits, BitVec.toNat_ofNat, Nat.reducePow, sR_mod32_mod64, Nat.mod_mod]

private theorem sR_execInstr_div_s32_ok {L : Launch} {g d : Nat} {a b : Opnd} {t : TState}
    {va vb : BitVec 64} {q : Int}
    (hf : t.fault = none)
    (hloc : (Op.int ⟨.div, .int .s 32, false, [some d], [a, b]⟩).isLocal = true)
    (ha : readBits L g t 32 a = .ok va) (hb : readBits L g t 32 b = .ok vb)
    (hd : intDiv .s 32 va vb = .ok q) :
    execInstr [] L g ⟨none, .int ⟨.div, .int .s 32, false, [some d], [a, b]⟩⟩ t =
      some (PTX.next (setReg t d (.bits 32 (intBits 32 q)))) := by
  apply execInstr_unguarded hf hloc
  rw [execLocalA_nil]
  simp [execLocal, Op.rule, IntInstr.rule, execInt, DType.intLanes?, DType.width,
    ha, hb, hd, bind, Except.bind, pure, Except.pure, intResult]

private theorem sR_execPath_cons_div_s32_ok {L : Launch} {g pc pc0 sub d : Nat} {a b : Opnd}
    {rest : List (Nat × Instr)} {m : List (Nat × Value)} {regs : Nat → Option Value}
    {cf : Option Bool} {acc : List Value} {t' : TState} {va vb : BitVec 64} {q : Int}
    (hpc : pc = pc0)
    (hloc : (Op.int ⟨.div, .int .s 32, false, [some d], [a, b]⟩).isLocal = true)
    (ha : readBits L g ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ 32 a = .ok va)
    (hb : readBits L g ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ 32 b = .ok vb)
    (hd : intDiv .s 32 va vb = .ok q)
    (hrest : execPath [] L g rest
      ⟨pc + 1, toRegsOver (insReg d (.bits 32 (intBits 32 q)) m) regs,
        cf, sub, acc, none⟩ = some t') :
    execPath [] L g
      ((pc0, ⟨none, .int ⟨.div, .int .s 32, false, [some d], [a, b]⟩⟩) :: rest)
      ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ = some t' := by
  have hx := sR_execInstr_div_s32_ok rfl hloc ha hb hd
  simp only [PTX.next, setReg_mk_toRegsOver] at hx
  exact (execPath_cons_some hpc hx).trans hrest

private theorem sR_execInstr_div_u32_ok {L : Launch} {g d : Nat} {a b : Opnd} {t : TState}
    {va vb : BitVec 64} {q : Int}
    (hf : t.fault = none)
    (hloc : (Op.int ⟨.div, .int .u 32, false, [some d], [a, b]⟩).isLocal = true)
    (ha : readBits L g t 32 a = .ok va) (hb : readBits L g t 32 b = .ok vb)
    (hd : intDiv .u 32 va vb = .ok q) :
    execInstr [] L g ⟨none, .int ⟨.div, .int .u 32, false, [some d], [a, b]⟩⟩ t =
      some (PTX.next (setReg t d (.bits 32 (intBits 32 q)))) := by
  apply execInstr_unguarded hf hloc
  rw [execLocalA_nil]
  simp [execLocal, Op.rule, IntInstr.rule, execInt, DType.intLanes?, DType.width,
    ha, hb, hd, bind, Except.bind, pure, Except.pure, intResult]

private theorem sR_execPath_cons_div_u32_ok {L : Launch} {g pc pc0 sub d : Nat} {a b : Opnd}
    {rest : List (Nat × Instr)} {m : List (Nat × Value)} {regs : Nat → Option Value}
    {cf : Option Bool} {acc : List Value} {t' : TState} {va vb : BitVec 64} {q : Int}
    (hpc : pc = pc0)
    (hloc : (Op.int ⟨.div, .int .u 32, false, [some d], [a, b]⟩).isLocal = true)
    (ha : readBits L g ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ 32 a = .ok va)
    (hb : readBits L g ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ 32 b = .ok vb)
    (hd : intDiv .u 32 va vb = .ok q)
    (hrest : execPath [] L g rest
      ⟨pc + 1, toRegsOver (insReg d (.bits 32 (intBits 32 q)) m) regs,
        cf, sub, acc, none⟩ = some t') :
    execPath [] L g
      ((pc0, ⟨none, .int ⟨.div, .int .u 32, false, [some d], [a, b]⟩⟩) :: rest)
      ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ = some t' := by
  have hx := sR_execInstr_div_u32_ok rfl hloc ha hb hd
  simp only [PTX.next, setReg_mk_toRegsOver] at hx
  exact (execPath_cons_some hpc hx).trans hrest

private theorem sR_execInstr_selp_b32 {L : Launch} {g d p : Nat} {a b : Opnd} {t : TState}
    {c : Bool} {va vb : BitVec 64}
    (hf : t.fault = none)
    (hloc : (Op.int ⟨.selp, .int .b 32, false, [some d], [a, b, .reg p]⟩).isLocal = true)
    (hp : readReg t p = .ok (.pred c))
    (ha : readValue L g t 32 a = .ok (.bits 32 va))
    (hb : readValue L g t 32 b = .ok (.bits 32 vb)) :
    execInstr [] L g ⟨none, .int ⟨.selp, .int .b 32, false, [some d], [a, b, .reg p]⟩⟩ t =
      some (PTX.next (setReg t d (.bits 32 (if c = true then va else vb)))) := by
  apply execInstr_unguarded hf hloc
  rw [execLocalA_nil, execLocal_selp (by rfl)]
  simp only [execMove, hp, bind, Except.bind]
  cases c <;> simp [DType.width, ha, hb, Value.bytes, pure, Except.pure]

private theorem sR_execPath_cons_selp {L : Launch} {g pc pc0 sub d p : Nat} {a b : Opnd}
    {rest : List (Nat × Instr)} {m : List (Nat × Value)} {regs : Nat → Option Value}
    {cf : Option Bool} {acc : List Value} {t' : TState} {c : Bool} {va vb : BitVec 64}
    (hpc : pc = pc0)
    (hloc : (Op.int ⟨.selp, .int .b 32, false, [some d], [a, b, .reg p]⟩).isLocal = true)
    (hp : readReg ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ p = .ok (.pred c))
    (ha : readValue L g ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ 32 a = .ok (.bits 32 va))
    (hb : readValue L g ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ 32 b = .ok (.bits 32 vb))
    (hrest : execPath [] L g rest
      ⟨pc + 1, toRegsOver (insReg d (.bits 32 (if c = true then va else vb)) m) regs,
        cf, sub, acc, none⟩ = some t') :
    execPath [] L g
      ((pc0, ⟨none, .int ⟨.selp, .int .b 32, false, [some d], [a, b, .reg p]⟩⟩) :: rest)
      ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ = some t' := by
  have hx := sR_execInstr_selp_b32 (L := L) (g := g) rfl hloc hp ha hb
  simp only [PTX.next, setReg_mk_toRegsOver] at hx
  exact (execPath_cons_some hpc hx).trans hrest

private theorem sR_min_beq_max : (IntOp.min false == IntOp.max false) = false := rfl
local macro "sR_pcc_step" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    first
      | (apply sR_execPath_cons_div_u32_ok
         (on_goal 1 => first | rfl | omega)
         (on_goal 1 => rfl)
         (on_goal 1 =>
           simp only [PTX.readBits, PTX.readReg, PTX.V5.Tactics.reduceToRegsOver,
             PTX.V5.Cert.toRegsOver_nil, bind, Except.bind, pure, Except.pure, Nat.mod_mod,
             BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Int.ofNat_eq_natCast, $ts,*]; rfl)
         (on_goal 1 =>
           simp only [PTX.readBits, PTX.readReg, PTX.V5.Tactics.reduceToRegsOver,
             PTX.V5.Cert.toRegsOver_nil, bind, Except.bind, pure, Except.pure, Nat.mod_mod,
             BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Int.ofNat_eq_natCast, $ts,*]; rfl)
         (on_goal 1 => (simp only [$ts,*]; first | rfl | assumption))
         (try simp only [PTX.V5.Tactics.reduceInsReg]))
      | (pcc_unroll_step [Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
           Int.ofNat_eq_natCast, $ts,*]
         try simp only [Bool.bne_false, Bool.bne_true, Bool.false_eq_true, Bool.not_false,
           Bool.not_true, ↓reduceIte, Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow,
           Nat.reduceMod, Int.ofNat_eq_natCast, $ts,*]
         try (first
           | (apply sR_execPath_ite_true; on_goal 1 =>
               (simp_all [sR_mod32_mod64, sR_trunc32_idem, sR_toSigned32_mod,
                  sR_toSigned32_trunc, ge_iff_le, sR_natCast_ne, Int.ofNat_inj,
                  Bool.not_eq_true', Bool.not_eq_false', Bool.and_eq_true, Bool.and_eq_false_iff,
                  Bool.or_eq_true, Bool.or_eq_false_iff, Bool.false_eq_true, ↓reduceIte,
                  decide_eq_true_eq, decide_eq_false_iff_not, Int.not_lt, Int.not_le]
                (try grind)
                done))
           | (apply sR_execPath_ite_false; on_goal 1 =>
               (simp_all [sR_mod32_mod64, sR_trunc32_idem, sR_toSigned32_mod,
                  sR_toSigned32_trunc, ge_iff_le, sR_natCast_ne, Int.ofNat_inj,
                  Bool.not_eq_true', Bool.not_eq_false', Bool.and_eq_true, Bool.and_eq_false_iff,
                  Bool.or_eq_true, Bool.or_eq_false_iff, Bool.false_eq_true, ↓reduceIte,
                  decide_eq_true_eq, decide_eq_false_iff_not, Int.not_lt, Int.not_le]
                (try grind)
                done))))
      | (apply sR_execPath_cons_selp
         (on_goal 1 => first | rfl | omega)
         (on_goal 1 => rfl)
         (on_goal 1 =>
           simp only [PTX.readReg, PTX.V5.Tactics.reduceToRegsOver, PTX.V5.Cert.toRegsOver_nil,
             Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
             Int.ofNat_eq_natCast, $ts,*]; rfl)
         (on_goal 1 =>
           simp only [PTX.readValue, PTX.readBits, PTX.readReg, PTX.V5.Tactics.reduceToRegsOver,
             PTX.V5.Cert.toRegsOver_nil, bind, Except.bind, pure, Except.pure, Nat.mod_mod,
             BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Int.ofNat_eq_natCast, $ts,*]; rfl)
         (on_goal 1 =>
           simp only [PTX.readValue, PTX.readBits, PTX.readReg, PTX.V5.Tactics.reduceToRegsOver,
             PTX.V5.Cert.toRegsOver_nil, bind, Except.bind, pure, Except.pure, Nat.mod_mod,
             BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Int.ofNat_eq_natCast, $ts,*]; rfl)
         (try simp only [PTX.V5.Tactics.reduceInsReg]))
      | (apply sR_execPath_cons_div_s32_ok
         (on_goal 1 => first | rfl | omega)
         (on_goal 1 => rfl)
         (on_goal 1 =>
           simp only [PTX.readBits, PTX.readReg, PTX.V5.Tactics.reduceToRegsOver,
             PTX.V5.Cert.toRegsOver_nil, bind, Except.bind, pure, Except.pure, Nat.mod_mod,
             BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Int.ofNat_eq_natCast, $ts,*]; rfl)
         (on_goal 1 =>
           simp only [PTX.readBits, PTX.readReg, PTX.V5.Tactics.reduceToRegsOver,
             PTX.V5.Cert.toRegsOver_nil, bind, Except.bind, pure, Except.pure, Nat.mod_mod,
             BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Int.ofNat_eq_natCast, $ts,*]; rfl)
         (on_goal 1 => (simp only [$ts,*]; first | rfl | assumption))
         (try simp only [PTX.V5.Tactics.reduceInsReg]))))

local macro "sR_pcc0_step" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    first
      | (pcc_unroll_step [Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
           Int.ofNat_eq_natCast, $ts,*])
      | (apply sR_execPath_cons_selp
         (on_goal 1 => first | rfl | omega)
         (on_goal 1 => rfl)
         (on_goal 1 =>
           simp only [PTX.readReg, PTX.V5.Tactics.reduceToRegsOver, PTX.V5.Cert.toRegsOver_nil,
             Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
             Int.ofNat_eq_natCast, $ts,*]; rfl)
         (on_goal 1 =>
           simp only [PTX.readValue, PTX.readBits, PTX.readReg, PTX.V5.Tactics.reduceToRegsOver,
             PTX.V5.Cert.toRegsOver_nil, bind, Except.bind, pure, Except.pure, Nat.mod_mod,
             BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Int.ofNat_eq_natCast, $ts,*]; rfl)
         (on_goal 1 =>
           simp only [PTX.readValue, PTX.readBits, PTX.readReg, PTX.V5.Tactics.reduceToRegsOver,
             PTX.V5.Cert.toRegsOver_nil, bind, Except.bind, pure, Except.pure, Nat.mod_mod,
             BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Int.ofNat_eq_natCast, $ts,*]; rfl)
         (try simp only [PTX.V5.Tactics.reduceInsReg]))))

/-- `sR_pcc` without symbolic-branch resolution (stops at an unresolved guard). -/
local macro "sR_pcc0" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    try rw [execPath_core_eq (by decide +kernel)]
    try rw [PTX.V5.Cert.init_tstate_toRegs]
    try pcc_over_init
    (repeat sR_pcc0_step [w32, w64, decide_true, decide_false, $ts,*])
    try rfl))

/-- Run a loader path from an overlay state (`execPath_core_eq` first). -/
local macro "sR_pcc" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    try rw [execPath_core_eq (by decide +kernel)]
    try rw [PTX.V5.Cert.init_tstate_toRegs]
    try pcc_over_init
    (repeat sR_pcc_step [w32, w64, decide_true, decide_false, $ts,*])
    try rfl))

private theorem sR_param19 : param 19 =
    "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
    ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensor\
    ptrbf16gmemalign16o1i64div8_0_param_19" := by
  have h : toString (19 : Nat) = "19" := by
    rw [Nat.toString_eq_repr, Nat.repr_eq_repr_append_repr (by decide)]
    simp only [show (19 / 10 : Nat) = 1 by decide, show (19 % 10 : Nat) = 9 by decide,
      Nat.repr_of_lt (n := 1) (by decide), Nat.repr_of_lt (n := 9) (by decide),
      Nat.digitChar_eq_one.mpr rfl, Nat.digitChar_eq_nine.mpr rfl]
    rfl
  unfold param; rw [h]; rfl

private theorem sR_lParam19 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) :
    L.params "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
      ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensor\
      ptrbf16gmemalign16o1i64div8_0_param_19" = some (BitVec.ofNat 64 p.batch) := by
  rw [← sR_param19]; exact (hp.values (19, p.batch) (by simp [Params.scalarWords])).2

private theorem sR_sz_over {m : List (Nat × Value)} {base : Nat → Option Value} {k : Nat}
    (j : Fin 16)
    (h : (List.finRange 16).all (fun j => freshFrom (m.map Prod.fst) (cpAsyncSzAt (cpPc k j)))
      = true := by simp only [List.map_cons, List.map_nil]; decide +kernel) :
    toRegsOver m base (cpAsyncSzAt (cpPc k j)) = base (cpAsyncSzAt (cpPc k j)) :=
  toRegsOver_of_fresh (List.all_eq_true.mp h j (List.mem_finRange _))

private def sR_steadyList : List Nat :=
  [1354, 371, 374, 907, 1396, 1397, 1387, 1389, 1390, 1394, 1395].map dstRegAt

private theorem sR_steady_frame {p : Params} {L : Launch} {g : Nat} {v : V} {t t' : TState}
    (h : SteadyRegs p L g v t) (heq : ∀ r ∈ sR_steadyList, t'.regs r = t.regs r) :
    SteadyRegs p L g v t' := by
  obtain ⟨h1, ⟨hr1, hr2⟩, h2, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨(heq _ (by simp [sR_steadyList])).trans h1,
    ⟨(heq _ (by simp [sR_steadyList])).trans hr1, (heq _ (by simp [sR_steadyList])).trans hr2⟩,
    (heq _ (by simp [sR_steadyList])).trans h2, (heq _ (by simp [sR_steadyList])).trans h4,
    (heq _ (by simp [sR_steadyList])).trans h5, (heq _ (by simp [sR_steadyList])).trans h6,
    (heq _ (by simp [sR_steadyList])).trans h7, (heq _ (by simp [sR_steadyList])).trans h8,
    (heq _ (by simp [sR_steadyList])).trans h9, (heq _ (by simp [sR_steadyList])).trans h10⟩

private theorem sR_row_frame {L : Launch} {g : Nat} {t t' : TState} (h : SteadyRowRegs L g t)
    (heq : ∀ r ∈ [dstRegAt 1459, dstRegAt 1463], t'.regs r = t.regs r) :
    SteadyRowRegs L g t' :=
  ⟨(heq _ (by simp)).trans h.1, (heq _ (by simp)).trans h.2⟩

private theorem sR_list_over {l : List Nat} {m : List (Nat × Value)} {base : Nat → Option Value}
    (h : l.all (freshFrom (m.map Prod.fst)) = true) :
    ∀ r ∈ l, toRegsOver m base r = base r :=
  fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp h r hr)

private def sR_warmList : List Nat :=
    [913, 675, 916, 371, 374, 907, 912, 906, 538, 926].map dstRegAt

private theorem sR_warm_frame {L : Launch} {g w : Nat} {v : V} {t t' : TState}
    (h : WarmRegs L g w v t) (heq : ∀ r ∈ sR_warmList, t'.regs r = t.regs r) :
    WarmRegs L g w v t' := by
  obtain ⟨h1, h2, h3, ⟨hr1, hr2⟩, h4, h5, h6, h7, h8⟩ := h
  exact ⟨(heq _ (by simp [sR_warmList])).trans h1, (heq _ (by simp [sR_warmList])).trans h2,
    (heq _ (by simp [sR_warmList])).trans h3,
    ⟨(heq _ (by simp [sR_warmList])).trans hr1, (heq _ (by simp [sR_warmList])).trans hr2⟩,
    (heq _ (by simp [sR_warmList])).trans h4, (heq _ (by simp [sR_warmList])).trans h5,
    (heq _ (by simp [sR_warmList])).trans h6, (heq _ (by simp [sR_warmList])).trans h7,
    (heq _ (by simp [sR_warmList])).trans h8⟩

private theorem sR_wregs :
    dstRegAt 538 = 123 ∧ dstRegAt 1140 = 1139 ∧ dstRegAt 1142 = 2064 ∧ dstRegAt 1204 = 1141 ∧
    mbarAddrAt (slotPc 3) = 2063 ∧ mbarParAt (slotPc 3) = 2064 ∧
    cpTensorBarAt (tcPc 4 0) = 1140 ∧ mbarAddrAt (twPc 4) = 2039 ∧ dstRegAt 958 = 1122 := by
  decide +kernel

private theorem sR_u_beq : (some IType.u == some IType.s) = false := rfl

local macro "sR_val" : tactic => `(tactic| (
  simp only [PTX.skip, PTX.next, PTX.V5.Tactics.reduceToRegsOver]
  all_goals first
    | assumption
    | ((try simp only [w32, nslot, npar, sel, scmpi, compare, addi, add32, xor32, shl, r32, i32,
          truncBits_idem, ge_iff_le, sR_u_beq, Bool.false_eq_true, ↓reduceIte, addrU, laneW]);
        try rfl)))

private theorem sR_s_beq : (some IType.s == some IType.s) = true := rfl

local macro "sR_valx" : tactic => `(tactic| (
  simp only [PTX.skip, PTX.next, PTX.V5.Tactics.reduceToRegsOver]
  all_goals first
    | assumption
    | ((try simp only [w32, w64, row0, pgIdx, hiWord, shrur, zext, mul64, r64, add64, wide4,
          mulWide, or32, andi, shru, sub32, add32, shl, r32, i32, truncBits_idem, ge_iff_le,
          Fin.val_zero, Nat.cast_zero, sR_s_beq, sR_u_beq, Bool.false_eq_true, ↓reduceIte,
          Fin.isValue, Nat.reduceMul, Nat.reducePow, wideU4, lb, shl64, ptRow, sext, chosen]);
        try rfl)))

local macro "sR_fr" : term =>
  `(sR_list_over (by simp only [List.map_cons, List.map_nil]; decide +kernel))

private theorem sR_pregs :
    dstRegAt 675 = 7177 ∧ mbarAddrAt (slotPc 1) = 1925 ∧ mbarParAt (slotPc 1) = 1926 ∧
    mbarAddrAt (twPc 0) = 1889 ∧ mbarParAt (twPc 0) = 1890 := by
  decide +kernel

private theorem sR_regs :
    dstRegAt 371 = 7179 ∧ dstRegAt 374 = 7180 ∧ dstRegAt 25 = 2535 ∧ dstRegAt 1428 = 1151 ∧
    dstRegAt 1605 = 1170 ∧ dstRegAt 1607 = 2141 ∧ dstRegAt 1609 = 1171 ∧
    mbarAddrAt (slotPc 5) = 2140 ∧ mbarParAt (slotPc 5) = 2141 := by
  decide +kernel

private theorem sR_arr_sf {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.arrive .steady false, v, k⟩ := by
  have hsb := sbW_mod8 hp.shared.1
  have hcode : kernel.code[arrivePc 4]? = some ⟨none, .cpAsyncArrive true 1151 32 false⟩ :=
    s01_code (by kernel_rfl)
  refine sAt_of_post (hcode := hcode) rfl rfl fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  have hreg : t.regs 1151 = some (w32 (add32 (sbW L) (shl v.slot 3))) := by
    have h := hat.2.2.2.2.2.2.2.2.1
    rwa [show dstRegAt 1428 = 1151 by decide +kernel] at h
  have hmb := mbarLoc_mod8 (L := L) (g := g) (off := 32) hreg
    (wrapAddr32_mod8 (add32_mod8 hsb (shl3_mod8 _)) (by decide))
  obtain ⟨-, hu⟩ := site_async_arrive (pc := arrivePc 4) hcode hcode (by simpa using hmb)
    (by intro h; cases h) hf
  obtain rfl := Option.some.inj hu
  obtain ⟨hpc, hft, hsub, hacc, hst, hsu, hsz, hs, h1428, -, hrow⟩ := hat
  have h2535 : t.regs 2535 = some (w32 (sbW L)) := by
    have h := hst.2.2.2.2.1; simp only [rStart_eq] at h; simpa [b32, w32, sbW] using h
  have h7179 : t.regs 7179 = some (w32 v.slot) := by
    have h := hs.2.1.1; simp only [sR_regs] at h; exact h
  have h7180 : t.regs 7180 = some (w32 v.par) := by
    have h := hs.2.1.2; simp only [sR_regs] at h; exact h
  refine PostS.lands (d' := D.mk' (.slot .steady true) v) (by simp [code, succ, afterArrive])
    Paths1.path_entry_353_ok ?_
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only [Site.pc] at hpc hft hsub hacc
  have hacc0 : acc = [] := by simp [hacc, hk0, accOf]
  have hsub0 : sub = 0 := by simp [hsub, hk0]
  subst hpc hft hsub0 hacc0
  dsimp only at h2535 h7179 h7180 hst hsu hsz hs hrow
  apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
  · simp only [PTX.next]
    rw [execPath_over rfl]
    dsimp only [Paths1.path_entry_353]
    sR_pcc [h2535, h7179, h7180]
  · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, setupRegs_over hsu, ?_⟩
    dsimp only
    refine ⟨sR_steady_frame hs (sR_list_over (by
        simp only [List.map_cons, List.map_nil]; decide +kernel)),
      szReady_frame hsz (fun j _ => sR_sz_over j),
      sR_row_frame hrow (sR_list_over (by
        simp only [List.map_cons, List.map_nil]; decide +kernel)), ?_⟩
    simp only [sR_regs]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [PTX.V5.Tactics.reduceToRegsOver] <;>
      simp only [w32, nslot, npar, sel, scmpi, compare, addi, add32, xor32, shl, r32, i32,
        truncBits_idem, ge_iff_le] <;> rfl

private theorem sR_post_comp {p : Params} {L : Launch} {g w : Nat} {d d' : D} {e : Event}
    {u t1 : TState}
    {pre : List (Nat × Instr)} (hn : (code p L g w).next d e = some (some d'))
    (hpre : checkCodeTable kernel pre)
    (hx : execPath Assumptions.all L g pre u = some t1)
    (hk : ∃ path, checkCodeTable kernel path ∧ Step.Lands (code p L g w) path d' t1) :
    PostS (code p L g w) d e u := by
  obtain ⟨path, hck, t', hx', ha, hi⟩ := hk
  refine PostS.lands hn (Step.checkCodeTable_append hpre hck) ⟨t', ?_, ha, hi⟩
  rw [execPath_append, hx, Option.bind_some, hx']

private theorem sR_wf_tw {p : Params} {L : Launch} {g w : Nat}
    {v : V} {regs : Nat → Option Value} {cf : Option Bool}
    (h2535 : regs 2535 = some (w32 (sbW L))) (h7179 : regs 7179 = some (w32 v.slot))
    (h7180 : regs 7180 = some (w32 v.par)) (h123 : regs 123 = some (.pred (not14 w)))
    (hst : StartRegs p L g w ⟨arrivePc 2, regs, cf, 0, [], none⟩)
    (hsu : SetupRegs p L g v ⟨arrivePc 2, regs, cf, 0, [], none⟩)
    (hsz : SzReady 2 v.len 16 ⟨arrivePc 2, regs, cf, 0, [], none⟩)
    (hW : WarmRegs L g w v ⟨arrivePc 2, regs, cf, 0, [], none⟩) (hw : not14 w = false) :
    ∃ path, checkCodeTable kernel path ∧ Step.Lands (code p L g w) path (D.mk' (.tw 4) v)
      (PTX.next ⟨arrivePc 2, regs, cf, 0, [], none⟩) := by
  refine ⟨_, Step.checkCodeTable_append Paths1.path_entry_248_ok Paths1.path_entry_249_ok, ?_⟩
  apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
  · simp only [PTX.next]
    rw [execPath_over rfl]
    dsimp only [Paths1.path_entry_248, Paths1.path_entry_249, List.cons_append,
      List.nil_append]
    sR_pcc [h2535, h7179, h7180, h123, hw]
  · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, setupRegs_over hsu, ?_⟩
    refine ⟨⟨sR_warm_frame hW sR_fr, ?_, ?_, szReady_frame hsz (fun j _ => sR_sz_over j)⟩,
      ?_, ?_⟩ <;> simp only [sR_wregs] <;> sR_val

private theorem sR_wf_slot {p : Params} {L : Launch} {g w : Nat}
    {v : V} {regs : Nat → Option Value} {cf : Option Bool}
    (h2535 : regs 2535 = some (w32 (sbW L))) (h7179 : regs 7179 = some (w32 v.slot))
    (h7180 : regs 7180 = some (w32 v.par)) (h123 : regs 123 = some (.pred (not14 w)))
    (hst : StartRegs p L g w ⟨arrivePc 2, regs, cf, 0, [], none⟩)
    (hsu : SetupRegs p L g v ⟨arrivePc 2, regs, cf, 0, [], none⟩)
    (hsz : SzReady 2 v.len 16 ⟨arrivePc 2, regs, cf, 0, [], none⟩)
    (hW : WarmRegs L g w v ⟨arrivePc 2, regs, cf, 0, [], none⟩) (hw : not14 w = true) :
    ∃ path, checkCodeTable kernel path ∧
      Step.Lands (code p L g w) path (D.mk' (.slot .warm true) v)
        (PTX.next ⟨arrivePc 2, regs, cf, 0, [], none⟩) := by
  refine ⟨_, Step.checkCodeTable_append Paths1.path_entry_248_ok Paths1.path_entry_268_ok, ?_⟩
  apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
  · simp only [PTX.next]
    rw [execPath_over rfl]
    dsimp only [Paths1.path_entry_248, Paths1.path_entry_268, List.cons_append,
      List.nil_append]
    sR_pcc [h2535, h7179, h7180, h123, hw]
  · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, setupRegs_over hsu, ?_⟩
    dsimp only
    refine ⟨sR_warm_frame hW sR_fr, szReady_frame hsz (fun j _ => sR_sz_over j),
      ?_, ?_, ?_, ?_⟩ <;> simp only [sR_wregs] <;> sR_val

private theorem sR_arr_wf {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.arrive .warm false, v, k⟩ := by
  have hsb := sbW_mod8 hp.shared.1
  have hcode : kernel.code[arrivePc 2]? = some ⟨none, .cpAsyncArrive true 1122 32 false⟩ :=
    s01_code (by kernel_rfl)
  refine sAt_of_post (hcode := hcode) rfl rfl fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  have hreg : t.regs 1122 = some (w32 (add32 (sbW L) (shl v.slot 3))) := by
    have h := hat.2.2.2.2.2.2.2.2.1
    rwa [show dstRegAt 958 = 1122 by decide +kernel] at h
  have hmb := mbarLoc_mod8 (L := L) (g := g) (off := 32) hreg
    (wrapAddr32_mod8 (add32_mod8 hsb (shl3_mod8 _)) (by decide))
  obtain ⟨-, hu⟩ := site_async_arrive (pc := arrivePc 2) hcode hcode (by simpa using hmb)
    (by intro h; cases h) hf
  obtain rfl := Option.some.inj hu
  obtain ⟨hpc, hft, hsub, hacc, hst, hsu, hsz, hW, -⟩ := hat
  have h2535 : t.regs 2535 = some (w32 (sbW L)) := by
    have h := hst.2.2.2.2.1; simp only [rStart_eq] at h; simpa [b32, w32, sbW] using h
  have h7179 : t.regs 7179 = some (w32 v.slot) := by
    have h := hW.2.2.2.1.1; simp only [sR_regs] at h; exact h
  have h7180 : t.regs 7180 = some (w32 v.par) := by
    have h := hW.2.2.2.1.2; simp only [sR_regs] at h; exact h
  have h123 : t.regs 123 = some (.pred (not14 w)) := by
    have h := hW.2.2.2.2.2.2.2.1; simp only [sR_wregs] at h; exact h
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only [Site.pc] at hpc hft hsub hacc
  have hacc0 : acc = [] := by simp [hacc, hk0, accOf]
  have hsub0 : sub = 0 := by simp [hsub, hk0]
  subst hpc hft hsub0 hacc0
  dsimp only at h2535 h7179 h7180 h123 hst hsu hsz hW
  cases hw : not14 w
  · exact sR_post_comp (by simp [code, succ, afterArrive, hw]) Step.checkCodeTable_nil rfl
      (sR_wf_tw h2535 h7179 h7180 h123 hst hsu hsz hW hw)
  · exact sR_post_comp (by simp [code, succ, afterArrive, hw]) Step.checkCodeTable_nil rfl
      (sR_wf_slot h2535 h7179 h7180 h123 hst hsu hsz hW hw)

private theorem sR_arr_pf {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.arrive .prime false, v, k⟩ := by
  have hsb := sbW_mod8 hp.shared.1
  have hcode : kernel.code[arrivePc 0]? = some ⟨none, .cpAsyncArrive true 2535 32 false⟩ :=
    s01_code (by kernel_rfl)
  refine sAt_of_post (hcode := hcode) rfl rfl fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  have h2535 : t.regs 2535 = some (w32 (sbW L)) := by
    have h := hat.2.2.2.2.1.2.2.2.2.1; simp only [rStart_eq] at h; simpa [b32, w32, sbW] using h
  have hmb := mbarLoc_mod8 (L := L) (g := g) (off := 32) h2535
    (wrapAddr32_mod8 hsb (by decide))
  obtain ⟨-, hu⟩ := site_async_arrive (pc := arrivePc 0) hcode hcode (by simpa using hmb)
    (by intro h; cases h) hf
  obtain rfl := Option.some.inj hu
  obtain ⟨hpc, hft, hsub, hacc, hst, hsu, hsz, -, h538⟩ := hat
  have h123 : t.regs 123 = some (.pred (not14 w)) := by
    simp only [sR_wregs] at h538; exact h538
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only [Site.pc] at hpc hft hsub hacc
  have hacc0 : acc = [] := by simp [hacc, hk0, accOf]
  have hsub0 : sub = 0 := by simp [hsub, hk0]
  subst hpc hft hsub0 hacc0
  dsimp only at h2535 h123 hst hsu hsz
  cases hw : not14 w
  · refine PostS.lands (d' := D.mk' (.tw 0) { v with bq0 := i32 1 })
      (by simp [code, succ, afterArrive, hw])
      (Step.checkCodeTable_append Paths1.path_entry_137_ok Paths1.path_entry_138_ok) ?_
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · simp only [PTX.next]
      rw [execPath_over rfl]
      dsimp only [Paths1.path_entry_137, Paths1.path_entry_138, List.cons_append,
        List.nil_append]
      sR_pcc [h2535, h123, hw]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, setupRegs_over hsu, ?_⟩
      refine ⟨⟨?_, ?_, szReady_frame hsz (fun j _ => sR_sz_over j)⟩, ?_, ?_⟩ <;>
        simp only [sR_wregs, sR_pregs] <;> sR_val
  · refine PostS.lands (d' := D.mk' (.slot .prime true) { v with bq0 := i32 1 })
      (by simp [code, succ, afterArrive, hw])
      (Step.checkCodeTable_append Paths1.path_entry_137_ok Paths1.path_entry_175_ok) ?_
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · simp only [PTX.next]
      rw [execPath_over rfl]
      dsimp only [Paths1.path_entry_137, Paths1.path_entry_175, List.cons_append,
        List.nil_append]
      sR_pcc [h2535, h123, hw]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, setupRegs_over hsu, ?_⟩
      dsimp only
      refine ⟨szReady_frame hsz (fun j _ => sR_sz_over j), ?_, ?_, ?_, ?_⟩ <;>
        simp only [sR_wregs, sR_pregs] <;> sR_val

private theorem sR_k4regs :
    dstRegAt 180 = 1073 ∧ dstRegAt 193 = 64 ∧ dstRegAt 1744 = 7145 ∧ dstRegAt 1746 = 7184 ∧
    dstRegAt 1749 = 7858 ∧ dstRegAt 19 = 7506 := by
  decide +kernel

/-- `passStart true` from pc 1744 (the second scheduler pass). -/
private theorem sR_k4 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m) {s : Site}
    {v : V} (t : TState) (hpc : t.pc = 1744) (hf : t.fault = none) (hsub : t.sub = 0)
    (hacc : t.acc = []) (hst : StartRegs p L g w t) (hsu : SetupRegs p L g v t)
    (hring : RingRegs v t) :
    ∃ path, checkCodeTable kernel path ∧
      Step.Lands (code p L g w) path (passStart p L g true (D.mk' s v)) t := by
  have hp19 := sR_lParam19 hp
  have h1073 : t.regs 1073 = some (w32 (laneW L g)) := by
    have h := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [sR_k4regs] at h
    exact h
  have h64 : t.regs 64 = some (.pred (skipFirst p L g)) := by
    have h := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; simp only [sR_k4regs] at h
    exact h
  have h7179 : t.regs 7179 = some (w32 v.slot) := by
    have h := hring.1; simp only [sR_regs] at h; exact h
  have h7180 : t.regs 7180 = some (w32 v.par) := by
    have h := hring.2; simp only [sR_regs] at h; exact h
  have h7506 : t.regs 7506 = some (b64 p.cuQBase) := by
    have h := hst.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; simp only [rStart_eq] at h
    exact h
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only at hpc hf hsub hacc
  subst hpc hf hsub hacc
  dsimp only at h1073 h7506 h64 h7179 h7180 hst hsu hring
  cases hc : scmp .gt .s (laneW L g) (paramW p.batch)
  · have hc' := hc
    simp only [scmp, PTX.compare, r32, paramW, laneW] at hc'
    have hd : passStart p L g true (D.mk' s v) = D.mk' (.word .second) v := by
      simp [passStart, hc]
    rw [hd]
    refine ⟨_, Step.checkCodeTable_append Paths1.path_entry_378_ok Paths1.path_entry_379_ok,
      ?_⟩
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · rw [execPath_over rfl]
      dsimp only [Paths1.path_entry_378, Paths1.path_entry_379, List.cons_append,
        List.nil_append]
      sR_pcc [h1073, h7506, hp19, hc']
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ⟨?_, ?_, ?_⟩, fun _ => ⟨?_, ?_⟩, ?_⟩ <;>
        simp only [sR_k4regs, sR_regs, WordAddrRegs] <;> sR_val
  · have hc' := hc
    simp only [scmp, PTX.compare, r32, paramW, laneW] at hc'
    have hd : passStart p L g true (D.mk' s v) =
        D.mk' (.down .second) { v with sc := { v.sc with w := i32 0 } } := by
      simp [passStart, hc]
    rw [hd]
    refine ⟨_, Paths1.path_entry_378_ok, ?_⟩
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · rw [execPath_over rfl]
      dsimp only [Paths1.path_entry_378]
      sR_pcc [h1073, h7506, hp19, hc']
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ⟨?_, ?_, ?_⟩, fun _ => ⟨?_, ?_⟩, ?_⟩ <;>
        simp only [sR_k4regs, sR_regs] <;> sR_val

private theorem sR_k3regs :
    dstRegAt 1354 = 7181 ∧ dstRegAt 907 = 1116 ∧ dstRegAt 1387 = 1146 ∧ dstRegAt 1389 = 1147 ∧
    dstRegAt 1390 = 2130 ∧ dstRegAt 1394 = 7763 ∧ dstRegAt 1395 = 7781 ∧
    dstRegAt 1396 = 1144 ∧ dstRegAt 1397 = 1145 ∧
    dstRegAt 385 = 1086 ∧ dstRegAt 485 = 7302 ∧ dstRegAt 481 = 1093 ∧ dstRegAt 482 = 1094 ∧
    dstRegAt 23 = 7295 ∧
    dstRegAt 1401 = 11 ∧ dstRegAt 1399 = 7182 ∧ dstRegAt 1398 = 1148 ∧ dstRegAt 1403 = 1149 ∧
    dstRegAt 1410 = 1150 ∧ dstRegAt 1415 = 7765 ∧ dstRegAt 1412 = 7183 ∧ dstRegAt 1417 = 7766 ∧
    dstRegAt 1418 = 7767 := by
  decide +kernel

/-- `pgEnter .steady 0` from pc 1396 (head of a steady round). -/
private theorem sR_k3 {p : Params} {L : Launch} {g w : Nat} {s : Site} {v : V} (t : TState)
    (hpc : t.pc = 1396) (hf : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hst : StartRegs p L g w t) (hsu : SetupRegs p L g v t) (hring : RingRegs v t)
    (h1354 : t.regs (dstRegAt 1354) = some (w32 v.rnd))
    (h907 : t.regs (dstRegAt 907) = some (w32 v.r56))
    (h1387 : t.regs (dstRegAt 1387) = some (w32 (andi (shru (tidW L g) 3) 7)))
    (h1389 : t.regs (dstRegAt 1389) = some (w32 (andi (shl (tidW L g) 3) 56)))
    (h1390 : t.regs (dstRegAt 1390) =
      some (w32 (or32 (andi (shru (tidW L g) 3) 7) (andi (shl (tidW L g) 3) 56))))
    (h1394 : t.regs (dstRegAt 1394) = some (w64 (ptRow p v)))
    (h1395 : t.regs (dstRegAt 1395) = some (w64 (wideU2 (andi (shl (tidW L g) 3) 56)))) :
    ∃ path, checkCodeTable kernel path ∧
      Step.Lands (code p L g w) path (pgEnter p L g (D.mk' s v) .steady 0) t := by
  simp only [sR_k3regs] at h1354 h907 h1387 h1389 h1390 h1394 h1395
  have h1086 : t.regs 1086 = some (w32 v.ukw) := by
    have h := hsu.2.1; simp only [sR_k3regs] at h; exact h
  have h7302 : t.regs 7302 = some (b64 1) := by
    have h := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [sR_k3regs] at h; exact h
  have h1093 : t.regs 1093 = some (w32 (i32 1)) := by
    have h := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [sR_k3regs] at h; exact h
  have h1094 : t.regs 1094 = some (w32 (i32 3)) := by
    have h := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [sR_k3regs] at h; exact h
  have h7295 : t.regs 7295 = some (b64 (L.localBase + 96)) := by
    have h := hst.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rStart_eq] at h; exact h
  have h7179 : t.regs 7179 = some (w32 v.slot) := by
    have h := hring.1; simp only [sR_regs] at h; exact h
  have h7180 : t.regs 7180 = some (w32 v.par) := by
    have h := hring.2; simp only [sR_regs] at h; exact h
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only at hpc hf hsub hacc
  subst hpc hf hsub hacc
  dsimp only at h1354 h907 h1387 h1389 h1390 h1394 h1395 h1086 h7302 h1093 h1094 h7295
  dsimp only at h7179 h7180
  cases hrc : geW (row0 p L g v .steady 0) v.ukw
  · have hrc' := hrc
    rw [geW_eq] at hrc'
    simp only [scmp, PTX.compare, r32, row0] at hrc'
    have hd : pgEnter p L g (D.mk' s v) .steady 0 = D.mk' (.pgLd .steady 0) v := by
      simp [pgEnter, rowCond, hrc]
    rw [hd]
    refine ⟨_, Step.checkCodeTable_append Paths1.path_entry_307_ok
      (Step.checkCodeTable_append Paths1.path_entry_308_ok Paths1.path_entry_309_ok), ?_⟩
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · rw [execPath_over rfl]
      dsimp only [Paths1.path_entry_307, Paths1.path_entry_308, Paths1.path_entry_309,
        List.cons_append, List.nil_append]
      pcc_loader [h1354, h907, h1390, h1394, h1086, h7302, h1093, h1094, setDst]
      refine sR_execPath_ite_false ?_ ?_
      · simp only [or32, andi, shru, shl, sub32, add32, r32, i32, truncBits_idem, ge_iff_le,
          Fin.val_zero, Nat.cast_zero] at hrc' ⊢
        rw [hrc']; decide
      · pcc_loader [h1394]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over (pc := 1396) hst,
        setupRegs_over (pc := 1396) hsu, fun h => absurd h (by decide), fun _ => ?_, ?_⟩
      · refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp only [sR_k3regs, sR_regs] <;> sR_valx
      · simp only [PgRegsAt]
        refine ⟨?_, ?_, ?_, ?_, ?_, fun _ => ?_, fun h => absurd h (by decide),
          fun h => absurd h (by decide)⟩ <;> simp only [sR_k3regs] <;> sR_valx
  · have hrc' := hrc
    rw [geW_eq] at hrc'
    simp only [scmp, PTX.compare, r32, row0] at hrc'
    have hd : pgEnter p L g (D.mk' s v) .steady 0 =
        D.mk' (.pgSt .steady 0) { v with pw := i32 0 } := by
      simp [pgEnter, rowCond, hrc]
    rw [hd]
    refine ⟨_, Step.checkCodeTable_append Paths1.path_entry_307_ok
      (Step.checkCodeTable_append Paths1.path_entry_308_ok Paths1.path_entry_310_ok), ?_⟩
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · rw [execPath_over rfl]
      dsimp only [Paths1.path_entry_307, Paths1.path_entry_308, Paths1.path_entry_310,
        List.cons_append, List.nil_append]
      pcc_loader [h1354, h907, h1390, h1394, h1086, h7302, h1093, h1094, setDst]
      refine sR_execPath_ite_true ?_ ?_
      · simp only [or32, andi, shru, shl, sub32, add32, r32, i32, truncBits_idem, ge_iff_le,
          Fin.val_zero, Nat.cast_zero] at hrc' ⊢
        rw [hrc']; decide
      · pcc_loader [h7295]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over (pc := 1396) hst,
        setupRegs_over (pc := 1396) hsu, fun h => absurd h (by decide), fun _ => ?_, ?_⟩
      · refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp only [sR_k3regs, sR_regs] <;> sR_valx
      · simp only [PgRegsAt]
        refine ⟨?_, ?_, ?_, ?_, ?_, fun h => absurd h (by decide), fun _ => ⟨?_, ?_, ?_⟩,
          fun h => absurd h (by decide)⟩ <;> simp only [sR_k3regs] <;> sR_valx

private theorem sR_eta_ps {p : Params} {L : Launch} {g : Nat} {l : Bool} {d : D} :
    (⟨(passStart p L g l d).site, (passStart p L g l d).v, 0⟩ : D) = passStart p L g l d := by
  simp only [passStart, D.ite]; repeat' split
  all_goals rfl

private theorem sR_eta_pg {p : Params} {L : Launch} {g : Nat} {d : D} {per : Per} {it : Fin 2} :
    (⟨(pgEnter p L g d per it).site, (pgEnter p L g d per it).v, 0⟩ : D) =
      pgEnter p L g d per it := rfl

private theorem sR_fregs :
    dstRegAt 1605 = 1170 ∧ dstRegAt 1607 = 2141 ∧ dstRegAt 1609 = 1171 ∧ dstRegAt 478 = 1091 := by
  decide +kernel

private theorem sR_arr_st {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.arrive .steady true, v, k⟩ := by
  have hsb := sbW_mod8 hp.shared.1
  have hcode : kernel.code[arrivePc 5]? = some ⟨none, .cpAsyncArrive true 1171 32 false⟩ :=
    s01_code (by kernel_rfl)
  refine sAt_of_post (hcode := hcode) rfl rfl fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  obtain ⟨hpc, hft, hsub, hacc, hst, hsu, -, hS, h1605, h1609, h1607, -⟩ := hat
  simp only [sR_fregs] at h1605 h1609 h1607
  have hmb := mbarLoc_mod8 (L := L) (g := g) (off := 32) h1609
    (wrapAddr32_mod8 (add32_mod8 hsb (shl3_mod8 _)) (by decide))
  obtain ⟨-, hu⟩ := site_async_arrive (pc := arrivePc 5) hcode hcode (by simpa using hmb)
    (by intro h; cases h) hf
  obtain rfl := Option.some.inj hu
  have h1354 : t.regs 7181 = some (w32 v.rnd) := by
    have h := hS.1; simp only [sR_k3regs] at h; exact h
  have h1091 : t.regs 1091 = some (w32 v.su.r31) := by
    have h := hsu.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [sR_fregs] at h; exact h
  obtain ⟨-, -, h907, -, -, h1387, h1389, h1390, h1394, h1395⟩ := hS
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only [Site.pc] at hpc hft hsub hacc
  have hacc0 : acc = [] := by simp [hacc, hk0, accOf]
  have hsub0 : sub = 0 := by simp [hsub, hk0]
  subst hpc hft hsub0 hacc0
  dsimp only at h1605 h1607 h1354 h1091 h907 h1387 h1389 h1390 h1394 h1395
  cases hc : scmp .lt .s (addi v.rnd 1) v.su.r31
  · have hc' := hc
    simp only [scmp, PTX.compare, r32, addi, i32, truncBits_idem] at hc'
    apply sR_post_comp (d' := passStart p L g true (D.mk' (.arrive .steady true) (roundV v)))
      (by simp [code, succ, afterArrive, steadyEnd, hc, D.iteS, sR_eta_ps])
      Paths1.path_entry_377_ok
    case hx =>
      simp only [PTX.next]
      rw [execPath_over rfl]
      dsimp only [Paths1.path_entry_377]
      sR_pcc0 [h1605, h1607, h1354, h1091, hc']
    case hk =>
      simp only [decide_eq_false_iff_not] at hc'
      split
      · rename_i hcc
        simp only [bne_iff_ne, ne_eq, Bool.not_eq_false] at hcc
        exact absurd (of_decide_eq_true hcc) hc'
      refine sR_k4 hp _ rfl rfl rfl rfl (startRegs_over (pc := arrivePc 5) hst)
        (setupRegs_over (pc := arrivePc 5) hsu) ?_
      refine ⟨?_, ?_⟩
      · rw [sR_regs.1]; sR_val
      · rw [sR_regs.2.1]; sR_val
  · have hc' := hc
    simp only [scmp, PTX.compare, r32, addi, i32, truncBits_idem] at hc'
    simp only [sR_k3regs] at h907 h1387 h1389 h1390 h1394 h1395
    apply sR_post_comp
      (d' := pgEnter p L g (D.mk' (.arrive .steady true) (roundV v)) .steady 0)
      (by simp [code, succ, afterArrive, steadyEnd, hc, D.iteS, sR_eta_pg])
      Paths1.path_entry_377_ok
    case hx =>
      simp only [PTX.next]
      rw [execPath_over rfl]
      dsimp only [Paths1.path_entry_377]
      sR_pcc0 [h1605, h1607, h1354, h1091, hc']
    case hk =>
      split
      swap
      · rename_i hcc
        simp only [bne_iff_ne, ne_eq, Bool.not_eq_false, Bool.not_eq_true] at hcc
        exact absurd (of_decide_eq_true hc') (of_decide_eq_false hcc)
      refine sR_k3 _ rfl rfl rfl rfl (startRegs_over (pc := arrivePc 5) hst)
        (setupRegs_over (pc := arrivePc 5) hsu) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · refine ⟨?_, ?_⟩
        · rw [sR_regs.1]; sR_val
        · rw [sR_regs.2.1]; sR_val
      all_goals simp only [sR_k3regs]; sR_val

private theorem sR_execPath_append {L : Launch} {g : Nat} {p1 p2 : List (Nat × Instr)}
    {t t1 t2 : TState} (h1 : execPath Assumptions.all L g p1 t = some t1)
    (h2 : execPath Assumptions.all L g p2 t1 = some t2) :
    execPath Assumptions.all L g (p1 ++ p2) t = some t2 := by
  rw [execPath_append, h1, Option.bind_some, h2]

private theorem sR_k1regs :
    dstRegAt 913 = 7174 ∧ dstRegAt 675 = 7177 ∧ dstRegAt 916 = 7178 ∧ dstRegAt 907 = 1116 ∧
    dstRegAt 912 = 1117 ∧ dstRegAt 906 = 7 ∧ dstRegAt 538 = 123 ∧ dstRegAt 926 = 1119 ∧
    dstRegAt 26 = 1061 ∧ dstRegAt 178 = 7170 ∧ dstRegAt 14 = 7505 ∧ dstRegAt 15 = 7504 ∧
    dstRegAt 921 = 8 ∧ dstRegAt 919 = 7175 ∧ dstRegAt 918 = 1118 ∧ dstRegAt 929 = 1120 ∧
    dstRegAt 936 = 1121 ∧ dstRegAt 945 = 7650 ∧ dstRegAt 938 = 7176 ∧ dstRegAt 947 = 7651 ∧
    dstRegAt 948 = 7652 := by
  decide +kernel

private theorem sR_lands_comp {p : Params} {L : Launch} {g w : Nat} {d' : D} {t t1 : TState}
    {pre : List (Nat × Instr)} (hpre : checkCodeTable kernel pre)
    (hx : execPath Assumptions.all L g pre t = some t1)
    (hk : ∃ path, checkCodeTable kernel path ∧ Step.Lands (code p L g w) path d' t1) :
    ∃ path, checkCodeTable kernel path ∧ Step.Lands (code p L g w) path d' t := by
  obtain ⟨path, hck, t', hx', ha, hi⟩ := hk
  exact ⟨pre ++ path, Step.checkCodeTable_append hpre hck, t',
    by rw [execPath_append, hx, Option.bind_some, hx'], ha, hi⟩

private theorem sR_lands_ite_pos {p : Params} {L : Launch} {g w : Nat} {d' : D} {t t1 t2 : TState}
    {c : Prop} {dc : Decidable c} {pre : List (Nat × Instr)} (hpre : checkCodeTable kernel pre)
    (hx : execPath Assumptions.all L g pre t = some (if c then t1 else t2)) (hc : c)
    (hk : ∃ path, checkCodeTable kernel path ∧ Step.Lands (code p L g w) path d' t1) :
    ∃ path, checkCodeTable kernel path ∧ Step.Lands (code p L g w) path d' t :=
  sR_lands_comp hpre (by rw [hx, sR_if_pos hc]) hk

private theorem sR_lands_ite_neg {p : Params} {L : Launch} {g w : Nat} {d' : D} {t t1 t2 : TState}
    {c : Prop} {dc : Decidable c} {pre : List (Nat × Instr)} (hpre : checkCodeTable kernel pre)
    (hx : execPath Assumptions.all L g pre t = some (if c then t1 else t2)) (hc : ¬c)
    (hk : ∃ path, checkCodeTable kernel path ∧ Step.Lands (code p L g w) path d' t2) :
    ∃ path, checkCodeTable kernel path ∧ Step.Lands (code p L g w) path d' t :=
  sR_lands_comp hpre (by rw [hx, sR_if_neg hc]) hk

/-- Tail of `pgEnter .warm 0` into `pgLd` (pc 940). -/
private theorem sR_k1ld_tail {p : Params} {L : Launch} {g w : Nat} {v : V} (t : TState)
    (hpc : t.pc = 940) (hf : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hst : StartRegs p L g w t) (hsu : SetupRegs p L g v t)
    (h913 : t.regs 7174 = some (w32 v.rnd)) (h675 : t.regs 7177 = some (w32 v.bq0))
    (h916 : t.regs 7178 = some (w32 v.bq1)) (h7179 : t.regs 7179 = some (w32 v.slot))
    (h7180 : t.regs 7180 = some (w32 v.par)) (h907 : t.regs 1116 = some (w32 v.r56))
    (h912 : t.regs 1117 = some (w32 (shru v.su.r29 31)))
    (h906 : t.regs 7 = some (.pred (scmpi .gt .s v.su.r28 10 && scmpi .lt .s v.su.r29 0)))
    (h538 : t.regs 123 = some (.pred (not14 w)))
    (h926 : t.regs 1119 = some (w32 (andi (shl (tidW L g) 3) 56)))
    (h921 : t.regs 8 = some (.pred ((0 : Fin 2).val = 0)))
    (h919 : t.regs 7175 = some (w32 (i32 (0 : Fin 2).val)))
    (h918 : t.regs 1118 = some (w32 (shl (sub32 v.r56 v.rnd) 7)))
    (h929 : t.regs 1120 = some (w32 (row0 p L g v .warm 0)))
    (h936 : t.regs 1121 = some (w32 (pgIdx (row0 p L g v .warm 0)))) :
    ∃ path, checkCodeTable kernel path ∧
      Step.Lands (code p L g w) path (D.mk' (.pgLd .warm 0) v) t := by
  have h7170 : t.regs 7170 = some (w32 (chosen v.sc)) := by
    have h := hsu.2.2.2.1; simp only [sR_k1regs] at h; exact h
  have h7505 : t.regs 7505 = some (b64 p.pageTableStride) := by
    have h := hst.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rStart_eq] at h
    exact h
  have h7504 : t.regs 7504 = some (b64 p.pageTableBase) := by
    have h := hst.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rStart_eq] at h
    exact h
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only at hpc hf hsub hacc
  subst hpc hf hsub hacc
  dsimp only at h921 h919 h918 h929 h936 h7170 h7505 h7504 h913 h675 h916 h7179 h7180 h907
  dsimp only at h912 h906 h538 h926
  refine ⟨_, Paths1.path_entry_204_ok, ?_⟩
  apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
  · rw [execPath_over rfl]
    dsimp only [Paths1.path_entry_204]
    pcc_loader [h936, h7170, h7505, h7504]
  · refine ⟨rfl, rfl, rfl, rfl, startRegs_over (pc := 940) hst,
      setupRegs_over (pc := 940) hsu, fun _ => ?_, fun h => absurd h (by decide), ?_⟩
    · refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [sR_k1regs, sR_regs] <;> sR_valx
    simp only [PgRegsAt]
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ => ?_, fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩ <;> simp only [sR_k1regs] <;> sR_valx

/-- Tail of `pgEnter .warm 0` into `pgSt` (pc 947). -/
private theorem sR_k1st_tail {p : Params} {L : Launch} {g w : Nat} {v : V} (t : TState)
    (hpc : t.pc = 947) (hf : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hst : StartRegs p L g w t) (hsu : SetupRegs p L g v t)
    (h913 : t.regs 7174 = some (w32 v.rnd)) (h675 : t.regs 7177 = some (w32 v.bq0))
    (h916 : t.regs 7178 = some (w32 v.bq1)) (h7179 : t.regs 7179 = some (w32 v.slot))
    (h7180 : t.regs 7180 = some (w32 v.par)) (h907 : t.regs 1116 = some (w32 v.r56))
    (h912 : t.regs 1117 = some (w32 (shru v.su.r29 31)))
    (h906 : t.regs 7 = some (.pred (scmpi .gt .s v.su.r28 10 && scmpi .lt .s v.su.r29 0)))
    (h538 : t.regs 123 = some (.pred (not14 w)))
    (h926 : t.regs 1119 = some (w32 (andi (shl (tidW L g) 3) 56)))
    (h921 : t.regs 8 = some (.pred ((0 : Fin 2).val = 0)))
    (h919 : t.regs 7175 = some (w32 (i32 (0 : Fin 2).val)))
    (h918 : t.regs 1118 = some (w32 (shl (sub32 v.r56 v.rnd) 7)))
    (h929 : t.regs 1120 = some (w32 (row0 p L g v .warm 0)))
    (h936 : t.regs 1121 = some (w32 (pgIdx (row0 p L g v .warm 0))))
    (h938 : t.regs 7176 = some (w32 (i32 0))) :
    ∃ path, checkCodeTable kernel path ∧
      Step.Lands (code p L g w) path (D.mk' (.pgSt .warm 0) { v with pw := i32 0 }) t := by
  have h7295 : t.regs 7295 = some (b64 (L.localBase + 96)) := by
    have h := hst.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rStart_eq] at h; exact h
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only at hpc hf hsub hacc
  subst hpc hf hsub hacc
  dsimp only at h921 h919 h918 h929 h936 h938 h7295 h913 h675 h916 h7179 h7180 h907
  dsimp only at h912 h906 h538 h926
  refine ⟨_, Paths1.path_entry_205_ok, ?_⟩
  apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
  · rw [execPath_over rfl]
    dsimp only [Paths1.path_entry_205]
    pcc_loader [h919, h7295]
  · refine ⟨rfl, rfl, rfl, rfl, startRegs_over (pc := 947) hst,
      setupRegs_over (pc := 947) hsu, fun _ => ?_, fun h => absurd h (by decide), ?_⟩
    · refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [sR_k1regs, sR_regs] <;> sR_valx
    simp only [PgRegsAt]
    refine ⟨?_, ?_, ?_, ?_, ?_, fun h => absurd h (by decide), fun _ => ⟨?_, ?_, ?_⟩,
      fun h => absurd h (by decide)⟩ <;> simp only [sR_k1regs] <;> sR_valx

private theorem sR_ck_take {l : List (Nat × Instr)} (n : Nat) (h : checkCodeTable kernel l) :
    checkCodeTable kernel (l.take n) := by
  unfold checkCodeTable at h ⊢; rw [List.map_take, List.map_take, h]

private theorem sR_ck_drop {l : List (Nat × Instr)} (n : Nat) (h : checkCodeTable kernel l) :
    checkCodeTable kernel (l.drop n) := by
  unfold checkCodeTable at h ⊢; rw [List.map_drop, List.map_drop, h]

/-- Stage B of `pgEnter .warm 0` (pc 928 through the row-bound branch). -/
private theorem sR_k1ld {p : Params} {L : Launch} {g w : Nat} {s : Site} {v : V} (t : TState)
    (hpc : t.pc = 928) (hf : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hst : StartRegs p L g w t) (hsu : SetupRegs p L g v t)
    (h913 : t.regs 7174 = some (w32 v.rnd)) (h675 : t.regs 7177 = some (w32 v.bq0))
    (h916 : t.regs 7178 = some (w32 v.bq1)) (h7179 : t.regs 7179 = some (w32 v.slot))
    (h7180 : t.regs 7180 = some (w32 v.par)) (h907 : t.regs 1116 = some (w32 v.r56))
    (h912 : t.regs 1117 = some (w32 (shru v.su.r29 31)))
    (h906 : t.regs 7 = some (.pred (scmpi .gt .s v.su.r28 10 && scmpi .lt .s v.su.r29 0)))
    (h538 : t.regs 123 = some (.pred (not14 w)))
    (h926 : t.regs 1119 = some (w32 (andi (shl (tidW L g) 3) 56)))
    (h921 : t.regs 8 = some (.pred ((0 : Fin 2).val = 0)))
    (h919 : t.regs 7175 = some (w32 (i32 (0 : Fin 2).val)))
    (h918 : t.regs 1118 = some (w32 (shl (sub32 v.r56 v.rnd) 7)))
    (h1968 : t.regs 1968 =
      some (w32 (or32 (andi (shru (tidW L g) 3) 7) (andi (shl (tidW L g) 3) 56))))
    (h1964 : t.regs 1964 = some (w32 (shl (i32 (0 : Fin 2).val) 6)))
    (hrc : geW (row0 p L g v .warm 0) v.ukw = false) :
    ∃ path, checkCodeTable kernel path ∧
      Step.Lands (code p L g w) path (pgEnter p L g (D.mk' s v) .warm 0) t := by
  have h1086 : t.regs 1086 = some (w32 v.ukw) := by
    have h := hsu.2.1; simp only [sR_k3regs] at h; exact h
  have h7302 : t.regs 7302 = some (b64 1) := by
    have h := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [sR_k3regs] at h; exact h
  have h1093 : t.regs 1093 = some (w32 (i32 1)) := by
    have h := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [sR_k3regs] at h; exact h
  have h1094 : t.regs 1094 = some (w32 (i32 3)) := by
    have h := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [sR_k3regs] at h; exact h
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only at hpc hf hsub hacc
  subst hpc hf hsub hacc
  dsimp only at h913 h675 h916 h7179 h7180 h907 h912 h906 h538 h926 h921 h919 h918 h1968
  dsimp only at h1964 h1086 h7302 h1093 h1094
  have hrc' := hrc
  rw [geW_eq] at hrc'
  simp only [scmp, PTX.compare, r32, row0] at hrc'
  have hd : pgEnter p L g (D.mk' s v) .warm 0 = D.mk' (.pgLd .warm 0) v := by
    simp [pgEnter, rowCond, hrc]
  rw [hd]
  apply sR_lands_ite_neg (sR_ck_drop 7 Paths1.path_entry_203_ok)
  case hx =>
    rw [execPath_over rfl]
    dsimp only [Paths1.path_entry_203, List.drop]
    pcc_loader [h1968, h918, h1964, h1086, h7302, h1093, h1094, setDst]
  case hc =>
    simp only [or32, andi, shru, shl, sub32, add32, r32, i32, truncBits_idem, ge_iff_le,
      Fin.val_zero, Nat.cast_zero] at hrc' ⊢
    rw [hrc']; decide
  case hk =>
    clear hrc' hrc hd
    refine sR_k1ld_tail _ rfl rfl rfl rfl (startRegs_over (pc := 928) hst)
      (setupRegs_over (pc := 928) hsu) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      sR_valx

/-- Stage B of `pgEnter .warm 0` (pc 928 through the row-bound branch). -/
private theorem sR_k1st {p : Params} {L : Launch} {g w : Nat} {s : Site} {v : V} (t : TState)
    (hpc : t.pc = 928) (hf : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hst : StartRegs p L g w t) (hsu : SetupRegs p L g v t)
    (h913 : t.regs 7174 = some (w32 v.rnd)) (h675 : t.regs 7177 = some (w32 v.bq0))
    (h916 : t.regs 7178 = some (w32 v.bq1)) (h7179 : t.regs 7179 = some (w32 v.slot))
    (h7180 : t.regs 7180 = some (w32 v.par)) (h907 : t.regs 1116 = some (w32 v.r56))
    (h912 : t.regs 1117 = some (w32 (shru v.su.r29 31)))
    (h906 : t.regs 7 = some (.pred (scmpi .gt .s v.su.r28 10 && scmpi .lt .s v.su.r29 0)))
    (h538 : t.regs 123 = some (.pred (not14 w)))
    (h926 : t.regs 1119 = some (w32 (andi (shl (tidW L g) 3) 56)))
    (h921 : t.regs 8 = some (.pred ((0 : Fin 2).val = 0)))
    (h919 : t.regs 7175 = some (w32 (i32 (0 : Fin 2).val)))
    (h918 : t.regs 1118 = some (w32 (shl (sub32 v.r56 v.rnd) 7)))
    (h1968 : t.regs 1968 =
      some (w32 (or32 (andi (shru (tidW L g) 3) 7) (andi (shl (tidW L g) 3) 56))))
    (h1964 : t.regs 1964 = some (w32 (shl (i32 (0 : Fin 2).val) 6)))
    (hrc : geW (row0 p L g v .warm 0) v.ukw = true) :
    ∃ path, checkCodeTable kernel path ∧
      Step.Lands (code p L g w) path (pgEnter p L g (D.mk' s v) .warm 0) t := by
  have h1086 : t.regs 1086 = some (w32 v.ukw) := by
    have h := hsu.2.1; simp only [sR_k3regs] at h; exact h
  have h7302 : t.regs 7302 = some (b64 1) := by
    have h := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [sR_k3regs] at h; exact h
  have h1093 : t.regs 1093 = some (w32 (i32 1)) := by
    have h := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [sR_k3regs] at h; exact h
  have h1094 : t.regs 1094 = some (w32 (i32 3)) := by
    have h := hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [sR_k3regs] at h; exact h
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only at hpc hf hsub hacc
  subst hpc hf hsub hacc
  dsimp only at h913 h675 h916 h7179 h7180 h907 h912 h906 h538 h926 h921 h919 h918 h1968
  dsimp only at h1964 h1086 h7302 h1093 h1094
  have hrc' := hrc
  rw [geW_eq] at hrc'
  simp only [scmp, PTX.compare, r32, row0] at hrc'
  have hd : pgEnter p L g (D.mk' s v) .warm 0 =
      D.mk' (.pgSt .warm 0) { v with pw := i32 0 } := by
    simp [pgEnter, rowCond, hrc]
  rw [hd]
  apply sR_lands_ite_pos (sR_ck_drop 7 Paths1.path_entry_203_ok)
  case hx =>
    rw [execPath_over rfl]
    dsimp only [Paths1.path_entry_203, List.drop]
    pcc_loader [h1968, h918, h1964, h1086, h7302, h1093, h1094, setDst]
  case hc =>
    simp only [or32, andi, shru, shl, sub32, add32, r32, i32, truncBits_idem, ge_iff_le,
      Fin.val_zero, Nat.cast_zero] at hrc' ⊢
    rw [hrc']; decide
  case hk =>
    clear hrc' hrc hd
    refine sR_k1st_tail _ rfl rfl rfl rfl (startRegs_over (pc := 928) hst)
      (setupRegs_over (pc := 928) hsu) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      sR_valx

/-- `pgEnter .warm 0` from pc 917 (head of a warm round). -/
private theorem sR_k1 {p : Params} {L : Launch} {g w : Nat} {s : Site} {v : V} (t : TState)
    (hpc : t.pc = 917) (hf : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hst : StartRegs p L g w t) (hsu : SetupRegs p L g v t) (hring : RingRegs v t)
    (h913 : t.regs (dstRegAt 913) = some (w32 v.rnd))
    (h675 : t.regs (dstRegAt 675) = some (w32 v.bq0))
    (h916 : t.regs (dstRegAt 916) = some (w32 v.bq1))
    (h907 : t.regs (dstRegAt 907) = some (w32 v.r56))
    (h912 : t.regs (dstRegAt 912) = some (w32 (shru v.su.r29 31)))
    (h906 : t.regs (dstRegAt 906) =
      some (.pred (scmpi .gt .s v.su.r28 10 && scmpi .lt .s v.su.r29 0)))
    (h538 : t.regs (dstRegAt 538) = some (.pred (not14 w))) :
    ∃ path, checkCodeTable kernel path ∧
      Step.Lands (code p L g w) path (pgEnter p L g (D.mk' s v) .warm 0) t := by
  simp only [sR_k1regs] at h913 h675 h916 h907 h912 h906 h538
  have h1061 : t.regs 1061 = some (w32 (tidW L g)) := by
    have h := hst.1; simp only [rStart_eq] at h; exact h
  have h7179 : t.regs 7179 = some (w32 v.slot) := by
    have h := hring.1; simp only [sR_regs] at h; exact h
  have h7180 : t.regs 7180 = some (w32 v.par) := by
    have h := hring.2; simp only [sR_regs] at h; exact h
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only at hpc hf hsub hacc
  subst hpc hf hsub hacc
  dsimp only at h913 h675 h916 h907 h912 h906 h538 h1061 h7179 h7180
  apply sR_lands_comp (Step.checkCodeTable_append Paths1.path_entry_202_ok
    (sR_ck_take 7 Paths1.path_entry_203_ok))
  case hx =>
    rw [execPath_over rfl]
    dsimp only [Paths1.path_entry_202, Paths1.path_entry_203, List.take, List.cons_append,
      List.nil_append]
    pcc_loader [h913, h907, h1061, setDst]
  case hk =>
    cases hrc : geW (row0 p L g v .warm 0) v.ukw
    · refine sR_k1ld _ rfl rfl rfl rfl (startRegs_over (pc := 917) hst)
        (setupRegs_over (pc := 917) hsu) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hrc <;>
        sR_valx
    · refine sR_k1st _ rfl rfl rfl rfl (startRegs_over (pc := 917) hst)
        (setupRegs_over (pc := 917) hsu) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hrc <;>
        sR_valx

private theorem sR_k2regs :
    dstRegAt 35 = 1062 ∧ dstRegAt 906 = 7 ∧ dstRegAt 478 = 1091 ∧ dstRegAt 1354 = 7181 ∧
    cpTensorBarAt (tcPc 6 0) = 1142 ∧ mbarAddrAt (twPc 6) = 2121 ∧ dstRegAt 675 = 7177 ∧
    dstRegAt 907 = 1116 ∧ dstRegAt 912 = 1117 := by
  decide +kernel

/-- `afterWarm` from pc 1353, TMA group 6 branch (warp 14 with a long tail). -/
private theorem sR_k2c {p : Params} {L : Launch} {g w : Nat} {s : Site} {v : V} (t : TState)
    (hpc : t.pc = 1353) (hf : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hst : StartRegs p L g w t) (hsu : SetupRegs p L g v t) (hring : RingRegs v t)
    (h675 : t.regs (dstRegAt 675) = some (w32 v.bq0))
    (h907 : t.regs (dstRegAt 907) = some (w32 v.r56))
    (h906 : t.regs (dstRegAt 906) =
      some (.pred (scmpi .gt .s v.su.r28 10 && scmpi .lt .s v.su.r29 0)))
    (h912 : t.regs (dstRegAt 912) = some (w32 (shru v.su.r29 31)))
    (hc : (not14 w || !(scmpi .gt .s v.su.r28 10 && scmpi .lt .s v.su.r29 0)) = false) :
    ∃ path, checkCodeTable kernel path ∧
      Step.Lands (code p L g w) path (afterWarm p L g w (D.mk' s v)) t := by
  simp only [sR_k2regs] at h675 h907 h906 h912
  have h1062 : t.regs 1062 = some (b32 w) := by
    have h := hst.2.1; simp only [rStart_eq] at h; exact h
  have h1091 : t.regs 1091 = some (w32 v.su.r31) := by
    have h := hsu.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [sR_k2regs] at h; exact h
  have h2535 : t.regs 2535 = some (w32 (sbW L)) := by
    have h := hst.2.2.2.2.1; simp only [rStart_eq] at h; simpa [b32, w32, sbW] using h
  have h7179 : t.regs 7179 = some (w32 v.slot) := by
    have h := hring.1; simp only [sR_regs] at h; exact h
  have h7180 : t.regs 7180 = some (w32 v.par) := by
    have h := hring.2; simp only [sR_regs] at h; exact h
  have hd : afterWarm p L g w (D.mk' s v) = D.mk' (.tw 6) v := by
    simp only [afterWarm, blocks, D.iteS, hc]; rfl
  rw [hd]
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only at hpc hf hsub hacc
  subst hpc hf hsub hacc
  dsimp only at h675 h907 h906 h912 h1062 h1091 h2535 h7179 h7180
  refine ⟨_, Step.checkCodeTable_append Paths1.path_entry_294_ok Paths1.path_entry_295_ok, ?_⟩
  apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
  · apply sR_execPath_append
    case h1 =>
      rw [execPath_over rfl]
      dsimp only [Paths1.path_entry_294]
      pcc_loader [h1062, h906, h1091]
    refine sR_execPath_ite_false ?_ ?_
    · simp only [bne_iff_ne, ne_eq, Bool.not_eq_false]
      exact fun h => absurd (h.symm.trans hc) (by decide)
    · dsimp only [Paths1.path_entry_295]
      pcc_loader [h2535]
  · refine ⟨rfl, rfl, rfl, rfl, startRegs_over (pc := 1353) hst,
      setupRegs_over (pc := 1353) hsu, ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
      simp only [sR_regs, sR_k2regs] <;> sR_valx

/-- `afterWarm` from pc 1353, tail branch into the second scheduler pass. -/
private theorem sR_k2a {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m) {s : Site}
    {v : V} (t : TState)
    (hpc : t.pc = 1353) (hf : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hst : StartRegs p L g w t) (hsu : SetupRegs p L g v t) (hring : RingRegs v t)
    (h906 : t.regs (dstRegAt 906) =
      some (.pred (scmpi .gt .s v.su.r28 10 && scmpi .lt .s v.su.r29 0)))
    (hc : (not14 w || !(scmpi .gt .s v.su.r28 10 && scmpi .lt .s v.su.r29 0)) = true)
    (hc2 : scmp .ge .s (warmRounds v) v.su.r31 = true) :
    ∃ path, checkCodeTable kernel path ∧
      Step.Lands (code p L g w) path (afterWarm p L g w (D.mk' s v)) t := by
  simp only [sR_k2regs] at h906
  have h1062 : t.regs 1062 = some (b32 w) := by
    have h := hst.2.1; simp only [rStart_eq] at h; exact h
  have h1091 : t.regs 1091 = some (w32 v.su.r31) := by
    have h := hsu.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [sR_k2regs] at h; exact h
  have h7179 : t.regs 7179 = some (w32 v.slot) := by
    have h := hring.1; simp only [sR_regs] at h; exact h
  have h7180 : t.regs 7180 = some (w32 v.par) := by
    have h := hring.2; simp only [sR_regs] at h; exact h
  have hd : afterWarm p L g w (D.mk' s v) =
      passStart p L g true (D.mk' s { v with rnd := warmRounds v }) := by
    simp only [afterWarm, afterTail, blocks, D.iteS, hc, hc2, ↓reduceIte, sR_eta_ps]
  rw [hd]
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only at hpc hf hsub hacc
  subst hpc hf hsub hacc
  dsimp only at h906 h1062 h1091 h7179 h7180
  apply sR_lands_ite_pos (Step.checkCodeTable_append Paths1.path_entry_294_ok
    Paths1.path_entry_305_ok)
  case hx =>
    apply sR_execPath_append
    case h1 =>
      rw [execPath_over rfl]
      dsimp only [Paths1.path_entry_294]
      pcc_loader [h1062, h906, h1091]
    refine sR_execPath_ite_true ?_ ?_
    · simp only [bne_iff_ne, ne_eq, Bool.not_eq_false]
      exact hc
    · dsimp only [Paths1.path_entry_305]
      pcc_loader [h1091]
  case hc =>
    simp only [bne_iff_ne, ne_eq, Bool.not_eq_false]
    exact hc2
  case hk =>
    refine sR_k4 hp _ rfl rfl rfl rfl (startRegs_over (pc := 1353) hst)
      (setupRegs_over (pc := 1353) hsu) ?_
    refine ⟨?_, ?_⟩
    · rw [sR_regs.1]; sR_val
    · rw [sR_regs.2.1]; sR_val

/-- `afterWarm` from pc 1353, tail branch into the steady loop. -/
private theorem sR_k2b {p : Params} {L : Launch} {g w : Nat} {s : Site}
    {v : V} (t : TState)
    (hpc : t.pc = 1353) (hf : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hst : StartRegs p L g w t) (hsu : SetupRegs p L g v t) (hring : RingRegs v t)
    (h907 : t.regs (dstRegAt 907) = some (w32 v.r56))
    (h906 : t.regs (dstRegAt 906) =
      some (.pred (scmpi .gt .s v.su.r28 10 && scmpi .lt .s v.su.r29 0)))
    (hc : (not14 w || !(scmpi .gt .s v.su.r28 10 && scmpi .lt .s v.su.r29 0)) = true)
    (hc2 : scmp .ge .s (warmRounds v) v.su.r31 = false) :
    ∃ path, checkCodeTable kernel path ∧
      Step.Lands (code p L g w) path (afterWarm p L g w (D.mk' s v)) t := by
  simp only [sR_k2regs] at h906 h907
  have h1062 : t.regs 1062 = some (b32 w) := by
    have h := hst.2.1; simp only [rStart_eq] at h; exact h
  have h1091 : t.regs 1091 = some (w32 v.su.r31) := by
    have h := hsu.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [sR_k2regs] at h; exact h
  have h7170 : t.regs 7170 = some (w32 (chosen v.sc)) := by
    have h := hsu.2.2.2.1; simp only [sR_k1regs] at h; exact h
  have h1061 : t.regs 1061 = some (w32 (tidW L g)) := by
    have h := hst.1; simp only [rStart_eq] at h; exact h
  have h7505 : t.regs 7505 = some (b64 p.pageTableStride) := by
    have h := hst.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rStart_eq] at h
    exact h
  have h7504 : t.regs 7504 = some (b64 p.pageTableBase) := by
    have h := hst.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [rStart_eq] at h
    exact h
  have h7179 : t.regs 7179 = some (w32 v.slot) := by
    have h := hring.1; simp only [sR_regs] at h; exact h
  have h7180 : t.regs 7180 = some (w32 v.par) := by
    have h := hring.2; simp only [sR_regs] at h; exact h
  have hd : afterWarm p L g w (D.mk' s v) =
      pgEnter p L g (D.mk' s { v with rnd := warmRounds v }) .steady 0 := by
    simp only [afterWarm, afterTail, blocks, D.iteS, hc, hc2, ↓reduceIte, Bool.false_eq_true]
    rfl
  rw [hd]
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only at hpc hf hsub hacc
  subst hpc hf hsub hacc
  dsimp only at h906 h907 h1062 h1091 h7170 h1061 h7505 h7504 h7179 h7180
  apply sR_lands_ite_neg (Step.checkCodeTable_append Paths1.path_entry_294_ok
    Paths1.path_entry_305_ok)
  case hx =>
    apply sR_execPath_append
    case h1 =>
      rw [execPath_over rfl]
      dsimp only [Paths1.path_entry_294]
      pcc_loader [h1062, h906, h1091]
    refine sR_execPath_ite_true ?_ ?_
    · simp only [bne_iff_ne, ne_eq, Bool.not_eq_false]
      exact hc
    · dsimp only [Paths1.path_entry_305]
      pcc_loader [h1091]
  case hc =>
    simp only [bne_iff_ne, ne_eq, Bool.not_eq_false]
    exact fun h => absurd (h.symm.trans hc2) (by decide)
  case hk =>
    apply sR_lands_comp Paths1.path_entry_306_ok
    case hx =>
      dsimp only [Paths1.path_entry_306]
      pcc_loader [h1061, h7170, h7505, h7504]
    case hk =>
      refine sR_k3 _ rfl rfl rfl rfl (startRegs_over (pc := 1353) hst)
        (setupRegs_over (pc := 1353) hsu) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · refine ⟨?_, ?_⟩
        · rw [sR_regs.1]; sR_valx
        · rw [sR_regs.2.1]; sR_valx
      all_goals simp only [sR_k3regs]; sR_valx

private theorem sR_post_pos {p : Params} {L : Launch} {g w : Nat} {d d' : D} {e : Event}
    {u t1 t2 : TState} {c : Prop} {dc : Decidable c} {pre : List (Nat × Instr)}
    (hn : (code p L g w).next d e = some (some d')) (hpre : checkCodeTable kernel pre)
    (hx : execPath Assumptions.all L g pre u = some (if c then t1 else t2)) (hc : c)
    (hk : ∃ path, checkCodeTable kernel path ∧ Step.Lands (code p L g w) path d' t1) :
    PostS (code p L g w) d e u :=
  sR_post_comp hn hpre (by rw [hx, sR_if_pos hc]) hk

private theorem sR_post_neg {p : Params} {L : Launch} {g w : Nat} {d d' : D} {e : Event}
    {u t1 t2 : TState} {c : Prop} {dc : Decidable c} {pre : List (Nat × Instr)}
    (hn : (code p L g w).next d e = some (some d')) (hpre : checkCodeTable kernel pre)
    (hx : execPath Assumptions.all L g pre u = some (if c then t1 else t2)) (hc : ¬c)
    (hk : ∃ path, checkCodeTable kernel path ∧ Step.Lands (code p L g w) path d' t2) :
    PostS (code p L g w) d e u :=
  sR_post_comp hn hpre (by rw [hx, sR_if_neg hc]) hk

/-- `afterWarm` from pc 1353. -/
private theorem sR_k2 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m) {s : Site}
    {v : V} (t : TState)
    (hpc : t.pc = 1353) (hf : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hst : StartRegs p L g w t) (hsu : SetupRegs p L g v t) (hring : RingRegs v t)
    (h675 : t.regs (dstRegAt 675) = some (w32 v.bq0))
    (h907 : t.regs (dstRegAt 907) = some (w32 v.r56))
    (h906 : t.regs (dstRegAt 906) =
      some (.pred (scmpi .gt .s v.su.r28 10 && scmpi .lt .s v.su.r29 0)))
    (h912 : (not14 w || !(scmpi .gt .s v.su.r28 10 && scmpi .lt .s v.su.r29 0)) = false →
      t.regs (dstRegAt 912) = some (w32 (shru v.su.r29 31))) :
    ∃ path, checkCodeTable kernel path ∧
      Step.Lands (code p L g w) path (afterWarm p L g w (D.mk' s v)) t := by
  cases hc : (not14 w || !(scmpi .gt .s v.su.r28 10 && scmpi .lt .s v.su.r29 0))
  · exact sR_k2c t hpc hf hsub hacc hst hsu hring h675 h907 h906 (h912 hc) hc
  · cases hc2 : scmp .ge .s (warmRounds v) v.su.r31
    · exact sR_k2b t hpc hf hsub hacc hst hsu hring h907 h906 hc hc2
    · exact sR_k2a hp t hpc hf hsub hacc hst hsu hring h906 hc hc2

private theorem sR_dregs :
    dstRegAt 1140 = 1139 ∧ dstRegAt 1142 = 2064 ∧ dstRegAt 1204 = 1141 ∧ dstRegAt 913 = 7174 ∧
    dstRegAt 478 = 1091 := by
  decide +kernel

private theorem sR_arr_wt {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.arrive .warm true, v, k⟩ := by
  have hsb := sbW_mod8 hp.shared.1
  have hcode : kernel.code[arrivePc 3]? = some ⟨none, .cpAsyncArrive true 1141 32 false⟩ :=
    s01_code (by kernel_rfl)
  refine sAt_of_post (hcode := hcode) rfl rfl fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  obtain ⟨hpc, hft, hsub, hacc, hst, hsu, -, hW, h1140, h1204, -, -, -, h1142⟩ := hat
  simp only [sR_dregs] at h1140 h1204 h1142
  have hmb := mbarLoc_mod8 (L := L) (g := g) (off := 32) h1204
    (wrapAddr32_mod8 (add32_mod8 hsb (shl3_mod8 _)) (by decide))
  obtain ⟨-, hu⟩ := site_async_arrive (pc := arrivePc 3) hcode hcode (by simpa using hmb)
    (by intro h; cases h) hf
  obtain rfl := Option.some.inj hu
  obtain ⟨h913, h675, h916, -, h907, h912, h906, h538, -⟩ := hW
  have h7174 : t.regs 7174 = some (w32 v.rnd) := by simp only [sR_dregs] at h913; exact h913
  have h1091 : t.regs 1091 = some (w32 v.su.r31) := by
    have h := hsu.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [sR_dregs] at h; exact h
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only [Site.pc] at hpc hft hsub hacc
  have hacc0 : acc = [] := by simp [hacc, hk0, accOf]
  have hsub0 : sub = 0 := by simp [hsub, hk0]
  subst hpc hft hsub0 hacc0
  simp only [sR_k1regs] at h675 h907 h906 h912 h538 h916
  dsimp only at h1140 h1142 h7174 h1091 h675 h907 h906 h912 h538 h916
  cases hc : scmp .ne .b (addi v.rnd 1) (warmRounds v)
  · apply sR_post_neg (d' := afterWarm p L g w (D.mk' (.arrive .warm true) (roundV v)))
      (by simp [code, succ, afterArrive, warmEnd, hc, D.iteS]; rfl) Paths1.path_entry_293_ok
    case hx =>
      simp only [PTX.next]
      rw [execPath_over rfl]
      dsimp only [Paths1.path_entry_293]
      sR_pcc0 [h1140, h1142, h7174, h1091]
    case hc =>
      simp only [bne_iff_ne, ne_eq, Bool.not_eq_false, decide_eq_true_eq, sR_min_beq_max,
        Bool.false_eq_true, ↓reduceIte, not_not]
      simp only [scmp, compare, min32, max32, addi, i32, r32, warmRounds, truncBits_idem,
        decide_eq_false_iff_not, not_not, ne_eq, decide_eq_true_eq, gt_iff_lt] at hc
      exact hc
    case hk =>
      refine sR_k2 hp _ rfl rfl rfl rfl (startRegs_over (pc := arrivePc 3) hst)
        (setupRegs_over (pc := arrivePc 3) hsu) ⟨?_, ?_⟩ ?_ ?_ ?_ (fun _ => ?_)
      · rw [sR_regs.1]; sR_val
      · rw [sR_regs.2.1]; sR_val
      · rw [sR_k1regs.2.1]; sR_val
      · rw [sR_k1regs.2.2.2.1]; sR_val
      · rw [sR_k1regs.2.2.2.2.2.1]; sR_val
      · rw [sR_k1regs.2.2.2.2.1]; sR_val
  · apply sR_post_pos (d' := pgEnter p L g (D.mk' (.arrive .warm true) (roundV v)) .warm 0)
      (by simp [code, succ, afterArrive, warmEnd, hc, D.iteS]; rfl) Paths1.path_entry_293_ok
    case hx =>
      simp only [PTX.next]
      rw [execPath_over rfl]
      dsimp only [Paths1.path_entry_293]
      sR_pcc0 [h1140, h1142, h7174, h1091]
    case hc =>
      simp only [bne_iff_ne, ne_eq, Bool.not_eq_false, decide_eq_true_eq, sR_min_beq_max,
        Bool.false_eq_true, ↓reduceIte]
      simp only [scmp, compare, min32, max32, addi, i32, r32, warmRounds, truncBits_idem,
        ne_eq, decide_eq_true_eq, gt_iff_lt] at hc
      exact hc
    case hk =>
      refine sR_k1 _ rfl rfl rfl rfl (startRegs_over (pc := arrivePc 3) hst)
        (setupRegs_over (pc := arrivePc 3) hsu) ⟨?_, ?_⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [sR_regs.1]; sR_val
      · rw [sR_regs.2.1]; sR_val
      · rw [sR_k1regs.1]; sR_val
      · rw [sR_k1regs.2.1]; sR_val
      · rw [sR_k1regs.2.2.1]; sR_val
      · rw [sR_k1regs.2.2.2.1]; sR_val
      · rw [sR_k1regs.2.2.2.2.1]; sR_val
      · rw [sR_k1regs.2.2.2.2.2.1]; sR_val
      · rw [sR_k1regs.2.2.2.2.2.2.1]; sR_val

private theorem sR_bregs :
    dstRegAt 803 = 164 ∧ dstRegAt 462 = 1088 ∧ dstRegAt 475 = 1089 := by
  decide +kernel

private theorem sR_lt2_gt10 {x : BitVec 64} (h1 : scmpi .lt .s x 2 = true)
    (h2 : scmpi .gt .s x 10 = true) : False := by
  have e2 : toSigned 32 (i32 2) = 2 := by decide
  have e10 : toSigned 32 (i32 10) = 10 := by decide
  simp only [scmpi, compare, decide_eq_true_eq, e2, e10] at h1 h2
  omega

private theorem sR_arr_pt {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.arrive .prime true, v, k⟩ := by
  have hsb := sbW_mod8 hp.shared.1
  have hcode : kernel.code[arrivePc 1]? = some ⟨none, .cpAsyncArrive true 2535 40 false⟩ :=
    s01_code (by kernel_rfl)
  refine sAt_of_post (hcode := hcode) rfl rfl fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  have h2535 : t.regs 2535 = some (w32 (sbW L)) := by
    have h := hat.2.2.2.2.1.2.2.2.2.1; simp only [rStart_eq] at h; simpa [b32, w32, sbW] using h
  have hmb := mbarLoc_mod8 (L := L) (g := g) (off := 40) h2535
    (wrapAddr32_mod8 hsb (by decide))
  obtain ⟨-, hu⟩ := site_async_arrive (pc := arrivePc 1) hcode hcode (by simpa using hmb)
    (by intro h; cases h) hf
  obtain rfl := Option.some.inj hu
  obtain ⟨hpc, hft, hsub, hacc, hst, hsu, -, h538, h675, h803⟩ := hat
  simp only [sR_bregs, sR_k1regs] at h538 h675 h803
  have h1088 : t.regs 1088 = some (w32 v.su.r28) := by
    have h := hsu.2.2.2.2.2.2.2.2.1; simp only [sR_bregs] at h; exact h
  have h1089 : t.regs 1089 = some (w32 v.su.r29) := by
    have h := hsu.2.2.2.2.2.2.2.2.2.1; simp only [sR_bregs] at h; exact h
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only [Site.pc] at hpc hft hsub hacc
  have hacc0 : acc = [] := by simp [hacc, hk0, accOf]
  have hsub0 : sub = 0 := by simp [hsub, hk0]
  subst hpc hft hsub0 hacc0
  dsimp only at h538 h675 h803 h1088 h1089
  cases hc : scmpi .lt .s v.su.r28 2
  · let v1 : V := { v with slot := i32 2, par := i32 1, r56 := addi (blocks p L g v) (-2) }
    apply sR_post_neg
      (d' := pgEnter p L g (D.mk' (.arrive .prime true) { v1 with rnd := i32 0, bq1 := v.bq0 })
        .warm 0)
      (by simp [code, succ, afterArrive, afterPrime, blocks, hc, D.iteS]; rfl)
      Paths1.path_entry_200_ok
    case hx =>
      simp only [PTX.next]
      rw [execPath_over rfl]
      dsimp only [Paths1.path_entry_200]
      pcc_loader [h1088, h803]
    case hc =>
      simp only [bne_iff_ne, ne_eq, Bool.not_eq_false]
      exact fun h => absurd (h.symm.trans hc) (by decide)
    case hk =>
      apply sR_lands_comp Paths1.path_entry_201_ok
      case hx =>
        dsimp only [Paths1.path_entry_201]
        pcc_loader [h1089, h675]
      case hk =>
        refine sR_k1 _ rfl rfl rfl rfl (startRegs_over (pc := arrivePc 1) hst)
          (setupRegs_over (pc := arrivePc 1) hsu) ⟨?_, ?_⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · rw [sR_regs.1]; sR_val
        · rw [sR_regs.2.1]; sR_val
        · rw [sR_k1regs.1]; sR_val
        · rw [sR_k1regs.2.1]; sR_val
        · rw [sR_k1regs.2.2.1]; sR_val
        · rw [sR_k1regs.2.2.2.1]; sR_val
        · rw [sR_k1regs.2.2.2.2.1]; sR_val
        · rw [sR_k1regs.2.2.2.2.2.1]; sR_val
        · rw [sR_k1regs.2.2.2.2.2.2.1]; sR_val
  · let v1 : V := { v with slot := i32 2, par := i32 1, r56 := addi (blocks p L g v) (-2) }
    apply sR_post_pos (d' := afterWarm p L g w (D.mk' (.arrive .prime true) v1))
      (by simp [code, succ, afterArrive, afterPrime, blocks, hc, D.iteS]; rfl)
      Paths1.path_entry_200_ok
    case hx =>
      simp only [PTX.next]
      rw [execPath_over rfl]
      dsimp only [Paths1.path_entry_200]
      pcc_loader [h1088, h803]
    case hc =>
      simp only [bne_iff_ne, ne_eq, Bool.not_eq_false]
      exact hc
    case hk =>
      refine sR_k2 hp _ rfl rfl rfl rfl (startRegs_over (pc := arrivePc 1) hst)
        (setupRegs_over (pc := arrivePc 1) hsu) ⟨?_, ?_⟩ ?_ ?_ ?_ ?_
      · rw [sR_regs.1]; sR_val
      · rw [sR_regs.2.1]; sR_val
      · rw [sR_k1regs.2.1]; sR_val
      · rw [sR_k1regs.2.2.2.1]; sR_val
      · rw [sR_k1regs.2.2.2.2.2.1]; sR_val
      · intro hcc
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Bool.and_eq_true] at hcc
        exact (sR_lt2_gt10 hc hcc.2.1).elim

private theorem stepAt_arrive {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {per : Per} {half : Bool} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.arrive per half, v, k⟩ := by
  cases per <;> cases half
  · exact sR_arr_pf hp
  · exact sR_arr_pt hp
  · exact sR_arr_wf hp
  · exact sR_arr_wt hp
  · exact sR_arr_sf hp
  · exact sR_arr_st hp


/-! ### 7.x TMA groups (`tw`, `te`, `ta`, `tc`) and drain (`dw`, `dq`, `de`, `da`) -/

/-- Every register read by `TmaRegsAt` for some group. -/
private def sT_U : List Nat :=
  packetFixedRegs ++ [dstRegAt 1142] ++
  (List.finRange 16).map (fun j => cpAsyncSzAt (cpPc 0 j)) ++
  (List.finRange 16).map (fun j => cpAsyncSzAt (cpPc 2 j)) ++
  (List.finRange 7).map (fun i => mbarAddrAt (twPc i)) ++
  (List.finRange 4).map (fun i => mbarParAt (twPc ⟨i.val, by omega⟩)) ++
  [cpTensorBarAt (tcPc 1 0), cpTensorBarAt (tcPc 4 0), cpTensorBarAt (tcPc 6 0)]

private theorem sT_tma_frame {p : Params} {L : Launch} {g w : Nat} {v : V} {tg : Fin 7}
    {t t' : TState}
    (h : TmaRegsAt p L g w v tg t) (heq : ∀ r ∈ sT_U, t'.regs r = t.regs r) :
    TmaRegsAt p L g w v tg t' := by
  have hpf : ∀ r ∈ packetFixedRegs, t'.regs r = t.regs r := fun r hr =>
    heq r (by simp [sT_U, hr])
  have hU : ∀ r, r ∈ sT_U → t'.regs r = t.regs r := heq
  obtain ⟨hsu, hmid, hgrp⟩ := h
  refine ⟨setupRegs_frame hsu (fun r hr => hpf r (by simp [packetFixedRegs, hr])), ?_, ?_⟩
  · split_ifs at hmid ⊢ with h1 h2
    · exact ⟨(hpf _ (by simp [packetFixedRegs])).trans hmid.1,
        (hpf _ (by simp [packetFixedRegs])).trans hmid.2.1,
        szReady_frame hmid.2.2 (fun j _ => hU _ (by simp [sT_U]))⟩
    · exact ⟨warmRegs_frame hmid.1 hpf, (hpf _ (by simp [packetFixedRegs])).trans hmid.2.1,
        (hU _ (by simp [sT_U])).trans hmid.2.2.1,
        szReady_frame hmid.2.2.2 (fun j _ => hU _ (by simp [sT_U]))⟩
    · exact ⟨ringRegs_frame hmid.1 hpf, (hpf _ (by simp [packetFixedRegs])).trans hmid.2.1,
        (hpf _ (by simp [packetFixedRegs])).trans hmid.2.2.1,
        (hpf _ (by simp [packetFixedRegs])).trans hmid.2.2.2.1,
        (hpf _ (by simp [packetFixedRegs])).trans hmid.2.2.2.2⟩
  · have hA : ∀ i : Fin 7, t'.regs (mbarAddrAt (twPc i)) = t.regs (mbarAddrAt (twPc i)) :=
      fun i => hU _ (by simp [sT_U])
    have hP : ∀ i : Fin 4, t'.regs (mbarParAt (twPc ⟨i.val, by omega⟩)) =
        t.regs (mbarParAt (twPc ⟨i.val, by omega⟩)) := fun i => hU _ (by simp [sT_U])
    fin_cases tg
    · exact ⟨(hA 0).trans hgrp.1, (hP 0).trans hgrp.2⟩
    · exact ⟨(hU _ (by simp [sT_U])).trans hgrp.1, (hA 1).trans hgrp.2.1,
        (hP 1).trans hgrp.2.2⟩
    · exact ⟨(hA 2).trans hgrp.1, (hP 2).trans hgrp.2⟩
    · exact ⟨(hA 3).trans hgrp.1, (hP 3).trans hgrp.2⟩
    · exact ⟨(hU _ (by simp [sT_U])).trans hgrp.1, (hA 4).trans hgrp.2⟩
    · exact (hA 5).trans hgrp
    · exact ⟨(hU _ (by simp [sT_U])).trans hgrp.1, (hA 6).trans hgrp.2⟩

/-- The group-independent registers read by `TmaRegsAt`. -/
private def sT_Uc : List Nat :=
  packetFixedRegs ++ [dstRegAt 1142] ++
  (List.finRange 16).map (fun j => cpAsyncSzAt (cpPc 0 j)) ++
  (List.finRange 16).map (fun j => cpAsyncSzAt (cpPc 2 j))

/-- The period-dependent middle part of `TmaRegsAt`. -/
private def sT_mid (L : Launch) (g w : Nat) (v : V) (tg : Fin 7) (t : TState) : Prop :=
  if tg.val < 4 then
    t.regs (dstRegAt 538) = some (.pred (not14 w)) ∧
    t.regs (dstRegAt 675) = some (w32 v.bq0) ∧
    SzReady 0 (lenPrime L g v) 16 t
  else if tg.val < 6 then
    WarmRegs L g w v t ∧
    t.regs (dstRegAt 1140) = some (w32 (nslot v.slot)) ∧
    t.regs (dstRegAt 1142) = some (w32 (npar v.slot v.par)) ∧
    SzReady 2 v.len 16 t
  else
    RingRegs v t ∧
    t.regs (dstRegAt 675) = some (w32 v.bq0) ∧
    t.regs (dstRegAt 907) = some (w32 v.r56) ∧
    t.regs (dstRegAt 912) = some (w32 (shru v.su.r29 31)) ∧
    t.regs (dstRegAt 1354) = some (w32 (warmRounds v))

private theorem sT_mid_frame {p : Params} {L : Launch} {g w : Nat} {v : V} {tg : Fin 7}
    {t t' : TState}
    (h : TmaRegsAt p L g w v tg t) (heq : ∀ r ∈ sT_Uc, t'.regs r = t.regs r) :
    SetupRegs p L g v t' ∧ sT_mid L g w v tg t' := by
  have hpf : ∀ r ∈ packetFixedRegs, t'.regs r = t.regs r := fun r hr =>
    heq r (by simp [sT_Uc, hr])
  obtain ⟨hsu, hmid, -⟩ := h
  refine ⟨setupRegs_frame hsu (fun r hr => hpf r (by simp [packetFixedRegs, hr])), ?_⟩
  unfold sT_mid
  split_ifs at hmid ⊢ with h1 h2
  · exact ⟨(hpf _ (by simp [packetFixedRegs])).trans hmid.1,
      (hpf _ (by simp [packetFixedRegs])).trans hmid.2.1,
      szReady_frame hmid.2.2 (fun j _ => heq _ (by simp [sT_Uc]))⟩
  · exact ⟨warmRegs_frame hmid.1 hpf, (hpf _ (by simp [packetFixedRegs])).trans hmid.2.1,
      (heq _ (by simp [sT_Uc])).trans hmid.2.2.1,
      szReady_frame hmid.2.2.2 (fun j _ => heq _ (by simp [sT_Uc]))⟩
  · exact ⟨ringRegs_frame hmid.1 hpf, (hpf _ (by simp [packetFixedRegs])).trans hmid.2.1,
      (hpf _ (by simp [packetFixedRegs])).trans hmid.2.2.1,
      (hpf _ (by simp [packetFixedRegs])).trans hmid.2.2.2.1,
      (hpf _ (by simp [packetFixedRegs])).trans hmid.2.2.2.2⟩

private theorem sT_mid_over {p : Params} {L : Launch} {g w : Nat} {v : V} {tg : Fin 7} {t : TState}
    {pc' sub' : Nat}
    {cf' : Option Bool} {acc' : List Value} {m : List (Nat × Value)}
    (h : TmaRegsAt p L g w v tg t)
    (hf : sT_Uc.all (freshFrom (m.map Prod.fst)) = true) :
    SetupRegs p L g v ⟨pc', toRegsOver m t.regs, cf', sub', acc', none⟩ ∧
      sT_mid L g w v tg ⟨pc', toRegsOver m t.regs, cf', sub', acc', none⟩ :=
  sT_mid_frame h fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp hf r hr)

private theorem sT_tw_chk : (List.finRange 7).all (fun tg =>
    let sp := twPc tg
    match s01Instr sp, s01Instr (sp + 1), s01Instr (sp + 2) with
    | some ⟨none, .mbarWait pOk rAd 0 (.reg rPr) true .cta⟩,
      some ⟨some (pB, false), .bra tgt1 true⟩, some ⟨none, .bra tgt2 true⟩ =>
      pB == pOk && tgt1 == sp + 3 && tgt2 == sp && tePc tg 0 == sp + 3 &&
      rAd == mbarAddrAt sp && rPr == mbarParAt sp && decide (sp + 3 < 1907) &&
      !sT_U.contains pOk && !startRegList.contains pOk
    | _, _, _ => false) = true := by decide +kernel

private theorem sT_tw_bar {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {tg : Fin 7} {v : V} {k : Fin 2} {t : TState}
    (hat : AtD p L g w ⟨.tw tg, v, k⟩ t) :
    ∃ a q, mbarLoc L g t (mbarAddrAt (twPc tg)) 0 = .ok (smLoc L g a 0) ∧
      readBits L g t 32 (.reg (mbarParAt (twPc tg))) = .ok (truncBits 32 q) := by
  have hsb := sbW_mod8 hp.shared.1
  have hg := hat.2.2.2.2.2.2.2
  have hm := hat.2.2.2.2.2.2.1
  fin_cases tg <;> dsimp only at hg hm ⊢
  · exact ⟨_, _, mbarLoc_mod8 hg.1 (wrapAddr32_mod8 (addi_mod8 hsb (by decide)) (by decide)),
      readBits_of_reg hg.2⟩
  · exact ⟨_, _, mbarLoc_mod8 hg.2.1 (wrapAddr32_mod8 (addi_mod8 hsb (by decide)) (by decide)),
      readBits_of_reg hg.2.2⟩
  · exact ⟨_, _, mbarLoc_mod8 hg.1 (wrapAddr32_mod8 (addi_mod8 hsb (by decide)) (by decide)),
      readBits_of_reg hg.2⟩
  · exact ⟨_, _, mbarLoc_mod8 hg.1 (wrapAddr32_mod8 (addi_mod8 hsb (by decide)) (by decide)),
      readBits_of_reg hg.2⟩
  · exact ⟨_, _, mbarLoc_mod8 hg.2 (wrapAddr32_mod8 (addi_mod8 hsb (by decide)) (by decide)),
      readBits_of_reg (by
        change t.regs (mbarParAt (twPc 4)) = _; rw [wait_par_reg_eq.2.2.1]
        exact hm.1.2.1)⟩
  · exact ⟨_, _, mbarLoc_mod8 hg (wrapAddr32_mod8 (addi_mod8 hsb (by decide)) (by decide)),
      readBits_of_reg (by
        change t.regs (mbarParAt (twPc 5)) = _; rw [wait_par_reg_eq.2.2.2.1]
        exact hm.1.2.2.1)⟩
  · exact ⟨_, _, mbarLoc_mod8 hg.2 (wrapAddr32_mod8 (addi_mod8 hsb (by decide)) (by decide)),
      readBits_of_reg (by
        change t.regs (mbarParAt (twPc 6)) = _; rw [wait_par_reg_eq.2.2.2.2.1]
        exact hm.2.1)⟩

private theorem stepAt_tw {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {tg : Fin 7} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.tw tg, v, k⟩ := by
  have hok := List.all_eq_true.mp sT_tw_chk tg (List.mem_finRange _)
  dsimp only at hok
  split at hok
  · rename_i pOk rAd rPr pB tgt1 tgt2 hmb hb1 hb2
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hpB, htgt1⟩, htgt2⟩, hte⟩, hrAd⟩, hrPr⟩, hlt⟩, hfU⟩, hfS⟩ := hok
    subst pB tgt1 tgt2
    have hck : kernel.code[(Site.tw tg).pc]? =
        some ⟨none, .mbarWait pOk rAd 0 (.reg rPr) true .cta⟩ := s01_code hmb
    refine sAt_of_post (hcode := hck) rfl rfl fun {t e u} hat hinv hf => ?_
    have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
    have hsub : t.sub = 0 := by simpa [hk0] using hat.2.2.1
    have hacc : t.acc = [] := by simpa [hk0, accOf] using hat.2.2.2.1
    obtain ⟨a, q, hml, hqp⟩ := sT_tw_bar hp hat
    rw [← hrAd] at hml; rw [← hrPr] at hqp
    obtain ⟨ok, sc', he, ho⟩ := site_mbar_wait_at hck hck hml hqp hf
    obtain rfl := Option.some.inj ho.symm
    have hlt' : twPc tg + 3 < 1907 := of_decide_eq_true hlt
    have hnU : pOk ∉ sT_U := not_mem_of_contains_false hfU
    have hnS : pOk ∉ startRegList := not_mem_of_contains_false hfS
    let t0 := PTX.next (setReg t pOk (.pred ok))
    have hfr : ∀ r ∈ sT_U, ({ PTX.next t0 with pc := twPc tg }).regs r = t.regs r :=
      fun r hr => setReg_regs_ne (fun h => hnU (h ▸ hr))
    have hfr' : ∀ r ∈ sT_U, ({ t0 with pc := twPc tg + 3 }).regs r = t.regs r :=
      fun r hr => setReg_regs_ne (fun h => hnU (h ▸ hr))
    have hfs : ∀ r ∈ startRegList, t0.regs r = t.regs r :=
      fun r hr => setReg_regs_ne (fun h => hnS (h ▸ hr))
    cases ok
    · have htbl : checkCodeTable kernel
          [(twPc tg + 1, ⟨some (pOk, false), .bra (twPc tg + 3) true⟩),
           (twPc tg + 2, ⟨none, .bra (twPc tg) true⟩)] :=
        checkCodeTable_cons (s01_code hb1) (checkCodeTable_cons (s01_code hb2)
          checkCodeTable_nil)
      have hgd : guardHolds t0 (some (pOk, false)) = .ok false := by
        simp [guardHolds, readReg, t0, next_regs, setReg_regs_eq,
          bind, Except.bind, pure, Except.pure]
      have hexec : execPath Assumptions.all L g
          [(twPc tg + 1, ⟨some (pOk, false), .bra (twPc tg + 3) true⟩),
           (twPc tg + 2, ⟨none, .bra (twPc tg) true⟩)] t0 =
          some { PTX.next t0 with pc := twPc tg } :=
        execPath_cons_guard_false (by simp [t0, PTX.next, setReg, hat.1, Site.pc]) hat.2.1
          (by simp [t0, PTX.next, setReg, hsub]) (by simp [t0, PTX.next, setReg, hacc]) hgd (by
            have h := execPath_one_bra_taken (L := L) (g := g) (pc := twPc tg + 2) (tgt := twPc tg)
              (gd := none) (u := true) (t := PTX.next t0)
              (by simp [t0, PTX.next, setReg, hat.1, Site.pc]) hat.2.1 (by omega)
              (by simp [guardHolds, pure, Except.pure])
            exact h)
      refine PostS.lands (d' := (⟨.tw tg, v, k⟩ : D)) (by simp [code, succ, he]) htbl
        ⟨_, hexec, ?_, hinv⟩
      exact ⟨by simp [Site.pc], by simp [t0, PTX.next, setReg, hat.2.1],
        by simp [t0, PTX.next, setReg, hsub, hk0], by simp [t0, PTX.next, setReg, hacc, hk0, accOf],
        startRegs_frame hat.2.2.2.2.1 (fun r hr => (hfs r hr)),
        sT_tma_frame hat.2.2.2.2.2 hfr⟩
    · have htbl : checkCodeTable kernel
          [(twPc tg + 1, ⟨some (pOk, false), .bra (twPc tg + 3) true⟩)] :=
        checkCodeTable_cons (s01_code hb1) checkCodeTable_nil
      have hgd : guardHolds t0 (some (pOk, false)) = .ok true := by
        simp [guardHolds, readReg, t0, next_regs, setReg_regs_eq,
          bind, Except.bind, pure, Except.pure]
      have hexec := execPath_one_bra_taken (L := L) (g := g) (pc := twPc tg + 1)
        (tgt := twPc tg + 3)
        (u := true) (t := t0) (by simp [t0, PTX.next, setReg, hat.1, Site.pc]) hat.2.1
        (by omega) hgd
      refine PostS.lands (d' := D.mk' (.te tg 0) v) (by simp [code, succ, he]) htbl
        ⟨_, hexec, ?_, .inl rfl⟩
      exact ⟨by simp [Site.pc, hte], by simp [t0, PTX.next, setReg, hat.2.1],
        by simp [t0, PTX.next, setReg, hsub], by simp [t0, PTX.next, setReg, hacc, accOf],
        startRegs_frame hat.2.2.2.2.1 (fun r hr => (hfs r hr)),
        sT_tma_frame hat.2.2.2.2.2 hfr', fun _ he => absurd rfl he,
        fun _ he => absurd rfl he⟩
  · contradiction

private theorem sT_next_set2 {t : TState} (hf : t.fault = none) (a b : Nat) (x y : Value) :
    PTX.next (setReg (setReg t a x) b y) =
      ⟨t.pc + 1, toRegsOver (insReg b y (insReg a x [])) t.regs, t.cf, t.sub, t.acc, none⟩ := by
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only at hf; subst hf
  have h0 : regs = toRegsOver [] regs := by funext r; rfl
  simp only [PTX.next, setReg]
  conv => lhs; rw [h0]
  rw [update_toRegsOver, update_toRegsOver]

private theorem sT_start_over {p : Params} {L : Launch} {g w : Nat} {t : TState} {pc' sub' : Nat}
    {cf' : Option Bool} {acc' : List Value} {m : List (Nat × Value)}
    (h : StartRegs p L g w t)
    (hf : startRegList.all (freshFrom (m.map Prod.fst)) = true) :
    StartRegs p L g w ⟨pc', toRegsOver m t.regs, cf', sub', acc', none⟩ :=
  startRegs_frame h fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp hf r hr)

private theorem sT_tma_over {p : Params} {L : Launch} {g w : Nat} {v : V} {tg : Fin 7} {t : TState}
    {pc' sub' : Nat}
    {cf' : Option Bool} {acc' : List Value} {m : List (Nat × Value)}
    (h : TmaRegsAt p L g w v tg t)
    (hf : sT_U.all (freshFrom (m.map Prod.fst)) = true) :
    TmaRegsAt p L g w v tg ⟨pc', toRegsOver m t.regs, cf', sub', acc', none⟩ :=
  sT_tma_frame h fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp hf r hr)

private theorem sT_mask_bits {L : Launch} {g : Nat} {t : TState} :
    readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := by
  pcc_close [readBits, truncBits, pure, Except.pure]

private theorem sT_elect_member {L : Launch} {g : Nat} :
    electMember (BitVec.ofNat 64 (2 ^ 32 - 1)).toNat (laneOf L g) := by
  have hl : laneOf L g < 32 := Nat.mod_lt _ (by decide)
  refine ⟨hl, ?_⟩
  have h : (BitVec.ofNat 64 (2 ^ 32 - 1)).toNat = 2 ^ 32 - 1 := by decide
  rw [h, Nat.testBit_two_pow_sub_one]
  simpa using hl

private theorem sT_te_chk : (List.finRange 7).all (fun tg => (List.finRange 3).all (fun e =>
    match s01Instr (tePc tg e) with
    | some ⟨none, .warp ⟨.elect, none, [some _, some _], [], some (.imm (-1))⟩⟩ => true
    | _ => false)) = true := by decide +kernel

/-- An `elect` site `te tg ei` reduces to its post-event obligation. -/
private theorem sT_te_site {p : Params} {L : Launch} {g w : Nat} {tg : Fin 7} {ei : Fin 3} {v : V}
    {k : Fin 2}
    (hpost : ∀ t inst ld, AtD p L g w ⟨.te tg ei, v, 0⟩ t →
      PostS (code p L g w) ⟨.te tg ei, v, 0⟩
        ⟨tePc tg ei, .elect (2 ^ 32 - 1) inst ld⟩
        (PTX.next (setReg (setReg t (dstRegAt (tePc tg ei)) (.bits 32 (BitVec.ofNat 64 ld)))
          (dst1RegAt (tePc tg ei)) (.pred (laneOf L g == ld))))) :
    SAt (code p L g w) ⟨.te tg ei, v, k⟩ := by
  have hok := fin2_all sT_te_chk tg ei
  split at hok
  · rename_i dL pE hc
    have hck : kernel.code[(Site.te tg ei).pc]? = some ⟨none, .warp ⟨.elect, none,
        [some dL, some pE], [], some (.imm (-1))⟩⟩ := s01_code hc
    have hdL : dstRegAt (tePc tg ei) = dL := by
      unfold dstRegAt; rw [show kernel.code[tePc tg ei]? = _ from hck]
    have hpE : dst1RegAt (tePc tg ei) = pE := by
      unfold dst1RegAt; rw [show kernel.code[tePc tg ei]? = _ from hck]; rfl
    rw [hdL, hpE] at hpost
    refine sAt_of_post (hcode := hck) rfl rfl fun {t e u} hat hinv hf => ?_
    have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
    subst hk0
    obtain ⟨inst, ld, he, hu⟩ := site_elect hck hck sT_mask_bits sT_elect_member hf
    obtain rfl := Option.some.inj hu.symm
    subst he
    exact hpost t inst ld hat
  · contradiction

private theorem sT_arrive_cont {L : Launch} {g pc base : Nat} {off : Int} {tx count : Opnd}
    {rel : Bool} {sc : MbarScope} {st : Option Nat} {t u : TState} {e : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.mbarArrive base off tx count false rel sc st)) e (some u)) :
    u = PTX.next (mbarStateDest t st) := by
  simp only [eventTmpl, tmaTmpl, widenMbarScope_tml, bind, Except.bind, pure, Except.pure,
    Bool.false_eq_true, ↓reduceIte] at hf
  repeat' split at hf
  all_goals simp_all [ofExec, Fires]

private theorem sT_cpTensor_cont {L : Launch} {g pc dreg mbar : Nat}
    {doff moff : Int} {groupTwo : Bool} {mapOp : Opnd} {cs : List Opnd}
    {hint : Option Opnd} {mode : TensorMode} {t u : TState} {e : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.cpTensor false groupTwo dreg doff mapOp cs mbar moff none mode hint)) e (some u)) :
    u = PTX.next t := by
  simp only [eventTmpl, tensorTmpl, tensorLoadCopy, bind, Except.bind, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at hf
  repeat' split at hf
  all_goals simp_all [ofExec, Fires]

private theorem sT_ta_site {p : Params} {L : Launch} {g w : Nat} {tg : Fin 7} {v : V} {k : Fin 2}
    {base st : Nat} {off : Int} {tx count : Opnd}
    (hck : kernel.code[(Site.ta tg).pc]? =
      some ⟨none, .mbarArrive base off tx count false true .cta (some st)⟩)
    (hpost : ∀ t e, AtD p L g w ⟨.ta tg, v, 0⟩ t →
      PostS (code p L g w) ⟨.ta tg, v, 0⟩ e (PTX.next (mbarStateDest t (some st)))) :
    SAt (code p L g w) ⟨.ta tg, v, k⟩ := by
  refine sAt_of_post (hcode := hck) rfl rfl fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  subst hk0
  obtain rfl := sT_arrive_cont hf
  exact hpost t e hat

private theorem sT_tc_site {p : Params} {L : Launch} {g w : Nat} {tg : Fin 7} {c : Fin 2} {v : V}
    {k : Fin 2} {dreg mbar : Nat} {doff moff : Int} {groupTwo : Bool} {mapOp : Opnd}
    {cs : List Opnd} {hint : Option Opnd} {mode : TensorMode}
    (hck : kernel.code[(Site.tc tg c).pc]? =
      some ⟨none, .cpTensor false groupTwo dreg doff mapOp cs mbar moff none mode hint⟩)
    (hpost : ∀ t e, AtD p L g w ⟨.tc tg c, v, 0⟩ t →
      PostS (code p L g w) ⟨.tc tg c, v, 0⟩ e (PTX.next t)) :
    SAt (code p L g w) ⟨.tc tg c, v, k⟩ := by
  refine sAt_of_post (hcode := hck) rfl rfl fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  subst hk0
  obtain rfl := sT_cpTensor_cont hf
  exact hpost t e hat

/-- After `ta tg` the thread resumes at `te tg 1` one instruction later. -/
private theorem sT_ta_here {p : Params} {L : Launch} {g w : Nat} {tg : Fin 7} {v : V} {st : Nat}
    {t : TState} {e : Event}
    (hat : AtD p L g w ⟨.ta tg, v, 0⟩ t) (hpc : taPc tg + 1 = tePc tg 1)
    (hst : st ∉ sT_U) (hss : st ∉ startRegList) (htg : tg.val ≠ 6) (htg3 : tg.val ≠ 3) :
    PostS (code p L g w) ⟨.ta tg, v, 0⟩ e (PTX.next (mbarStateDest t (some st))) := by
  refine PostS.here (d' := D.mk' (.te tg 1) v) (by simp [code, succ]) ?_ (.inl rfl)
  refine ⟨by simp [PTX.next, mbarStateDest, hat.1, Site.pc, hpc], hat.2.1, hat.2.2.1,
    hat.2.2.2.1, startRegs_frame hat.2.2.2.2.1 fun r hr => ?_,
    sT_tma_frame hat.2.2.2.2.2.1 (fun r hr => ?_), fun h => absurd h htg,
    fun h => absurd h htg3⟩
  · simp only [PTX.next, mbarStateDest]
    exact Function.update_of_ne (fun h => hss (by rw [← h]; exact hr)) _ _
  · simp only [PTX.next, mbarStateDest]
    exact Function.update_of_ne (fun h => hst (by rw [← h]; exact hr)) _ _

/-- After `tc tg 0` the thread resumes at `te tg 2` one instruction later. -/
private theorem sT_tc0_here {p : Params} {L : Launch} {g w : Nat} {tg : Fin 7} {v : V}
    {t : TState} {e : Event}
    (hat : AtD p L g w ⟨.tc tg 0, v, 0⟩ t) (hpc : tcPc tg 0 + 1 = tePc tg 2) :
    PostS (code p L g w) ⟨.tc tg 0, v, 0⟩ e (PTX.next t) := by
  refine PostS.here (d' := D.mk' (.te tg 2) v) (by simp [code, succ]) ?_ (.inl rfl)
  refine ⟨by simp [PTX.next, hat.1, Site.pc, hpc], hat.2.1, hat.2.2.1, hat.2.2.2.1,
    hat.2.2.2.2.1, hat.2.2.2.2.2.1, fun h _ => hat.2.2.2.2.2.2.1 h, fun h _ => ?_⟩
  obtain rfl : tg = 3 := Fin.ext h
  have h1 := (hat.2.2.2.2.2.2.2.2.1.2 (by decide) (by decide)).2.1
  simpa [PTX.next] using h1

private theorem sT_rW : dstRegAt 913 = 7174 ∧ dstRegAt 675 = 7177 ∧ dstRegAt 916 = 7178 ∧
    dstRegAt 371 = 7179 ∧ dstRegAt 374 = 7180 ∧ dstRegAt 907 = 1116 ∧ dstRegAt 912 = 1117 ∧
    dstRegAt 906 = 7 ∧ dstRegAt 538 = 123 ∧ dstRegAt 926 = 1119 ∧ dstRegAt 1140 = 1139 ∧
    dstRegAt 1142 = 2064 ∧ dstRegAt 1354 = 7181 ∧ dstRegAt 1204 = 1141 := by
  decide +kernel

set_option hygiene false in
local macro "sT_fr" : tactic =>
  `(tactic| (simp only [List.map_cons, List.map_nil]; decide +kernel))

set_option hygiene false in
local macro "sT_te_pre" tg:term "," ei:term "," pcv:num "," dl:num "," pe:num : tactic =>
  `(tactic| (
    refine sT_te_site fun t inst ld hat => ?_
    rw [show dstRegAt (tePc $tg $ei) = $dl by decide +kernel,
      show dst1RegAt (tePc $tg $ei) = $pe by decide +kernel]
    obtain ⟨hpc, hft, hsub, hacc, hst, htma, h6, h3⟩ := hat
    rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
    replace hpc : pc = $pcv := hpc
    replace hsub : sub = 0 := hsub
    replace hacc : acc = [] := hacc
    simp only at hft; subst hpc hsub hacc hft
    have hS := hst
    simp only [StartRegs, rStart_eq] at hS
    have hT := htma.1
    simp only [SetupRegs, rSetup_eq] at hT
    have hM := htma.2.1
    simp (config := { decide := true }) only [sT_rW, WarmRegs, RingRegs, ↓reduceIte] at hM
    rw [sT_next_set2 rfl]))

set_option hygiene false in
local macro "sT_br" d:term "," ht:term "," "[" ps:Lean.Parser.Tactic.simpLemma,* "]" :
    tactic =>
  `(tactic| (
    first
      | have hlb : (laneOf L g == ld) = true := by simpa using hl
      | have hlb : (laneOf L g == ld) = false := by simpa using hl
    refine PostS.lands (d' := $d)
      (by simp [code, succ, hl, teElected, teNext, groupEnd]) $ht ?_
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · dsimp only [$ps,*, List.append]
      pcc_loader [hlb, hS, hT, hM]))

set_option hygiene false in
local macro "sT_h6" : tactic =>
  `(tactic| first
    | exact fun h => absurd h (by decide)
    | exact fun _ _ => (toRegsOver_of_fresh (by sT_fr)).trans (h6 rfl (by decide))
    | exact fun _ => (toRegsOver_of_fresh (by sT_fr)).trans (h6 rfl (by decide))
    | exact fun _ _ => by
        rw [show dstRegAt 1369 = 1143 by decide +kernel]
        simp only [toRegsOver, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, shl, r32, i32,
          ge_iff_le, warmRounds])

set_option hygiene false in
local macro "sT_h3" : tactic =>
  `(tactic| first
    | exact fun h => absurd h (by decide)
    | exact fun _ h => absurd rfl h
    | exact fun _ _ => (toRegsOver_of_fresh (by sT_fr)).trans (h3 rfl (by decide))
    | exact fun _ _ => by
        rw [show cpTensorCoordAt (tcPc 3 0) 1 = 1115 by decide +kernel]
        first
          | rfl
          | (simp only [toRegsOver_cons, toRegsOver_nil, Nat.reduceBEq, Bool.false_eq_true,
              ↓reduceIte, Option.some.injEq]
             rfl))

set_option hygiene false in
local macro "sT_fin" : tactic =>
  `(tactic| (
    refine ⟨rfl, rfl, rfl, rfl, sT_start_over hst (by sT_fr), sT_tma_over htma (by sT_fr), ?_, ?_⟩
    · sT_h6
    · sT_h3))

set_option hygiene false in
/-- The landing at a Bias group's copy: the map and the box coordinate registers. -/
local macro "sT_fin_c" pc:term "," r:num "," c0:num "," c1:num : tactic =>
  `(tactic| (
    refine ⟨rfl, rfl, rfl, rfl, sT_start_over hst (by sT_fr), sT_tma_over htma (by sT_fr), ?_, ?_,
      ⟨fun h => absurd h (by decide), fun _ _ => ⟨?_, ?_, ?_⟩⟩, ?_⟩
    · sT_h6
    · rw [show cpTensorMapAt $pc = $r by decide +kernel]
      rfl
    · rw [show cpTensorCoordAt $pc 0 = $c0 by decide +kernel]
      first
        | rfl
        | (simp only [toRegsOver_cons, toRegsOver_nil, Nat.reduceBEq, Bool.false_eq_true,
            ↓reduceIte, Option.some.injEq]
           rfl)
    · rw [show cpTensorCoordAt $pc 1 = $c1 by decide +kernel]
      simp (config := { decide := true }) only [↓reduceIte]
      first
        | exact (toRegsOver_of_fresh (by sT_fr)).trans hT.1
        | exact (toRegsOver_of_fresh (by sT_fr)).trans (h3 rfl (by decide))
        | rfl
        | (simp only [toRegsOver_cons, toRegsOver_nil, Nat.reduceBEq, Bool.false_eq_true,
            ↓reduceIte, Option.some.injEq]
           rfl)
    · rw [show cpTensorCoordAt $pc 2 = 7169 by decide +kernel]
      exact (toRegsOver_of_fresh (by sT_fr)).trans hT.2.2.1
    · rw [show cpTensorPolAt $pc = $r + 1 by decide +kernel]
      rfl))

set_option hygiene false in
/-- `sT_fin_c` for the Q groups: the map and the box coordinate registers. -/
local macro "sT_fin_q" pc:term "," r:num "," c0:num "," c1:num : tactic =>
  `(tactic| (
    refine ⟨rfl, rfl, rfl, rfl, sT_start_over hst (by sT_fr), sT_tma_over htma (by sT_fr), ?_, ?_,
      ⟨fun _ => ⟨?_, ?_, ?_⟩,
        fun h0 h2 => by first | exact absurd rfl h0 | exact absurd rfl h2⟩, ?_⟩
    · sT_h6
    · rw [show cpTensorMapAt $pc = $r by decide +kernel]
      rfl
    · rw [show cpTensorCoordAt $pc 0 = $c0 by decide +kernel]
      rfl
    · rw [show cpTensorCoordAt $pc 1 = $c1 by decide +kernel]
      first
        | rfl
        | exact (toRegsOver_of_fresh (by sT_fr)).trans hT.1
        | (simp only [toRegsOver_cons, toRegsOver_nil, Nat.reduceBEq, Bool.false_eq_true,
            ↓reduceIte, Option.some.injEq]
           rfl)
    · rw [show cpTensorCoordAt $pc 2 = 7169 by decide +kernel]
      exact (toRegsOver_of_fresh (by sT_fr)).trans hT.2.2.1
    · rw [show cpTensorPolAt $pc = $r + 1 by decide +kernel]
      rfl))

set_option hygiene false in
local macro "sT_fin_x" lhs:term "," r:num : tactic =>
  `(tactic| (
    refine ⟨rfl, rfl, rfl, rfl, sT_start_over hst (by sT_fr), sT_tma_over htma (by sT_fr), ?_⟩
    rw [show $lhs = $r by decide +kernel]
    rfl))

set_option hygiene false in
local macro "sT_fin_sw" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    refine ⟨rfl, rfl, rfl, rfl, sT_start_over hst (by sT_fr),
      (sT_mid_over htma (by sT_fr)).1, (sT_mid_over htma (by sT_fr)).2, ?_⟩
    simp only [$ts,*]
    try and_intros
    all_goals rfl))


set_option hygiene false in
local macro "sT_plain_pre" pcv:num : tactic =>
  `(tactic| (
    obtain ⟨hpc, hft, hsub, hacc, hst, htma, -⟩ := hat
    rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
    replace hpc : pc = $pcv := hpc
    replace hsub : sub = 0 := hsub
    replace hacc : acc = [] := hacc
    simp only at hft; subst hpc hsub hacc hft
    have hS := hst
    simp only [StartRegs, rStart_eq] at hS
    have hT := htma.1
    simp only [SetupRegs, rSetup_eq] at hT
    have hM := htma.2.1
    simp (config := { decide := true }) only [sT_rW, WarmRegs, RingRegs, ↓reduceIte] at hM
    rw [show PTX.next (⟨$pcv, regs, cf, 0, [], none⟩ : TState) =
      ⟨$pcv + 1, toRegsOver [] regs, cf, 0, [], none⟩ from rfl]))

set_option hygiene false in
local macro "sT_br0" d:term "," ht:term "," "[" ps:Lean.Parser.Tactic.simpLemma,* "]" :
    tactic =>
  `(tactic| (
    refine PostS.lands (d' := $d) (by simp [code, succ, groupEnd]) $ht ?_
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · dsimp only [$ps,*, List.append]
      pcc_loader [hS, hT, hM]))
private theorem sT_te00 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.te 0 0, v, k⟩ := by
  sT_te_pre 0, 0, 682, 1891, 140
  by_cases hl : laneOf L g = ld
  · sT_br D.mk' (.ta 0) v,
      (Step.checkCodeTable_append Paths1.path_entry_141_ok
        Paths1.path_entry_142_ok),
      [Paths1.path_entry_141, Paths1.path_entry_142]
    sT_fin_x mbarTxAt (taPc 0), 1892
  · sT_br D.mk' (.te 0 1) v,
      Paths1.path_entry_141_ok,
      [Paths1.path_entry_141]
    sT_fin

private theorem sT_te01 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.te 0 1, v, k⟩ := by
  sT_te_pre 0, 1, 687, 1893, 142
  by_cases hl : laneOf L g = ld
  · sT_br D.mk' (.tc 0 0) v,
      (Step.checkCodeTable_append Paths1.path_entry_143_ok
        Paths1.path_entry_144_ok),
      [Paths1.path_entry_143, Paths1.path_entry_144]
    sT_fin_q (tcPc 0 0), 7580, 1894, 1087
  · sT_br D.mk' (.te 0 2) v,
      Paths1.path_entry_143_ok,
      [Paths1.path_entry_143]
    sT_fin

private theorem sT_te02 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.te 0 2, v, k⟩ := by
  sT_te_pre 0, 2, 694, 1895, 144
  by_cases hl : laneOf L g = ld
  · sT_br D.mk' (.tc 0 1) v,
      (Step.checkCodeTable_append Paths1.path_entry_145_ok
        Paths1.path_entry_146_ok),
      [Paths1.path_entry_145, Paths1.path_entry_146]
    sT_fin_q (tcPc 0 1), 7582, 1896, 1087
  · sT_br D.mk' (.tw 1) v,
      (Step.checkCodeTable_append Paths1.path_entry_145_ok
        Paths1.path_entry_147_ok),
      [Paths1.path_entry_145, Paths1.path_entry_147]
    sT_fin_sw [show cpTensorBarAt (tcPc 1 0) = 1114 by decide +kernel,
      show mbarAddrAt (twPc 1) = 1897 by decide +kernel,
      show mbarParAt (twPc 1) = 1898 by decide +kernel]

private theorem sT_te10 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.te 1 0, v, k⟩ := by
  sT_te_pre 1, 0, 707, 1899, 146
  by_cases hl : laneOf L g = ld
  · sT_br D.mk' (.ta 1) v,
      (Step.checkCodeTable_append Paths1.path_entry_150_ok
        Paths1.path_entry_151_ok),
      [Paths1.path_entry_150, Paths1.path_entry_151]
    sT_fin_x mbarTxAt (taPc 1), 1900
  · sT_br D.mk' (.te 1 1) v,
      Paths1.path_entry_150_ok,
      [Paths1.path_entry_150]
    sT_fin

private theorem sT_te11 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.te 1 1, v, k⟩ := by
  sT_te_pre 1, 1, 712, 1901, 148
  by_cases hl : laneOf L g = ld
  · sT_br D.mk' (.tc 1 0) v,
      (Step.checkCodeTable_append Paths1.path_entry_152_ok
        Paths1.path_entry_153_ok),
      [Paths1.path_entry_152, Paths1.path_entry_153]
    sT_fin_c (tcPc 1 0), 7585, 1903, 1087
  · sT_br D.mk' (.te 1 2) v,
      Paths1.path_entry_152_ok,
      [Paths1.path_entry_152]
    sT_fin

private theorem sT_te12 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.te 1 2, v, k⟩ := by
  sT_te_pre 1, 2, 720, 1904, 150
  by_cases hl : laneOf L g = ld
  · sT_br D.mk' (.tc 1 1) v,
      (Step.checkCodeTable_append Paths1.path_entry_154_ok
        Paths1.path_entry_155_ok),
      [Paths1.path_entry_154, Paths1.path_entry_155]
    sT_fin_c (tcPc 1 1), 7587, 1906, 1087
  · sT_br D.mk' (.tw 2) v,
      (Step.checkCodeTable_append Paths1.path_entry_154_ok
        Paths1.path_entry_156_ok),
      [Paths1.path_entry_154, Paths1.path_entry_156]
    sT_fin_sw [show mbarAddrAt (twPc 2) = 1907 by decide +kernel,
      show mbarParAt (twPc 2) = 1908 by decide +kernel]

private theorem sT_te20 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.te 2 0, v, k⟩ := by
  sT_te_pre 2, 0, 733, 1909, 152
  by_cases hl : laneOf L g = ld
  · sT_br D.mk' (.ta 2) v,
      (Step.checkCodeTable_append Paths1.path_entry_159_ok
        Paths1.path_entry_160_ok),
      [Paths1.path_entry_159, Paths1.path_entry_160]
    sT_fin_x mbarTxAt (taPc 2), 1910
  · sT_br D.mk' (.te 2 1) v,
      Paths1.path_entry_159_ok,
      [Paths1.path_entry_159]
    sT_fin

private theorem sT_te21 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.te 2 1, v, k⟩ := by
  sT_te_pre 2, 1, 738, 1911, 154
  by_cases hl : laneOf L g = ld
  · sT_br D.mk' (.tc 2 0) v,
      (Step.checkCodeTable_append Paths1.path_entry_161_ok
        Paths1.path_entry_162_ok),
      [Paths1.path_entry_161, Paths1.path_entry_162]
    sT_fin_q (tcPc 2 0), 7590, 1913, 1912
  · sT_br D.mk' (.te 2 2) v,
      Paths1.path_entry_161_ok,
      [Paths1.path_entry_161]
    sT_fin

private theorem sT_te22 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.te 2 2, v, k⟩ := by
  sT_te_pre 2, 2, 746, 1914, 156
  by_cases hl : laneOf L g = ld
  · sT_br D.mk' (.tc 2 1) v,
      (Step.checkCodeTable_append Paths1.path_entry_163_ok
        Paths1.path_entry_164_ok),
      [Paths1.path_entry_163, Paths1.path_entry_164]
    sT_fin_q (tcPc 2 1), 7592, 1916, 1915
  · sT_br D.mk' (.tw 3) v,
      (Step.checkCodeTable_append Paths1.path_entry_163_ok
        Paths1.path_entry_165_ok),
      [Paths1.path_entry_163, Paths1.path_entry_165]
    sT_fin_sw [show mbarAddrAt (twPc 3) = 1917 by decide +kernel,
      show mbarParAt (twPc 3) = 1918 by decide +kernel]

private theorem sT_te30 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.te 3 0, v, k⟩ := by
  sT_te_pre 3, 0, 759, 1919, 158
  by_cases hl : laneOf L g = ld
  · sT_br D.mk' (.ta 3) v,
      (Step.checkCodeTable_append Paths1.path_entry_168_ok
        Paths1.path_entry_169_ok),
      [Paths1.path_entry_168, Paths1.path_entry_169]
    sT_fin_x mbarTxAt (taPc 3), 1920
  · sT_br D.mk' (.te 3 1) v,
      (Step.checkCodeTable_append Paths1.path_entry_168_ok
        Paths1.path_entry_170_ok),
      [Paths1.path_entry_168, Paths1.path_entry_170]
    sT_fin

private theorem sT_te31 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.te 3 1, v, k⟩ := by
  sT_te_pre 3, 1, 765, 1921, 160
  by_cases hl : laneOf L g = ld
  · sT_br D.mk' (.tc 3 0) v,
      (Step.checkCodeTable_append Paths1.path_entry_171_ok
        Paths1.path_entry_172_ok),
      [Paths1.path_entry_171, Paths1.path_entry_172]
    sT_fin_c (tcPc 3 0), 7595, 1922, 1115
  · sT_br D.mk' (.te 3 2) v,
      Paths1.path_entry_171_ok,
      [Paths1.path_entry_171]
    sT_fin

private theorem sT_te40 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.te 4 0, v, k⟩ := by
  sT_te_pre 4, 0, 1149, 2040, 186
  by_cases hl : laneOf L g = ld
  · sT_br D.mk' (.ta 4) v,
      (Step.checkCodeTable_append Paths1.path_entry_252_ok
        Paths1.path_entry_253_ok),
      [Paths1.path_entry_252, Paths1.path_entry_253]
    sT_fin_x mbarTxAt (taPc 4), 2041
  · sT_br D.mk' (.te 4 1) v,
      Paths1.path_entry_252_ok,
      [Paths1.path_entry_252]
    sT_fin

private theorem sT_te41 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.te 4 1, v, k⟩ := by
  sT_te_pre 4, 1, 1154, 2042, 188
  by_cases hl : laneOf L g = ld
  · sT_br D.mk' (.tc 4 0) v,
      (Step.checkCodeTable_append Paths1.path_entry_254_ok
        Paths1.path_entry_255_ok),
      [Paths1.path_entry_254, Paths1.path_entry_255]
    sT_fin_c (tcPc 4 0), 7699, 2046, 1087
  · sT_br D.mk' (.te 4 2) v,
      Paths1.path_entry_254_ok,
      [Paths1.path_entry_254]
    sT_fin

private theorem sT_te42 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.te 4 2, v, k⟩ := by
  sT_te_pre 4, 2, 1164, 2047, 190
  by_cases hl : laneOf L g = ld
  · sT_br D.mk' (.tc 4 1) v,
      (Step.checkCodeTable_append Paths1.path_entry_256_ok
        Paths1.path_entry_257_ok),
      [Paths1.path_entry_256, Paths1.path_entry_257]
    sT_fin_c (tcPc 4 1), 7701, 2051, 1087
  · sT_br D.mk' (.tw 5) v,
      (Step.checkCodeTable_append Paths1.path_entry_256_ok
        Paths1.path_entry_258_ok),
      [Paths1.path_entry_256, Paths1.path_entry_258]
    sT_fin_sw [show mbarAddrAt (twPc 5) = 2052 by decide +kernel]

private theorem sT_te50 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.te 5 0, v, k⟩ := by
  sT_te_pre 5, 0, 1178, 2053, 192
  by_cases hl : laneOf L g = ld
  · sT_br D.mk' (.ta 5) v,
      (Step.checkCodeTable_append Paths1.path_entry_261_ok
        Paths1.path_entry_262_ok),
      [Paths1.path_entry_261, Paths1.path_entry_262]
    sT_fin_x mbarTxAt (taPc 5), 2054
  · sT_br D.mk' (.te 5 1) v,
      Paths1.path_entry_261_ok,
      [Paths1.path_entry_261]
    sT_fin

private theorem sT_te51 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.te 5 1, v, k⟩ := by
  sT_te_pre 5, 1, 1183, 2055, 194
  by_cases hl : laneOf L g = ld
  · sT_br D.mk' (.tc 5 0) v,
      (Step.checkCodeTable_append Paths1.path_entry_263_ok
        Paths1.path_entry_264_ok),
      [Paths1.path_entry_263, Paths1.path_entry_264]
    sT_fin_c (tcPc 5 0), 7704, 2057, 2058
  · sT_br D.mk' (.te 5 2) v,
      Paths1.path_entry_263_ok,
      [Paths1.path_entry_263]
    sT_fin

private theorem sT_te60 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.te 6 0, v, k⟩ := by
  sT_te_pre 6, 0, 1364, 2122, 203
  by_cases hl : laneOf L g = ld
  · sT_br D.mk' (.ta 6) v,
      (Step.checkCodeTable_append Paths1.path_entry_298_ok
        Paths1.path_entry_299_ok),
      [Paths1.path_entry_298, Paths1.path_entry_299]
    sT_fin_x mbarTxAt (taPc 6), 2123
  · sT_br D.mk' (.te 6 1) v,
      (Step.checkCodeTable_append Paths1.path_entry_298_ok
        Paths1.path_entry_300_ok),
      [Paths1.path_entry_298, Paths1.path_entry_300]
    sT_fin

private theorem sT_ta0 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.ta 0, v, k⟩ :=
  sT_ta_site Shard1.code_mbarArrive_0 fun _ _ hat =>
    sT_ta_here hat (by decide) (by decide +kernel) (by decide +kernel) (by decide)
      (by decide)

private theorem sT_tc00 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.tc 0 0, v, k⟩ :=
  sT_tc_site Shard1.code_bulkCopy_34 fun _ _ hat => sT_tc0_here hat (by decide)

private theorem sT_tc01 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.tc 0 1, v, k⟩ := by
  refine sT_tc_site Shard1.code_bulkCopy_35 fun t e hat => ?_
  sT_plain_pre 700
  sT_br0 D.mk' (.tw 1) v,
      Paths1.path_entry_147_ok,
      [Paths1.path_entry_147]
  sT_fin_sw [show cpTensorBarAt (tcPc 1 0) = 1114 by decide +kernel,
      show mbarAddrAt (twPc 1) = 1897 by decide +kernel,
      show mbarParAt (twPc 1) = 1898 by decide +kernel]

private theorem sT_ta1 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.ta 1, v, k⟩ :=
  sT_ta_site Shard1.code_mbarArrive_1 fun _ _ hat =>
    sT_ta_here hat (by decide) (by decide +kernel) (by decide +kernel) (by decide)
      (by decide)

private theorem sT_tc10 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.tc 1 0, v, k⟩ :=
  sT_tc_site Shard1.code_bulkCopy_36 fun _ _ hat => sT_tc0_here hat (by decide)

private theorem sT_tc11 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.tc 1 1, v, k⟩ := by
  refine sT_tc_site Shard1.code_bulkCopy_37 fun t e hat => ?_
  sT_plain_pre 727
  sT_br0 D.mk' (.tw 2) v,
      Paths1.path_entry_156_ok,
      [Paths1.path_entry_156]
  sT_fin_sw [show mbarAddrAt (twPc 2) = 1907 by decide +kernel,
      show mbarParAt (twPc 2) = 1908 by decide +kernel]

private theorem sT_ta2 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.ta 2, v, k⟩ :=
  sT_ta_site Shard1.code_mbarArrive_2 fun _ _ hat =>
    sT_ta_here hat (by decide) (by decide +kernel) (by decide +kernel) (by decide)
      (by decide)

private theorem sT_tc20 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.tc 2 0, v, k⟩ :=
  sT_tc_site Shard1.code_bulkCopy_38 fun _ _ hat => sT_tc0_here hat (by decide)

private theorem sT_tc21 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.tc 2 1, v, k⟩ := by
  refine sT_tc_site Shard1.code_bulkCopy_39 fun t e hat => ?_
  sT_plain_pre 753
  sT_br0 D.mk' (.tw 3) v,
      Paths1.path_entry_165_ok,
      [Paths1.path_entry_165]
  sT_fin_sw [show mbarAddrAt (twPc 3) = 1917 by decide +kernel,
      show mbarParAt (twPc 3) = 1918 by decide +kernel]

private theorem sT_tc30 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.tc 3 0, v, k⟩ :=
  sT_tc_site Shard1.code_bulkCopy_40 fun _ _ hat => sT_tc0_here hat (by decide)

private theorem sT_ta4 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.ta 4, v, k⟩ :=
  sT_ta_site Shard1.code_mbarArrive_4 fun _ _ hat =>
    sT_ta_here hat (by decide) (by decide +kernel) (by decide +kernel) (by decide)
      (by decide)

private theorem sT_tc40 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.tc 4 0, v, k⟩ :=
  sT_tc_site Shard1.code_bulkCopy_110 fun _ _ hat => sT_tc0_here hat (by decide)

private theorem sT_tc41 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.tc 4 1, v, k⟩ := by
  refine sT_tc_site Shard1.code_bulkCopy_111 fun t e hat => ?_
  sT_plain_pre 1173
  sT_br0 D.mk' (.tw 5) v,
      Paths1.path_entry_258_ok,
      [Paths1.path_entry_258]
  sT_fin_sw [show mbarAddrAt (twPc 5) = 2052 by decide +kernel]

private theorem sT_ta5 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.ta 5, v, k⟩ :=
  sT_ta_site Shard1.code_mbarArrive_5 fun _ _ hat =>
    sT_ta_here hat (by decide) (by decide +kernel) (by decide +kernel) (by decide)
      (by decide)

private theorem sT_tc50 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.tc 5 0, v, k⟩ :=
  sT_tc_site Shard1.code_bulkCopy_112 fun _ _ hat => sT_tc0_here hat (by decide)

private theorem sT_tc60 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.tc 6 0, v, k⟩ :=
  sT_tc_site Shard1.code_bulkCopy_148 fun _ _ hat => sT_tc0_here hat (by decide)


private theorem sT_te61 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.te 6 1, v, k⟩ := by
  sT_te_pre 6, 1, 1370, 2124, 205
  have h1143 := h6 rfl (by decide)
  rw [show dstRegAt 1369 = 1143 by decide +kernel] at h1143
  dsimp only at h1143
  replace hM := And.intro h1143 hM
  by_cases hl : laneOf L g = ld
  · sT_br D.mk' (.tc 6 0) v,
      (Step.checkCodeTable_append Paths1.path_entry_301_ok
        Paths1.path_entry_302_ok),
      [Paths1.path_entry_301, Paths1.path_entry_302]
    sT_fin_c (tcPc 6 0), 7754, 2125, 1087
  · sT_br D.mk' (.te 6 2) v,
      Paths1.path_entry_301_ok,
      [Paths1.path_entry_301]
    sT_fin

/-! #### Group-end and `ta`-with-path sites -/

/-- `TmaRegsAt` survives a `mbarStateDest` reset of a register outside `sT_U`. -/
private theorem sT_tma_upd {p : Params} {L : Launch} {g w : Nat} {v : V} {tg : Fin 7} {pc : Nat}
    {regs : Nat → Option Value} {cf : Option Bool} {st : Nat} (hst : st ∉ sT_U)
    (h : TmaRegsAt p L g w v tg ⟨pc, regs, cf, 0, [], none⟩) :
    TmaRegsAt p L g w v tg ⟨pc, Function.update regs st none, cf, 0, [], none⟩ :=
  sT_tma_frame h fun r hr => Function.update_of_ne (fun h => hst (by rw [← h]; exact hr)) _ _

private theorem sT_start_upd {p : Params} {L : Launch} {g w : Nat} {pc : Nat}
    {regs : Nat → Option Value} {cf : Option Bool} {st : Nat} (hst : st ∉ startRegList)
    (h : StartRegs p L g w ⟨pc, regs, cf, 0, [], none⟩) :
    StartRegs p L g w ⟨pc, Function.update regs st none, cf, 0, [], none⟩ :=
  startRegs_frame h fun r hr => Function.update_of_ne (fun h => hst (by rw [← h]; exact hr)) _ _

set_option hygiene false in
local macro "sT_ta_pre" pcv:num "," st:num : tactic =>
  `(tactic| (
    obtain ⟨hpc, hft, hsub, hacc, hst0, htma0, -⟩ := hat
    rcases t with ⟨pc, regs0, cf, sub, acc, fault⟩
    replace hpc : pc = $pcv := hpc
    replace hsub : sub = 0 := hsub
    replace hacc : acc = [] := hacc
    simp only at hft; subst hpc hsub hacc hft
    have hst := sT_start_upd (st := $st) (by decide +kernel) hst0
    have htma := sT_tma_upd (st := $st) (by decide +kernel) htma0
    simp only [PTX.next, mbarStateDest]
    generalize Function.update regs0 $st none = regs at hst htma
    have hS := hst
    simp only [StartRegs, rStart_eq] at hS
    have hT := htma.1
    simp only [SetupRegs, rSetup_eq] at hT
    have hM := htma.2.1
    simp (config := { decide := true }) only [sT_rW, WarmRegs, RingRegs, ↓reduceIte] at hM
    rw [show (⟨$pcv + 1, regs, cf, 0, [], none⟩ : TState) =
      ⟨$pcv + 1, toRegsOver [] regs, cf, 0, [], none⟩ from rfl]))

private theorem sT_ta3 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.ta 3, v, k⟩ := by
  refine sT_ta_site Shard1.code_mbarArrive_3 fun t e hat => ?_
  sT_ta_pre 763, 7594
  sT_br0 D.mk' (.te 3 1) v, Paths1.path_entry_170_ok, [Paths1.path_entry_170]
  sT_fin

private theorem sT_ta6 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.ta 6, v, k⟩ := by
  refine sT_ta_site Shard1.code_mbarArrive_6 fun t e hat => ?_
  sT_ta_pre 1368, 7753
  sT_br0 D.mk' (.te 6 1) v, Paths1.path_entry_300_ok, [Paths1.path_entry_300]
  sT_fin

/-- Registers of `sT_Uc` other than the TMA parity words `7177`/`7178` and the slot base `1141`. -/
private def sT_Ucx : List Nat := sT_Uc.filter (fun r => r != 7177 && r != 7178 && r != 1141)

private theorem sT_ucx_frame {m : List (Nat × Value)} {regs : Nat → Option Value} {r : Nat}
    (hf : sT_Ucx.all (freshFrom (m.map Prod.fst)) = true) (hr : r ∈ sT_Uc) (h1 : r ≠ 7177)
    (h2 : r ≠ 7178) (h3 : r ≠ 1141) : toRegsOver m regs r = regs r :=
  toRegsOver_of_fresh
    (List.all_eq_true.mp hf r (List.mem_filter.mpr ⟨hr, by simp [h1, h2, h3]⟩))

private theorem sT_setup_ucx {p : Params} {L : Launch} {g : Nat} {v : V} {pc pc' : Nat}
    {regs : Nat → Option Value} {cf : Option Bool} {m : List (Nat × Value)}
    (h : SetupRegs p L g v ⟨pc, regs, cf, 0, [], none⟩)
    (hf : sT_Ucx.all (freshFrom (m.map Prod.fst)) = true) :
    SetupRegs p L g v ⟨pc', toRegsOver m regs, cf, 0, [], none⟩ :=
  setupRegs_frame h fun r hr => sT_ucx_frame hf (by simp [sT_Uc, packetFixedRegs, hr])
    (by rintro rfl; simp [setupRegList] at hr) (by rintro rfl; simp [setupRegList] at hr)
    (by rintro rfl; simp [setupRegList] at hr)

/-- Closing `slot .prime true` after TMA group 3. -/
private theorem sT_slotP1 {p : Params} {L : Launch} {g w : Nat} {v : V} {b : BitVec 64}
    {pc pc' : Nat}
    {regs : Nat → Option Value} {cf : Option Bool} {m : List (Nat × Value)}
    (h : TmaRegsAt p L g w v 3 ⟨pc, regs, cf, 0, [], none⟩)
    (hf : sT_Ucx.all (freshFrom (m.map Prod.fst)) = true)
    (hb : toRegsOver m regs 7177 = some (w32 b))
    (ha : toRegsOver m regs 1925 = some (w32 (addi (sbW L) 64)))
    (hq : toRegsOver m regs 1926 = some (w32 (i32 1))) :
    SiteRegs p L g w (D.mk' (.slot .prime true) { v with bq0 := b })
      ⟨pc', toRegsOver m regs, cf, 0, [], none⟩ := by
  obtain ⟨hsu, hmid, -⟩ := h
  simp only [show (3 : Fin 7).val < 4 by decide, ↓reduceIte] at hmid
  refine ⟨sT_setup_ucx hsu hf, szReady_frame hmid.2.2 fun j _ =>
      sT_ucx_frame hf (by simp [sT_Uc]) ?_ ?_ ?_,
    (sT_ucx_frame hf (by simp [sT_Uc, packetFixedRegs]) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)).trans hmid.1, ?_, ?_, ?_⟩
  · revert j; decide +kernel
  · revert j; decide +kernel
  · revert j; decide +kernel
  · rw [show dstRegAt 675 = 7177 by decide +kernel]; exact hb
  · rw [show mbarAddrAt (slotPc 1) = 1925 by decide +kernel]; exact ha
  · rw [show mbarParAt (slotPc 1) = 1926 by decide +kernel]; exact hq

/-- Closing `slot .warm true` after TMA group 5. -/
private theorem sT_slotW1 {p : Params} {L : Launch} {g w : Nat} {v : V} {b0 b1 : BitVec 64}
    {pc pc' : Nat} {regs : Nat → Option Value} {cf : Option Bool} {m : List (Nat × Value)}
    (h : TmaRegsAt p L g w v 5 ⟨pc, regs, cf, 0, [], none⟩)
    (hf : sT_Ucx.all (freshFrom (m.map Prod.fst)) = true)
    (hb0 : toRegsOver m regs 7177 = some (w32 b0))
    (hb1 : toRegsOver m regs 7178 = some (w32 b1))
    (hs : toRegsOver m regs 1141 = some (w32 (add32 (sbW L) (shl (nslot v.slot) 3))))
    (ha : toRegsOver m regs 2063 =
      some (w32 (addi (add32 (sbW L) (shl (nslot v.slot) 3)) 56))) :
    SiteRegs p L g w (D.mk' (.slot .warm true) { v with bq0 := b0, bq1 := b1 })
      ⟨pc', toRegsOver m regs, cf, 0, [], none⟩ := by
  obtain ⟨hsu, hmid, -⟩ := h
  simp only [show ¬ (5 : Fin 7).val < 4 by decide, show (5 : Fin 7).val < 6 by decide,
    ↓reduceIte] at hmid
  obtain ⟨⟨h913, -, -, ⟨hsl, hpa⟩, h907, h912, h906, h538, h926⟩, h1140, h1142, hsz⟩ := hmid
  have hx : ∀ r, r ∈ packetFixedRegs → r ≠ 7177 → r ≠ 7178 → r ≠ 1141 →
      toRegsOver m regs r = regs r :=
    fun r hr h1 h2 h3 => sT_ucx_frame hf (by simp [sT_Uc, hr]) h1 h2 h3
  refine ⟨sT_setup_ucx hsu hf,
    ⟨(hx _ (by simp [packetFixedRegs]) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)).trans h913,
      by rw [show dstRegAt 675 = 7177 by decide +kernel]; exact hb0,
      by rw [show dstRegAt 916 = 7178 by decide +kernel]; exact hb1,
      ⟨(hx _ (by simp [packetFixedRegs]) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)).trans hsl,
        (hx _ (by simp [packetFixedRegs]) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)).trans hpa⟩,
      (hx _ (by simp [packetFixedRegs]) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)).trans h907,
      (hx _ (by simp [packetFixedRegs]) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)).trans h912,
      (hx _ (by simp [packetFixedRegs]) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)).trans h906,
      (hx _ (by simp [packetFixedRegs]) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)).trans h538,
      (hx _ (by simp [packetFixedRegs]) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)).trans h926⟩,
    szReady_frame hsz fun j _ => sT_ucx_frame hf (by simp [sT_Uc]) ?_ ?_ ?_,
    (hx _ (by simp [packetFixedRegs]) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)).trans h1140,
    by rw [show dstRegAt 1204 = 1141 by decide +kernel]; exact hs,
    by rw [show mbarAddrAt (slotPc 3) = 2063 by decide +kernel]; exact ha,
    by rw [show mbarParAt (slotPc 3) = dstRegAt 1142 by decide +kernel]
       exact (sT_ucx_frame hf (by simp [sT_Uc]) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)).trans h1142⟩
  · revert j; decide +kernel
  · revert j; decide +kernel
  · revert j; decide +kernel

private def sT_Ux : List Nat := sT_U.filter (fun r => r != 7177 && r != 7178)

/-- `TmaRegsAt` for group 3 after the group-end reset of the TMA parity word `bq0`. -/
private theorem sT_tma3_bq {p : Params} {L : Launch} {g w : Nat} {v : V} {b : BitVec 64}
    {pc pc' : Nat}
    {regs : Nat → Option Value} {cf : Option Bool} {m : List (Nat × Value)}
    (h : TmaRegsAt p L g w v 3 ⟨pc, regs, cf, 0, [], none⟩)
    (hf : sT_Ux.all (freshFrom (m.map Prod.fst)) = true)
    (hb : toRegsOver m regs 7177 = some (w32 b)) :
    TmaRegsAt p L g w { v with bq0 := b } 3 ⟨pc', toRegsOver m regs, cf, 0, [], none⟩ := by
  have hx : ∀ r, r ∈ sT_U → r ≠ 7177 → r ≠ 7178 → toRegsOver m regs r = regs r :=
    fun r hr h1 h2 =>
      toRegsOver_of_fresh (List.all_eq_true.mp hf r (List.mem_filter.mpr ⟨hr, by simp [h1, h2]⟩))
  obtain ⟨hsu, hmid, hgrp⟩ := h
  simp only [show (3 : Fin 7).val < 4 by decide, ↓reduceIte] at hmid ⊢
  refine ⟨setupRegs_frame hsu fun r hr => hx r (by simp [sT_U, packetFixedRegs, hr])
      (by rintro rfl; simp [setupRegList] at hr) (by rintro rfl; simp [setupRegList] at hr),
    ⟨(hx _ (by simp [sT_U, packetFixedRegs]) (by decide +kernel) (by decide +kernel)).trans
      hmid.1, by rw [show dstRegAt 675 = 7177 by decide +kernel]; exact hb,
      szReady_frame hmid.2.2 fun j _ => hx _ (by simp [sT_U]) ?_ ?_⟩,
    (hx _ (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans hgrp.1,
    (hx _ (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans hgrp.2⟩
  · revert j; decide +kernel
  · revert j; decide +kernel

set_option hygiene false in
local macro "sT_fin_p1" : tactic =>
  `(tactic| exact ⟨rfl, rfl, rfl, rfl, sT_start_over hst (by sT_fr),
    sT_slotP1 htma (by sT_fr) (by first | rfl | exact hM.2.1) rfl rfl⟩)

private theorem sT_te32 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.te 3 2, v, k⟩ := by
  sT_te_pre 3, 2, 772, 1923, 162
  by_cases hl : laneOf L g = ld
  · sT_br D.mk' (.tc 3 1) { v with bq0 := i32 0 },
      (Step.checkCodeTable_append Paths1.path_entry_173_ok
        Paths1.path_entry_174_ok),
      [Paths1.path_entry_173, Paths1.path_entry_174]
    refine ⟨rfl, rfl, rfl, rfl, sT_start_over hst (by sT_fr),
      sT_tma3_bq htma (by sT_fr) rfl, fun h => absurd h (by decide), ?_,
      ⟨fun h => absurd h (by decide), fun _ _ => ⟨?_, ?_, ?_⟩⟩, ?_⟩
    · rw [show cpTensorMapAt (tcPc 3 1) = 7597 by decide +kernel]
      rfl
    · rw [show cpTensorCoordAt (tcPc 3 1) 0 = 1924 by decide +kernel]
      rfl
    · rw [show cpTensorCoordAt (tcPc 3 1) 1 = 1115 by decide +kernel]
      simp (config := { decide := true }) only [↓reduceIte]
      exact (toRegsOver_of_fresh (by sT_fr)).trans (h3 rfl (by decide))
    · rw [show cpTensorCoordAt (tcPc 3 1) 2 = 7169 by decide +kernel]
      exact (toRegsOver_of_fresh (by sT_fr)).trans hT.2.2.1
    · rw [show cpTensorPolAt (tcPc 3 1) = 7598 by decide +kernel]
      rfl
  · sT_br D.mk' (.slot .prime true) { v with bq0 := i32 0 },
      (Step.checkCodeTable_append Paths1.path_entry_173_ok
        Paths1.path_entry_175_ok),
      [Paths1.path_entry_173, Paths1.path_entry_175]
    sT_fin_p1

private theorem sT_tc31 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.tc 3 1, v, k⟩ := by
  refine sT_tc_site Shard1.code_bulkCopy_41 fun t e hat => ?_
  sT_plain_pre 779
  sT_br0 D.mk' (.slot .prime true) { v with bq0 := v.bq0 },
      Paths1.path_entry_175_ok,
      [Paths1.path_entry_175]
  sT_fin_p1

private theorem sT_e1 (sb : Nat) (s : BitVec 64) : truncBits 32 (truncBits 32 (BitVec.ofNat 64 sb) +
    truncBits 32 (if 32 ≤ (truncBits 32 (BitVec.ofInt 64 3)).toNat then 0 else
      truncBits 32 (truncBits 32 s <<< (truncBits 32 (BitVec.ofInt 64 3)).toNat))) =
    add32 (BitVec.ofNat 64 sb) (shl s 3) := rfl

/-- The TMA parity flip at the end of group 5. -/
private abbrev sT_flip (v : V) : V :=
  { v with bq0 := groupEnd.xori v.bq0 1, bq1 := groupEnd.xori v.bq1 1 }

set_option hygiene false in
local macro "sT_fin_w1" : tactic =>
  `(tactic| (
    refine ⟨rfl, rfl, rfl, rfl, sT_start_over hst (by sT_fr),
      sT_slotW1 (b0 := groupEnd.xori v.bq0 1) (b1 := groupEnd.xori v.bq1 1) htma (by sT_fr)
        ?_ ?_ ?_ ?_⟩
    · simp [toRegsOver, groupEnd.xori]; rfl
    · simp [toRegsOver, groupEnd.xori]; rfl
    · simp only [toRegsOver, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    · simp only [toRegsOver, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, sT_e1]
      simp only [addi, r32, truncBits_idem]))

private theorem sT_te52 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.te 5 2, v, k⟩ := by
  sT_te_pre 5, 2, 1192, 2059, 196
  by_cases hl : laneOf L g = ld
  · sT_br D.mk' (.tc 5 1) v,
      (Step.checkCodeTable_append Paths1.path_entry_265_ok
        Paths1.path_entry_266_ok),
      [Paths1.path_entry_265, Paths1.path_entry_266]
    sT_fin_c (tcPc 5 1), 7706, 2061, 2062
  · sT_br D.mk' (.slot .warm true) (sT_flip v),
      (Step.checkCodeTable_append (Step.checkCodeTable_append Paths1.path_entry_265_ok
        Paths1.path_entry_267_ok) Paths1.path_entry_268_ok),
      [Paths1.path_entry_265, Paths1.path_entry_267, Paths1.path_entry_268]
    sT_fin_w1

private theorem sT_tc51 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.tc 5 1, v, k⟩ := by
  refine sT_tc_site Shard1.code_bulkCopy_113 fun t e hat => ?_
  sT_plain_pre 1200
  sT_br0 D.mk' (.slot .warm true) (sT_flip v),
      (Step.checkCodeTable_append Paths1.path_entry_267_ok Paths1.path_entry_268_ok),
      [Paths1.path_entry_267, Paths1.path_entry_268]
  sT_fin_w1

/-! #### Drain (`dw`, `dq`, `de`, `da`) -/

private theorem sT_next_set1 {t : TState} (hf : t.fault = none) (a : Nat) (x : Value) :
    PTX.next (setReg t a x) =
      ⟨t.pc + 1, toRegsOver (insReg a x []) t.regs, t.cf, t.sub, t.acc, none⟩ := by
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only at hf; subst hf
  have h0 : regs = toRegsOver [] regs := by funext r; rfl
  simp only [PTX.next, setReg]
  conv => lhs; rw [h0]
  rw [update_toRegsOver]

/-- A spin-wait site `sp: mbarWait; @!pOk bra sp+3; bra sp`: on failure the thread re-enters the
same site; on success it runs the trailing path supplied by `hok`. -/
private theorem sT_wait_post {p : Params} {L : Launch} {g w : Nat} {s : Site} {v : V} {k : Fin 2}
    {sp pOk rAd rPr : Nat}
    (hs : s.pc = sp) (hmid : ¬ s.midOk k)
    (hck : kernel.code[sp]? = some ⟨none, .mbarWait pOk rAd 0 (.reg rPr) true .cta⟩)
    (hb1 : kernel.code[sp + 1]? = some ⟨some (pOk, false), .bra (sp + 3) true⟩)
    (hb2 : kernel.code[sp + 2]? = some ⟨none, .bra sp true⟩)
    (hlt : sp + 3 < 1907)
    (hbar : ∀ t, AtD p L g w ⟨s, v, 0⟩ t → ∃ a q, mbarLoc L g t rAd 0 = .ok (smLoc L g a 0) ∧
      readBits L g t 32 (.reg rPr) = .ok (truncBits 32 q))
    (hnxF : ∀ m q sc, (code p L g w).next ⟨s, v, 0⟩ ⟨sp, .wait m q false true sc⟩ =
      some (some ⟨s, v, 0⟩))
    (hfail : ∀ t t', AtD p L g w ⟨s, v, 0⟩ t → t'.pc = sp → t'.fault = none → t'.sub = 0 →
      t'.acc = [] → (∀ r, r ≠ pOk → t'.regs r = t.regs r) → AtD p L g w ⟨s, v, 0⟩ t')
    (hok : ∀ t, AtD p L g w ⟨s, v, 0⟩ t → ∀ m q sc,
      PostS (code p L g w) ⟨s, v, 0⟩ ⟨sp, .wait m q true true sc⟩
        (PTX.next (setReg t pOk (.pred true)))) :
    SAt (code p L g w) ⟨s, v, k⟩ := by
  have hck' : kernel.code[(code p L g w).pc ⟨s, v, k⟩]? =
      some ⟨none, .mbarWait pOk rAd 0 (.reg rPr) true .cta⟩ := by
    simpa [code, hs] using hck
  refine sAt_of_post (hcode := hck') rfl rfl fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv hmid
  subst hk0
  have hsub : t.sub = 0 := hat.2.2.1
  have hacc : t.acc = [] := by simpa [accOf] using hat.2.2.2.1
  have htp : t.pc = sp := hat.1.trans hs
  obtain ⟨a, q, hml, hqp⟩ := hbar t hat
  obtain ⟨ok, sc', he, ho⟩ := site_mbar_wait_at hck' hck' hml hqp hf
  obtain rfl := Option.some.inj ho.symm
  subst he
  rw [show (code p L g w).pc ⟨s, v, 0⟩ = sp from hs]
  cases ok
  · have hn := hnxF (smLoc L g a 0) ((truncBits 32 q).toNat % 2) sc'
    let t0 := PTX.next (setReg t pOk (.pred false))
    have htbl : checkCodeTable kernel
        [(sp + 1, ⟨some (pOk, false), .bra (sp + 3) true⟩), (sp + 2, ⟨none, .bra sp true⟩)] :=
      checkCodeTable_cons hb1 (checkCodeTable_cons hb2 checkCodeTable_nil)
    have hgd : guardHolds t0 (some (pOk, false)) = .ok false := by
      simp [guardHolds, readReg, t0, next_regs, setReg_regs_eq,
        bind, Except.bind, pure, Except.pure]
    have hexec : execPath Assumptions.all L g
        [(sp + 1, ⟨some (pOk, false), .bra (sp + 3) true⟩), (sp + 2, ⟨none, .bra sp true⟩)] t0 =
        some { PTX.next t0 with pc := sp } :=
      execPath_cons_guard_false (by simp [t0, PTX.next, setReg, htp]) hat.2.1
        (by simp [t0, PTX.next, setReg, hsub]) (by simp [t0, PTX.next, setReg, hacc]) hgd
        (execPath_one_bra_taken (by simp [t0, PTX.next, setReg, htp]) hat.2.1 (by omega)
          (by simp [guardHolds, pure, Except.pure]))
    refine PostS.lands (d' := (⟨s, v, 0⟩ : D)) hn htbl ⟨_, hexec, ?_, .inl rfl⟩
    exact hfail t _ hat rfl (by simp [t0, PTX.next, setReg, hat.2.1])
      (by simp [t0, PTX.next, setReg, hsub]) (by simp [t0, PTX.next, setReg, hacc])
      (fun r hr => setReg_regs_ne hr)
  · exact hok t hat _ _ _

private theorem sT_wait_gen {p : Params} {L : Launch} {g w : Nat} {s : Site} {v : V} {k : Fin 2}
    {sp pOk rAd rPr : Nat} {dOk : D}
    (hs : s.pc = sp) (hmid : ¬ s.midOk k)
    (hck : kernel.code[sp]? = some ⟨none, .mbarWait pOk rAd 0 (.reg rPr) true .cta⟩)
    (hb1 : kernel.code[sp + 1]? = some ⟨some (pOk, false), .bra (sp + 3) true⟩)
    (hb2 : kernel.code[sp + 2]? = some ⟨none, .bra sp true⟩)
    (hlt : sp + 3 < 1907)
    (hbar : ∀ t, AtD p L g w ⟨s, v, 0⟩ t → ∃ a q, mbarLoc L g t rAd 0 = .ok (smLoc L g a 0) ∧
      readBits L g t 32 (.reg rPr) = .ok (truncBits 32 q))
    (hnxF : ∀ m q sc, (code p L g w).next ⟨s, v, 0⟩ ⟨sp, .wait m q false true sc⟩ =
      some (some ⟨s, v, 0⟩))
    (hnxT : ∀ m q sc, (code p L g w).next ⟨s, v, 0⟩ ⟨sp, .wait m q true true sc⟩ =
      some (some dOk))
    (hfail : ∀ t t', AtD p L g w ⟨s, v, 0⟩ t → t'.pc = sp → t'.fault = none → t'.sub = 0 →
      t'.acc = [] → (∀ r, r ≠ pOk → t'.regs r = t.regs r) → AtD p L g w ⟨s, v, 0⟩ t')
    (hok : ∀ t, AtD p L g w ⟨s, v, 0⟩ t → ∃ path, checkCodeTable kernel path ∧
      Step.Lands (code p L g w) ((sp + 1, ⟨some (pOk, false), .bra (sp + 3) true⟩) :: path) dOk
        (PTX.next (setReg t pOk (.pred true)))) :
    SAt (code p L g w) ⟨s, v, k⟩ :=
  sT_wait_post hs hmid hck hb1 hb2 hlt hbar hnxF hfail fun t hat _ _ _ => by
    obtain ⟨path, hpath, hl⟩ := hok t hat
    exact PostS.lands (hnxT _ _ _) (checkCodeTable_cons hb1 hpath) hl

private theorem sT_dwR : dstRegAt 1862 = 258 ∧ dstRegAt 372 = 7192 ∧ dstRegAt 371 = 7179 ∧
    dstRegAt 374 = 7180 ∧ mbarAddrAt 1866 = 2288 ∧ mbarAddrAt 1877 = 2289 ∧
    mbarParAt 1877 = 2290 ∧ dstRegAt 1871 = 2296 ∧ mbarAddrAt 1888 = 2291 ∧
    mbarParAt 1888 = 2292 ∧ mbarAddrAt 1893 = 2305 ∧ mbarTxAt 1900 = 2307 := by
  decide +kernel

private theorem sT_scmp3 (s : BitVec 64) : scmpi .eq .b (addi s 1) 3 =
    decide (((truncBits 32 (truncBits 32 s + truncBits 32 (BitVec.ofInt 64 1))).toNat : Int) =
      ((truncBits 32 (BitVec.ofInt 64 3)).toNat : Int)) := by
  simp only [scmpi, compare, addi, r32, i32, truncBits_idem]

set_option hygiene false in
local macro "sT_val" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    simp only [toRegsOver, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    simp only [nslot, npar, emptyAt, sel, sT_scmp3, addi, add32, shl, xor32, r32, i32,
      truncBits_idem, decide_true, decide_false, ↓reduceIte, Option.some.injEq,
      Value.bits.injEq, true_and, Bool.false_eq_true, ge_iff_le, sbW, $ts,*]))

private theorem sT_dw0 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m) {v : V}
    {k : Fin 2} : SAt (code p L g w) ⟨.dw 0, v, k⟩ := by
  have hsb := sbW_mod8 hp.shared.1
  refine sT_wait_gen (sp := 1866) (pOk := 9619) (rAd := 2288) (rPr := 7180)
    (dOk := D.mk' (.dw 1) v) rfl (by simp [Site.midOk])
    (s01_code (by kernel_rfl)) (s01_code (by kernel_rfl)) (s01_code (by kernel_rfl)) (by decide)
    (fun t hat => ?_) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun t t' hat hpc hft hsub hacc hr => ?_)
    (fun t hat => ⟨Paths1.path_entry_411, Paths1.path_entry_411_ok, ?_⟩)
  · obtain ⟨-, -, -, -, -, -, -, ha, -, hq⟩ := hat
    refine ⟨_, _, mbarLoc_mod8 (show t.regs 2288 = _ from ha)
      (wrapAddr32_mod8 (addi_mod8 (add32_mod8 hsb (shl3_mod8 _)) (by decide)) (by decide)),
      readBits_of_reg (show t.regs 7180 = _ from hq)⟩
  · obtain ⟨-, -, -, -, hst, h1, h2, h3, h4, h5⟩ := hat
    exact ⟨hpc, hft, hsub, hacc,
      startRegs_frame hst fun r hr' => hr r (by rintro rfl; simp [startRegList] at hr'),
      (hr _ (by decide +kernel)).trans h1, (hr _ (by decide +kernel)).trans h2,
      (hr _ (by decide +kernel)).trans h3, (hr _ (by decide +kernel)).trans h4,
      (hr _ (by decide +kernel)).trans h5⟩
  · obtain ⟨hpc, hft, hsub, hacc, hst, hsr⟩ := hat
    rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
    replace hpc : pc = 1866 := hpc
    replace hsub : sub = 0 := hsub
    replace hacc : acc = [] := hacc
    simp only at hft; subst hpc hsub hacc hft
    have hS := hst
    simp only [StartRegs, rStart_eq] at hS
    obtain ⟨h258, h7192, h2288, h7179, h7180⟩ := hsr
    simp only [sT_dwR] at h258 h7192 h2288 h7179 h7180
    rw [sT_next_set1 rfl]
    by_cases hc : ((truncBits 32 (truncBits 32 v.slot + truncBits 32 (BitVec.ofInt 64 1))).toNat
        : Int) = ((truncBits 32 (BitVec.ofInt 64 3)).toNat : Int)
    · apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
      · dsimp only [Paths1.path_entry_411]
        pcc_loader [hS, h7179, h7180, hc]
      · refine ⟨rfl, rfl, rfl, rfl, sT_start_over hst (by sT_fr), ?_, ?_, ?_, ?_, ?_⟩
        · rw [sT_dwR.1]; exact (toRegsOver_of_fresh (by sT_fr)).trans h258
        · rw [sT_dwR.2.1]; exact (toRegsOver_of_fresh (by sT_fr)).trans h7192
        · rw [sT_dwR.2.2.2.2.2.1]; sT_val [hc]
        · rw [sT_dwR.2.2.2.2.2.2.1]; sT_val [hc]
        · rw [sT_dwR.2.2.2.2.2.2.2.1]; sT_val [hc]
    · apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
      · dsimp only [Paths1.path_entry_411]
        pcc_loader [hS, h7179, h7180, hc]
      · refine ⟨rfl, rfl, rfl, rfl, sT_start_over hst (by sT_fr), ?_, ?_, ?_, ?_, ?_⟩
        · rw [sT_dwR.1]; exact (toRegsOver_of_fresh (by sT_fr)).trans h258
        · rw [sT_dwR.2.1]; exact (toRegsOver_of_fresh (by sT_fr)).trans h7192
        · rw [sT_dwR.2.2.2.2.2.1]; sT_val [hc]
        · rw [sT_dwR.2.2.2.2.2.2.1]; sT_val [hc]
        · rw [sT_dwR.2.2.2.2.2.2.2.1]; sT_val [hc]

private theorem sT_dw1 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m) {v : V}
    {k : Fin 2} : SAt (code p L g w) ⟨.dw 1, v, k⟩ := by
  have hsb := sbW_mod8 hp.shared.1
  refine sT_wait_gen (sp := 1877) (pOk := 9620) (rAd := 2289) (rPr := 2290)
    (dOk := D.mk' (.dw 2) v) rfl (by simp [Site.midOk])
    (s01_code (by kernel_rfl)) (s01_code (by kernel_rfl)) (s01_code (by kernel_rfl)) (by decide)
    (fun t hat => ?_) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun t t' hat hpc hft hsub hacc hr => ?_)
    (fun t hat => ⟨Paths1.path_entry_414, Paths1.path_entry_414_ok, ?_⟩)
  · obtain ⟨-, -, -, -, -, -, -, ha, hq, -⟩ := hat
    refine ⟨_, _, mbarLoc_mod8 (show t.regs 2289 = _ from ha)
      (wrapAddr32_mod8 (addi_mod8 (add32_mod8 hsb (shl3_mod8 _)) (by decide)) (by decide)),
      readBits_of_reg (show t.regs 2290 = _ from hq)⟩
  · obtain ⟨-, -, -, -, hst, h1, h2, h3, h4, h5⟩ := hat
    exact ⟨hpc, hft, hsub, hacc,
      startRegs_frame hst fun r hr' => hr r (by rintro rfl; simp [startRegList] at hr'),
      (hr _ (by decide +kernel)).trans h1, (hr _ (by decide +kernel)).trans h2,
      (hr _ (by decide +kernel)).trans h3, (hr _ (by decide +kernel)).trans h4,
      (hr _ (by decide +kernel)).trans h5⟩
  · obtain ⟨hpc, hft, hsub, hacc, hst, hsr⟩ := hat
    rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
    replace hpc : pc = 1877 := hpc
    replace hsub : sub = 0 := hsub
    replace hacc : acc = [] := hacc
    simp only at hft; subst hpc hsub hacc hft
    have hS := hst
    simp only [StartRegs, rStart_eq] at hS
    obtain ⟨h258, h7192, -, h2290, h2296⟩ := hsr
    simp only [sT_dwR] at h258 h7192 h2290 h2296
    generalize hs1 : nslot v.slot = s1 at h2296
    generalize hq1 : npar v.slot v.par = q1 at h2290
    rw [sT_next_set1 rfl]
    by_cases hc : ((truncBits 32 (truncBits 32 s1 + truncBits 32 (BitVec.ofInt 64 1))).toNat
        : Int) = ((truncBits 32 (BitVec.ofInt 64 3)).toNat : Int)
    all_goals
      apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
      · dsimp only [Paths1.path_entry_414]
        pcc_loader [hS, h2290, h2296, hc]
      · refine ⟨rfl, rfl, rfl, rfl, sT_start_over hst (by sT_fr), ?_, ?_, ?_, ?_⟩
        · rw [sT_dwR.1]; exact (toRegsOver_of_fresh (by sT_fr)).trans h258
        · rw [sT_dwR.2.1]; exact (toRegsOver_of_fresh (by sT_fr)).trans h7192
        · rw [sT_dwR.2.2.2.2.2.2.2.2.1, hs1]; sT_val [hc]
        · rw [sT_dwR.2.2.2.2.2.2.2.2.2.1, hs1, hq1]; sT_val [hc]

private theorem sT_execPath_core2 {L : Launch} {g : Nat} {path : List (Nat × Instr)} {t : TState}
    (hall : path.all (fun p => decide (p.1 ∉ Assumptions.swExp2Sites) &&
      Assumptions.coreOp p.2.op) = true) :
    execPath Assumptions.all L g path t = execPath [] L g path t := by
  induction path generalizing t with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    simp only [execPath]
    by_cases hpc : t.pc = hd.1
    · rw [ite_eq_left hpc, ite_eq_left hpc]
      have hloc : execInstr Assumptions.all L g hd.2 t = execInstr [] L g hd.2 t := by
        unfold execInstr
        cases t.fault with
        | some _ => rfl
        | none =>
          cases guardHolds t hd.2.guard with
          | error _ => rfl
          | ok b =>
            cases b with
            | false => rfl
            | true =>
              simp only
              split
              · rw [Assumptions.execLocalA_all_eq_numeric,
                  Assumptions.execLocalA_eq_nil (hpc ▸ hall.1.1) hall.1.2]
              · rfl
      rw [hloc]
      cases execInstr [] L g hd.2 t with
      | none => rfl
      | some u => exact ih hall.2
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hpc),
        ite_eq_right_iff.mpr (fun h => absurd h hpc)]

/-- The loader's shared exit tail `1901 → … → 9205` (warps 14 and 15). -/
private abbrev sT_exitPath : List (Nat × Instr) :=
  Paths1.path_entry_423 ++ Paths1.path_entry_424 ++ Paths3.path_entry_672 ++
    Paths5.path_entry_852

private theorem sT_exitPath_ok : checkCodeTable kernel sT_exitPath :=
  Step.checkCodeTable_append (Step.checkCodeTable_append (Step.checkCodeTable_append
    Paths1.path_entry_423_ok Paths1.path_entry_424_ok) Paths3.path_entry_672_ok)
    Paths5.path_entry_852_ok

private theorem sT_exit_atD {p : Params} {L : Launch} {g w : Nat} {v : V}
    {regs : Nat → Option Value}
    {cf : Option Bool} {pc : Nat} {m : List (Nat × Value)}
    (hst : StartRegs p L g w ⟨pc, regs, cf, 0, [], none⟩)
    (hf : startRegList.all (freshFrom (m.map Prod.fst)) = true) :
    AtD p L g w (D.mk' .exit v) ⟨9205, toRegsOver m regs, cf, 0, [], none⟩ :=
  ⟨rfl, rfl, rfl, rfl, sT_start_over hst hf, trivial⟩

private theorem sT_dw2 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m) {v : V}
    {k : Fin 2} : SAt (code p L g w) ⟨.dw 2, v, k⟩ := by
  have hsb := sbW_mod8 hp.shared.1
  have hb1 : kernel.code[1889]? = some ⟨some (9621, false), .bra 1891 true⟩ :=
    s01_code (by kernel_rfl)
  refine sT_wait_post (sp := 1888) (pOk := 9621) (rAd := 2291) (rPr := 2292)
    rfl (by simp [Site.midOk])
    (s01_code (by kernel_rfl)) (s01_code (by kernel_rfl)) (s01_code (by kernel_rfl)) (by decide)
    (fun t hat => ?_) (fun _ _ _ => by simp [code, succ])
    (fun t t' hat hpc hft hsub hacc hr => ?_) (fun t hat _ _ _ => ?_)
  · obtain ⟨-, -, -, -, -, -, -, ha, hq⟩ := hat
    refine ⟨_, _, mbarLoc_mod8 (show t.regs 2291 = _ from ha)
      (wrapAddr32_mod8 (addi_mod8 (add32_mod8 hsb (shl3_mod8 _)) (by decide)) (by decide)),
      readBits_of_reg (show t.regs 2292 = _ from hq)⟩
  · obtain ⟨-, -, -, -, hst, h1, h2, h3, h4⟩ := hat
    exact ⟨hpc, hft, hsub, hacc,
      startRegs_frame hst fun r hr' => hr r (by rintro rfl; simp [startRegList] at hr'),
      (hr _ (by decide +kernel)).trans h1, (hr _ (by decide +kernel)).trans h2,
      (hr _ (by decide +kernel)).trans h3, (hr _ (by decide +kernel)).trans h4⟩
  · obtain ⟨hpc, hft, hsub, hacc, hst, hsr⟩ := hat
    rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
    replace hpc : pc = 1888 := hpc
    replace hsub : sub = 0 := hsub
    replace hacc : acc = [] := hacc
    simp only at hft; subst hpc hsub hacc hft
    have hS := hst
    simp only [StartRegs, rStart_eq] at hS
    obtain ⟨h258, h7192, -, -⟩ := hsr
    simp only [sT_dwR] at h258 h7192
    rw [sT_next_set1 rfl]
    cases hn : not14 w
    · rw [hn] at h258
      refine PostS.lands (d' := D.mk' .dq v) (by simp [code, succ, dwNext, hn])
        (checkCodeTable_cons hb1
          (Step.checkCodeTable_append Paths1.path_entry_417_ok Paths1.path_entry_418_ok)) ?_
      apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
      · dsimp only [Paths1.path_entry_417, Paths1.path_entry_418, List.cons_append,
          List.nil_append]
        pcc_loader [hS, h258]
      · exact ⟨rfl, rfl, rfl, rfl, sT_start_over hst (by sT_fr),
          by rw [show mbarAddrAt 1893 = 2305 from sT_dwR.2.2.2.2.2.2.2.2.2.2.1]; rfl,
          by rw [sT_dwR.2.1]; exact (toRegsOver_of_fresh (by sT_fr)).trans h7192⟩
    · by_cases hw : w = 14 ∨ w = 15
      · rcases hw with rfl | rfl
        · exact absurd hn (by decide)
        refine PostS.lands (d' := D.mk' .exit v) (by simp [code, succ, toExit, hn])
          (checkCodeTable_cons hb1
            (Step.checkCodeTable_append Paths1.path_entry_417_ok sT_exitPath_ok)) ?_
        apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
        · rw [sT_execPath_core2 (by decide +kernel)]
          dsimp only [Paths1.path_entry_417, sT_exitPath, Paths1.path_entry_423,
            Paths1.path_entry_424, Paths3.path_entry_672, Paths5.path_entry_852,
            List.cons_append, List.nil_append]
          pcc_loader [hS, h258]
        · exact sT_exit_atD hst (by sT_fr)
      · exact PostS.stop (by simp [code, succ, toExit, hn, hw])

private theorem sT_dq {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m) {v : V}
    {k : Fin 2} : SAt (code p L g w) ⟨.dq, v, k⟩ := by
  have hsb := sbW_mod8 hp.shared.1
  refine sT_wait_gen (sp := 1893) (pOk := 9622) (rAd := 2305) (rPr := 7192)
    (dOk := D.mk' .de v) rfl (by simp [Site.midOk])
    (s01_code (by kernel_rfl)) (s01_code (by kernel_rfl)) (s01_code (by kernel_rfl)) (by decide)
    (fun t hat => ?_) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun t t' hat hpc hft hsub hacc hr => ?_)
    (fun t hat => ⟨[], checkCodeTable_nil, ?_⟩)
  · obtain ⟨-, -, -, -, -, ha, hq⟩ := hat
    exact ⟨_, _, mbarLoc_mod8 (show t.regs 2305 = _ from ha)
      (wrapAddr32_mod8 (addi_mod8 hsb (by decide)) (by decide)),
      readBits_of_reg (show t.regs 7192 = _ from hq)⟩
  · obtain ⟨-, -, -, -, hst, h1, h2⟩ := hat
    exact ⟨hpc, hft, hsub, hacc,
      startRegs_frame hst fun r hr' => hr r (by rintro rfl; simp [startRegList] at hr'),
      (hr _ (by decide +kernel)).trans h1, (hr _ (by decide +kernel)).trans h2⟩
  · obtain ⟨hpc, hft, hsub, hacc, hst, -⟩ := hat
    rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
    replace hpc : pc = 1893 := hpc
    replace hsub : sub = 0 := hsub
    replace hacc : acc = [] := hacc
    simp only at hft; subst hpc hsub hacc hft
    rw [sT_next_set1 rfl]
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · pcc_loader []
    · exact ⟨rfl, rfl, rfl, rfl, sT_start_over hst (by sT_fr), trivial⟩

private theorem sT_de {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.de, v, k⟩ := by
  have hck : kernel.code[(Site.de).pc]? = some ⟨none, .warp ⟨.elect, none,
      [some 2306, some 261], [], some (.imm (-1))⟩⟩ := s01_code (by kernel_rfl)
  refine sAt_of_post (hcode := hck) rfl rfl fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  subst hk0
  obtain ⟨inst, ld, he, hu⟩ := site_elect hck hck sT_mask_bits sT_elect_member hf
  obtain rfl := Option.some.inj hu.symm
  subst he
  obtain ⟨hpc, hft, hsub, hacc, hst, -⟩ := hat
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  replace hpc : pc = 1896 := hpc
  replace hsub : sub = 0 := hsub
  replace hacc : acc = [] := hacc
  simp only at hft; subst hpc hsub hacc hft
  have hS := hst
  simp only [StartRegs, rStart_eq] at hS
  rw [sT_next_set2 rfl]
  by_cases hl : laneOf L g = ld
  · have hlb : (laneOf L g == ld) = true := by simpa using hl
    refine PostS.lands (d' := D.mk' .da v) (by simp [code, succ, hl])
      (Step.checkCodeTable_append Paths1.path_entry_421_ok Paths1.path_entry_422_ok) ?_
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · dsimp only [Paths1.path_entry_421, Paths1.path_entry_422, List.cons_append,
        List.nil_append]
      pcc_loader [hlb]
    · exact ⟨rfl, rfl, rfl, rfl, sT_start_over hst (by sT_fr),
        show _ = _ by rw [show mbarTxAt 1900 = 2307 from sT_dwR.2.2.2.2.2.2.2.2.2.2.2]; rfl⟩
  · have hlb : (laneOf L g == ld) = false := by simpa using hl
    by_cases hw : w = 14 ∨ w = 15
    swap
    · exact PostS.stop (by simp [code, succ, hl, toExit, hw])
    refine PostS.lands (d' := D.mk' .exit v) (by simp [code, succ, hl, toExit, hw])
      (Step.checkCodeTable_append Paths1.path_entry_421_ok sT_exitPath_ok) ?_
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · rw [sT_execPath_core2 (by decide +kernel)]
      dsimp only [Paths1.path_entry_421, sT_exitPath, Paths1.path_entry_423,
        Paths1.path_entry_424, Paths3.path_entry_672, Paths5.path_entry_852, List.cons_append,
        List.nil_append]
      rcases hw with rfl | rfl <;> pcc_loader [hlb, hS]
    · exact sT_exit_atD hst (by sT_fr)

private theorem sT_da {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.da, v, k⟩ := by
  refine sAt_of_post (hcode := Shard1.code_mbarArrive_7) rfl rfl fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  subst hk0
  obtain rfl := sT_arrive_cont hf
  obtain ⟨hpc, hft, hsub, hacc, hst0, -⟩ := hat
  rcases t with ⟨pc, regs0, cf, sub, acc, fault⟩
  replace hpc : pc = 1900 := hpc
  replace hsub : sub = 0 := hsub
  replace hacc : acc = [] := hacc
  simp only at hft; subst hpc hsub hacc hft
  have hst := sT_start_upd (st := 7861) (by decide +kernel) hst0
  simp only [PTX.next, mbarStateDest]
  generalize Function.update regs0 7861 none = regs at hst
  have hS := hst
  simp only [StartRegs, rStart_eq] at hS
  rw [show (⟨1900 + 1, regs, cf, 0, [], none⟩ : TState) =
    ⟨1900 + 1, toRegsOver [] regs, cf, 0, [], none⟩ from rfl]
  by_cases hw : w = 14 ∨ w = 15
  swap
  · exact PostS.stop (by simp [code, succ, toExit, hw])
  refine PostS.lands (d' := D.mk' .exit v) (by simp [code, succ, toExit, hw])
    sT_exitPath_ok ?_
  apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
  · rw [sT_execPath_core2 (by decide +kernel)]
    dsimp only [sT_exitPath, Paths1.path_entry_423, Paths1.path_entry_424,
      Paths3.path_entry_672, Paths5.path_entry_852, List.cons_append, List.nil_append]
    rcases hw with rfl | rfl <;> pcc_loader [hS]
  · exact sT_exit_atD hst (by sT_fr)

private theorem sT_param19 : param 19 =
    "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
    ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensor\
    ptrbf16gmemalign16o1i64div8_0_param_19" := by
  have h : toString (19 : Nat) = "19" := by
    rw [Nat.toString_eq_repr, Nat.repr_eq_repr_append_repr (by decide)]
    simp only [show (19 / 10 : Nat) = 1 by decide, show (19 % 10 : Nat) = 9 by decide,
      Nat.repr_of_lt (n := 1) (by decide), Nat.repr_of_lt (n := 9) (by decide),
      Nat.digitChar_eq_one.mpr rfl, Nat.digitChar_eq_nine.mpr rfl]
    rfl
  unfold param; rw [h]; rfl

private theorem sT_lParam19 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) :
    L.params "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
      ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensor\
      ptrbf16gmemalign16o1i64div8_0_param_19" = some (BitVec.ofNat 64 p.batch) := by
  rw [← sT_param19]; exact (hp.values (19, p.batch) (by simp [Params.scalarWords])).2

private theorem sT_scanR : dstRegAt 180 = 1073 ∧ dstRegAt 193 = 64 ∧ dstRegAt 1744 = 7145 ∧
    dstRegAt 1746 = 7184 ∧ dstRegAt 1749 = 7858 := by
  decide +kernel

private theorem sT_setup_lane {p : Params} {L : Launch} {g : Nat} {v : V} {t : TState}
    (h : SetupRegs p L g v t) :
    t.regs 1073 = some (w32 (laneW L g)) ∧ t.regs 64 = some (.pred (skipFirst p L g)) := by
  simp only [SetupRegs, rSetup_eq] at h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h1, h2⟩ := h
  exact ⟨h1, h2⟩

/-- `ScanRegs .second` after the `1744..` pass-start prologue. -/
private theorem sT_scan2 {p : Params} {L : Launch} {g : Nat} {v : V} {c : SchedD} {pc pc' : Nat}
    {regs : Nat → Option Value} {cf : Option Bool} {m : List (Nat × Value)}
    (h : SetupRegs p L g v ⟨pc, regs, cf, 0, [], none⟩)
    (hf : ([1073, 64] : List Nat).all (freshFrom (m.map Prod.fst)) = true)
    (hb : toRegsOver m regs 7145 = some (w32 (paramW p.batch))) :
    ScanRegs p L g c .second ⟨pc', toRegsOver m regs, cf, 0, [], none⟩ := by
  obtain ⟨h1, h2⟩ := sT_setup_lane h
  refine ⟨?_, ?_, ?_⟩
  · rw [sT_scanR.1]; exact (toRegsOver_of_fresh (List.all_eq_true.mp hf 1073 (by simp))).trans h1
  · rw [sT_scanR.2.2.1]; exact hb
  · rw [sT_scanR.2.1]; exact (toRegsOver_of_fresh (List.all_eq_true.mp hf 64 (by simp))).trans h2

private theorem sT_ring_over {v : V} {pc' : Nat} {regs : Nat → Option Value} {cf : Option Bool}
    {m : List (Nat × Value)} (h1 : regs 7179 = some (w32 v.slot))
    (h2 : regs 7180 = some (w32 v.par))
    (hf : ([7179, 7180] : List Nat).all (freshFrom (m.map Prod.fst)) = true) :
    RingRegs v ⟨pc', toRegsOver m regs, cf, 0, [], none⟩ := by
  refine ⟨?_, ?_⟩
  · rw [sT_dwR.2.2.1]
    exact (toRegsOver_of_fresh (List.all_eq_true.mp hf 7179 (by simp))).trans h1
  · rw [sT_dwR.2.2.2.1]
    exact (toRegsOver_of_fresh (List.all_eq_true.mp hf 7180 (by simp))).trans h2

private theorem sT_sR : dstRegAt 1354 = 7181 ∧ dstRegAt 907 = 1116 ∧ dstRegAt 1396 = 1144 ∧
    dstRegAt 1397 = 1145 ∧ dstRegAt 1387 = 1146 ∧ dstRegAt 1389 = 1147 ∧
    dstRegAt 1390 = 2130 ∧ dstRegAt 1394 = 7763 ∧ dstRegAt 1395 = 7781 ∧ dstRegAt 1401 = 11 ∧
    dstRegAt 1399 = 7182 ∧ dstRegAt 1398 = 1148 ∧ dstRegAt 1403 = 1149 ∧ dstRegAt 1410 = 1150 ∧
    dstRegAt 1412 = 7183 ∧ dstRegAt 1417 = 7766 ∧ dstRegAt 1418 = 7767 ∧
    dstRegAt 1415 = 7765 := by
  decide +kernel

set_option hygiene false in
local macro "sT_v2" : tactic =>
  `(tactic| (
    simp only [toRegsOver, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    try simp [ptRow, rowsAt, row0, pgIdx, wideU2, wideU4, wide4, add64, mul64, shl64, sext,
      zext, add32, sub32, or32, andi, shl, shru, shrur, hiWord, r32, r64, i32, tidW, lb,
      mulWide, truncBits_idem]))


/-! #### `afterTail` from pc 1384 (end of TMA group 6) -/

private theorem sT_over_over (m1 m2 : List (Nat × Value)) (base : Nat → Option Value) :
    toRegsOver m2 (toRegsOver m1 base) = toRegsOver (m2 ++ m1) base := by
  funext r
  induction m2 with
  | nil => rfl
  | cons hd tl ih => simp only [toRegsOver, List.cons_append, ih]

set_option hygiene false in
local macro "sT_tail_pre" : tactic =>
  `(tactic| (
    have hS := hst
    simp only [StartRegs, rStart_eq] at hS
    have hT := hsu
    simp only [SetupRegs, rSetup_eq] at hT
    apply Exists.intro; refine ⟨?_, ?_⟩))

private theorem sT_tail_down {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hst : StartRegs p L g w ⟨1384, regs, cf, 0, [], none⟩)
    (hsu : SetupRegs p L g v ⟨1384, regs, cf, 0, [], none⟩)
    (h7179 : regs 7179 = some (w32 v.slot)) (h7180 : regs 7180 = some (w32 v.par))
    (h7181 : regs 7181 = some (w32 (warmRounds v)))
    (hc : scmp .ge .s (warmRounds v) v.su.r31 = true)
    (hb : scmp .gt .s (laneW L g) (paramW p.batch) = true) :
    ∃ t', execPath Assumptions.all L g (Paths1.path_entry_305 ++ Paths1.path_entry_378)
      ⟨1384, regs, cf, 0, [], none⟩ = some t' ∧
      AtD p L g w (D.mk' (.down .second)
        { v with rnd := warmRounds v, sc := { v.sc with w := i32 0 } }) t' := by
  have hp19 := sT_lParam19 hp
  have hc' : toSigned 32 (truncBits 32 v.su.r31) ≤ toSigned 32 (truncBits 32 (warmRounds v)) :=
    by simpa [scmp, compare, r32, ge_iff_le] using hc
  have hb' : toSigned 32 (truncBits 32 (BitVec.ofNat 64 p.batch)) <
      toSigned 32 (truncBits 32 (BitVec.ofNat 64 (laneOf L g))) := by
    simpa [scmp, compare, r32, paramW, laneW, truncBits_idem] using hb
  sT_tail_pre
  · rw [show (⟨1384, regs, cf, 0, [], none⟩ : TState) =
      ⟨1384, toRegsOver [] regs, cf, 0, [], none⟩ from rfl]
    dsimp only [Paths1.path_entry_305, Paths1.path_entry_378, List.cons_append, List.nil_append]
    pcc_loader [hS, hT, h7181, hp19, hc', hb']
  · exact ⟨rfl, rfl, rfl, rfl, sT_start_over hst (by sT_fr), sT_scan2 hsu (by sT_fr) rfl,
      fun _ => sT_ring_over h7179 h7180 (by sT_fr), rfl⟩

private theorem sT_tail_word {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hst : StartRegs p L g w ⟨1384, regs, cf, 0, [], none⟩)
    (hsu : SetupRegs p L g v ⟨1384, regs, cf, 0, [], none⟩)
    (h7179 : regs 7179 = some (w32 v.slot)) (h7180 : regs 7180 = some (w32 v.par))
    (h7181 : regs 7181 = some (w32 (warmRounds v)))
    (hc : scmp .ge .s (warmRounds v) v.su.r31 = true)
    (hb : ¬ scmp .gt .s (laneW L g) (paramW p.batch) = true) :
    ∃ t', execPath Assumptions.all L g
      (Paths1.path_entry_305 ++ Paths1.path_entry_378 ++ Paths1.path_entry_379)
      ⟨1384, regs, cf, 0, [], none⟩ = some t' ∧
      AtD p L g w (D.mk' (.word .second) { v with rnd := warmRounds v }) t' := by
  have hp19 := sT_lParam19 hp
  have hc' : toSigned 32 (truncBits 32 v.su.r31) ≤ toSigned 32 (truncBits 32 (warmRounds v)) :=
    by simpa [scmp, compare, r32, ge_iff_le] using hc
  have hb' : ¬ toSigned 32 (truncBits 32 (BitVec.ofNat 64 p.batch)) <
      toSigned 32 (truncBits 32 (BitVec.ofNat 64 (laneOf L g))) := by
    simpa [scmp, compare, r32, paramW, laneW, truncBits_idem] using hb
  sT_tail_pre
  · rw [show (⟨1384, regs, cf, 0, [], none⟩ : TState) =
      ⟨1384, toRegsOver [] regs, cf, 0, [], none⟩ from rfl]
    dsimp only [Paths1.path_entry_305, Paths1.path_entry_378, Paths1.path_entry_379,
      List.cons_append, List.nil_append]
    pcc_loader [hS, hT, h7181, hp19, hc', hb']
  · refine ⟨rfl, rfl, rfl, rfl, sT_start_over hst (by sT_fr), sT_scan2 hsu (by sT_fr) rfl,
      fun _ => sT_ring_over h7179 h7180 (by sT_fr), ?_⟩
    show _ = _
    rw [sT_scanR.2.2.2.2]
    simp [toRegsOver, addrU, laneW, r32, i32, truncBits_idem]

private theorem sT_tail_st {p : Params} {L : Launch} {g w : Nat} {v : V}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hst : StartRegs p L g w ⟨1384, regs, cf, 0, [], none⟩)
    (hsu : SetupRegs p L g v ⟨1384, regs, cf, 0, [], none⟩)
    (h7179 : regs 7179 = some (w32 v.slot)) (h7180 : regs 7180 = some (w32 v.par))
    (h1116 : regs 1116 = some (w32 v.r56)) (h7181 : regs 7181 = some (w32 (warmRounds v)))
    (hc : ¬ scmp .ge .s (warmRounds v) v.su.r31 = true)
    (hr : rowCond p L g { v with rnd := warmRounds v } .steady 0 = true) :
    ∃ t', execPath Assumptions.all L g
      (Paths1.path_entry_305 ++ Paths1.path_entry_306 ++ Paths1.path_entry_307 ++
        Paths1.path_entry_308 ++ Paths1.path_entry_310)
      ⟨1384, regs, cf, 0, [], none⟩ = some t' ∧
      AtD p L g w (D.mk' (.pgSt .steady 0) { v with rnd := warmRounds v, pw := i32 0 }) t' := by
  have hc' : ¬ toSigned 32 (truncBits 32 v.su.r31) ≤ toSigned 32 (truncBits 32 (warmRounds v)) :=
    by simpa [scmp, compare, r32, ge_iff_le] using hc
  sT_tail_pre
  · rw [show (⟨1384, regs, cf, 0, [], none⟩ : TState) =
      ⟨1384, toRegsOver [] regs, cf, 0, [], none⟩ from rfl]
    dsimp only [Paths1.path_entry_305, Paths1.path_entry_306, Paths1.path_entry_307,
      Paths1.path_entry_308, Paths1.path_entry_310, List.cons_append, List.nil_append]
    pcc_loader [hS, hT, h1116, h7181, hc', setDst]
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by
      simpa [rowCond, geW_eq, scmp, compare, row0, add32, or32, andi, shl, shru, sub32,
        r32, i32, tidW, truncBits_idem] using hr))]
    pcc_loader [hS, hT]
  · refine ⟨rfl, rfl, rfl, rfl, sT_start_over hst (by sT_fr), ?_⟩
    refine ⟨setupRegs_over hsu, (fun h => by cases h), fun _ => ?_, ?_⟩
    · refine ⟨?_, sT_ring_over h7179 h7180 (by sT_fr), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp only [sT_sR]
      all_goals first
        | exact (toRegsOver_of_fresh (by sT_fr)).trans h7181
        | exact (toRegsOver_of_fresh (by sT_fr)).trans h1116
        | sT_v2
    simp only [PgRegsAt]
    refine ⟨?_, ?_, ?_, ?_, ?_, fun h => absurd h (by decide), fun _ => ⟨?_, ?_, ?_⟩,
      fun h => absurd h (by decide)⟩
    all_goals simp only [sT_sR]
    all_goals sT_v2

private theorem sT_tail_ld {p : Params} {L : Launch} {g w : Nat} {v : V}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hst : StartRegs p L g w ⟨1384, regs, cf, 0, [], none⟩)
    (hsu : SetupRegs p L g v ⟨1384, regs, cf, 0, [], none⟩)
    (h7179 : regs 7179 = some (w32 v.slot)) (h7180 : regs 7180 = some (w32 v.par))
    (h1116 : regs 1116 = some (w32 v.r56)) (h7181 : regs 7181 = some (w32 (warmRounds v)))
    (hc : ¬ scmp .ge .s (warmRounds v) v.su.r31 = true)
    (hr : ¬ rowCond p L g { v with rnd := warmRounds v } .steady 0 = true) :
    ∃ t', execPath Assumptions.all L g
      (Paths1.path_entry_305 ++ Paths1.path_entry_306 ++ Paths1.path_entry_307 ++
        Paths1.path_entry_308 ++ Paths1.path_entry_309)
      ⟨1384, regs, cf, 0, [], none⟩ = some t' ∧
      AtD p L g w (D.mk' (.pgLd .steady 0) { v with rnd := warmRounds v }) t' := by
  have hc' : ¬ toSigned 32 (truncBits 32 v.su.r31) ≤ toSigned 32 (truncBits 32 (warmRounds v)) :=
    by simpa [scmp, compare, r32, ge_iff_le] using hc
  sT_tail_pre
  · rw [show (⟨1384, regs, cf, 0, [], none⟩ : TState) =
      ⟨1384, toRegsOver [] regs, cf, 0, [], none⟩ from rfl]
    dsimp only [Paths1.path_entry_305, Paths1.path_entry_306, Paths1.path_entry_307,
      Paths1.path_entry_308, Paths1.path_entry_309, List.cons_append, List.nil_append]
    pcc_loader [hS, hT, h1116, h7181, hc', setDst]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by
      simpa [rowCond, geW_eq, scmp, compare, row0, add32, or32, andi, shl, shru, sub32,
        r32, i32, tidW, truncBits_idem] using hr))]
    pcc_loader [hS, hT, PTX.skip]
  · simp only [sT_over_over, List.cons_append, List.nil_append]
    refine ⟨rfl, rfl, rfl, rfl, sT_start_over hst (by sT_fr), ?_⟩
    refine ⟨setupRegs_over hsu, (fun h => by cases h), fun _ => ?_, ?_⟩
    · refine ⟨?_, sT_ring_over h7179 h7180 (by sT_fr), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp only [sT_sR]
      all_goals first
        | exact (toRegsOver_of_fresh (by sT_fr)).trans h7181
        | exact (toRegsOver_of_fresh (by sT_fr)).trans h1116
        | sT_v2
    simp only [PgRegsAt]
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ => ?_, fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩
    all_goals simp only [sT_sR]
    all_goals sT_v2

/-- From pc 1384 with the group-6 TMA registers, the code reaches `afterTail`. -/
private theorem sT_tail_post {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {s : Site} {v : V} {regs : Nat → Option Value} {cf : Option Bool}
    (hst : StartRegs p L g w ⟨1384, regs, cf, 0, [], none⟩)
    (htma : TmaRegsAt p L g w v 6 ⟨1384, regs, cf, 0, [], none⟩) :
    ∃ path, checkCodeTable kernel path ∧
      Step.Lands (code p L g w) path (afterTail p L g ⟨s, v, 0⟩) ⟨1384, regs, cf, 0, [], none⟩ := by
  obtain ⟨hsu, hmid, -⟩ := htma
  simp only [show ¬ (6 : Fin 7).val < 4 by decide, show ¬ (6 : Fin 7).val < 6 by decide,
    ↓reduceIte] at hmid
  obtain ⟨⟨h7179, h7180⟩, -, h1116, -, h7181⟩ := hmid
  simp only [sT_dwR, sT_sR] at h7179 h7180 h1116 h7181
  by_cases hc : scmp .ge .s (warmRounds v) v.su.r31 = true
  · by_cases hb : scmp .gt .s (laneW L g) (paramW p.batch) = true
    · have hd : afterTail p L g ⟨s, v, 0⟩ = D.mk' (.down .second)
          { v with rnd := warmRounds v, sc := { v.sc with w := i32 0 } } := by
        simp [afterTail, passStart, hc, hb, D.iteS, D.ite]
      obtain ⟨t', hx, ha⟩ := sT_tail_down hp hst hsu h7179 h7180 h7181 hc hb
      exact ⟨_, Step.checkCodeTable_append Paths1.path_entry_305_ok Paths1.path_entry_378_ok,
        t', hx, hd ▸ ha, .inl (by rw [hd])⟩
    · have hd : afterTail p L g ⟨s, v, 0⟩ = D.mk' (.word .second)
          { v with rnd := warmRounds v } := by
        simp [afterTail, passStart, hc, hb, D.iteS, D.ite]
      obtain ⟨t', hx, ha⟩ := sT_tail_word hp hst hsu h7179 h7180 h7181 hc hb
      exact ⟨_, Step.checkCodeTable_append (Step.checkCodeTable_append
        Paths1.path_entry_305_ok Paths1.path_entry_378_ok) Paths1.path_entry_379_ok,
        t', hx, hd ▸ ha, .inl (by rw [hd])⟩
  · by_cases hr : rowCond p L g { v with rnd := warmRounds v } .steady 0 = true
    · have hd : afterTail p L g ⟨s, v, 0⟩ = D.mk' (.pgSt .steady 0)
          { v with rnd := warmRounds v, pw := i32 0 } := by
        simp [afterTail, pgEnter, hc, hr, D.iteS]
      obtain ⟨t', hx, ha⟩ := sT_tail_st hst hsu h7179 h7180 h1116 h7181 hc hr
      exact ⟨_, Step.checkCodeTable_append (Step.checkCodeTable_append
        (Step.checkCodeTable_append (Step.checkCodeTable_append Paths1.path_entry_305_ok
        Paths1.path_entry_306_ok) Paths1.path_entry_307_ok) Paths1.path_entry_308_ok)
        Paths1.path_entry_310_ok, t', hx, hd ▸ ha, .inl (by rw [hd])⟩
    · have hd : afterTail p L g ⟨s, v, 0⟩ = D.mk' (.pgLd .steady 0)
          { v with rnd := warmRounds v } := by
        simp [afterTail, pgEnter, hc, hr, D.iteS]
      obtain ⟨t', hx, ha⟩ := sT_tail_ld hst hsu h7179 h7180 h1116 h7181 hc hr
      exact ⟨_, Step.checkCodeTable_append (Step.checkCodeTable_append
        (Step.checkCodeTable_append (Step.checkCodeTable_append Paths1.path_entry_305_ok
        Paths1.path_entry_306_ok) Paths1.path_entry_307_ok) Paths1.path_entry_308_ok)
        Paths1.path_entry_309_ok, t', hx, hd ▸ ha, .inl (by rw [hd])⟩

private theorem sT_execPath_append {L : Launch} {g : Nat} {p1 p2 : List (Nat × Instr)}
    {t t1 : TState} (h1 : execPath Assumptions.all L g p1 t = some t1) :
    execPath Assumptions.all L g (p1 ++ p2) t = execPath Assumptions.all L g p2 t1 := by
  rw [execPath_append, h1, Option.bind_some]

private theorem sT_tc61 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m) {v : V}
    {k : Fin 2} : SAt (code p L g w) ⟨.tc 6 1, v, k⟩ := by
  refine sT_tc_site Shard1.code_bulkCopy_149 fun t e hat => ?_
  obtain ⟨hpc, hft, hsub, hacc, hst, htma, -⟩ := hat
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  replace hpc : pc = 1383 := hpc
  replace hsub : sub = 0 := hsub
  replace hacc : acc = [] := hacc
  simp only at hft; subst hpc hsub hacc hft
  obtain ⟨path, hpath, hl⟩ := sT_tail_post (s := .tc 6 1) hp
    (startRegs_frame hst fun _ _ => rfl) (sT_tma_frame htma fun _ _ => rfl)
  exact PostS.lands (by simp [code, succ, groupEnd]) hpath hl

/-- `te 6 2` when this lane is not elected: the group ends and `afterTail` runs. -/
private theorem sT_te62_ne {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m) {v : V}
    {t : TState} {inst ld : Nat} (hat : AtD p L g w ⟨.te 6 2, v, 0⟩ t)
    (hl : ¬ laneOf L g = ld) :
    PostS (code p L g w) ⟨.te 6 2, v, 0⟩ ⟨tePc 6 2, .elect (2 ^ 32 - 1) inst ld⟩
      (PTX.next (setReg (setReg t 2126 (.bits 32 (BitVec.ofNat 64 ld))) 207
        (.pred (laneOf L g == ld)))) := by
  have hlb : (laneOf L g == ld) = false := by simpa using hl
  obtain ⟨hpc, hft, hsub, hacc, hst, htma, -⟩ := hat
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  replace hpc : pc = 1377 := hpc
  replace hsub : sub = 0 := hsub
  replace hacc : acc = [] := hacc
  simp only at hft; subst hpc hsub hacc hft
  rw [sT_next_set2 rfl]
  have hx : execPath Assumptions.all L g Paths1.path_entry_303
      ⟨1377 + 1, toRegsOver (insReg 207 (.pred (laneOf L g == ld))
        (insReg 2126 (.bits 32 (BitVec.ofNat 64 ld)) [])) regs, cf, 0, [], none⟩ =
      some ⟨1384, toRegsOver [(dst1RegAt (tePc 6 2), .pred false), (dstRegAt 1378, .pred true),
        (2126, .bits 32 (BitVec.ofNat 64 ld))] regs, cf, 0, [], none⟩ := by
    dsimp only [Paths1.path_entry_303]
    pcc_loader [hlb]
  obtain ⟨path, hpath, t', hx', ha', hi'⟩ := sT_tail_post (s := .te 6 2) hp
    (regs := toRegsOver [(dst1RegAt (tePc 6 2), .pred false), (dstRegAt 1378, .pred true),
      (2126, .bits 32 (BitVec.ofNat 64 ld))] regs)
    (sT_start_over hst (by sT_fr)) (sT_tma_over htma (by sT_fr))
  exact PostS.lands (by simp [code, succ, hl, teNext, groupEnd])
    (Step.checkCodeTable_append Paths1.path_entry_303_ok hpath)
    ⟨t', (sT_execPath_append hx).trans hx', ha', hi'⟩

private theorem sT_te62 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m) {v : V}
    {k : Fin 2} : SAt (code p L g w) ⟨.te 6 2, v, k⟩ := by
  refine sT_te_site fun t inst ld hat => ?_
  rw [show dstRegAt (tePc 6 2) = 2126 by decide +kernel,
    show dst1RegAt (tePc 6 2) = 207 by decide +kernel]
  by_cases hl : laneOf L g = ld
  · have hlb : (laneOf L g == ld) = true := by simpa using hl
    obtain ⟨hpc, hft, hsub, hacc, hst, htma, h6, -⟩ := hat
    rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
    replace hpc : pc = 1377 := hpc
    replace hsub : sub = 0 := hsub
    replace hacc : acc = [] := hacc
    simp only at hft; subst hpc hsub hacc hft
    have hS := hst
    simp only [StartRegs, rStart_eq] at hS
    have hT := htma.1
    simp only [SetupRegs, rSetup_eq] at hT
    have h1143 := h6 rfl (by decide)
    rw [show dstRegAt 1369 = 1143 by decide +kernel] at h1143
    dsimp only at h1143
    rw [sT_next_set2 rfl]
    refine PostS.lands (d' := D.mk' (.tc 6 1) v)
      (by simp [code, succ, hl, teElected])
      (Step.checkCodeTable_append Paths1.path_entry_303_ok Paths1.path_entry_304_ok) ?_
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · dsimp only [Paths1.path_entry_303, Paths1.path_entry_304, List.cons_append,
        List.nil_append]
      pcc_loader [hlb, hS, hT, h1143]
    · sT_fin_c (tcPc 6 1), 7756, 2127, 1087
  · exact sT_te62_ne hp hat hl

/-! #### Site-family dispatchers -/

private theorem stepAt_te {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {tg : Fin 7} {e : Fin 3} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.te tg e, v, k⟩ := by
  fin_cases tg <;> fin_cases e
  · exact sT_te00
  · exact sT_te01
  · exact sT_te02
  · exact sT_te10
  · exact sT_te11
  · exact sT_te12
  · exact sT_te20
  · exact sT_te21
  · exact sT_te22
  · exact sT_te30
  · exact sT_te31
  · exact sT_te32
  · exact sT_te40
  · exact sT_te41
  · exact sT_te42
  · exact sT_te50
  · exact sT_te51
  · exact sT_te52
  · exact sT_te60
  · exact sT_te61
  · exact sT_te62 hp

private theorem stepAt_ta {p : Params} {L : Launch} {g w : Nat} {tg : Fin 7} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.ta tg, v, k⟩ := by
  fin_cases tg
  · exact sT_ta0
  · exact sT_ta1
  · exact sT_ta2
  · exact sT_ta3
  · exact sT_ta4
  · exact sT_ta5
  · exact sT_ta6

private theorem stepAt_tc {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {tg : Fin 7} {c : Fin 2} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.tc tg c, v, k⟩ := by
  fin_cases tg <;> fin_cases c
  · exact sT_tc00
  · exact sT_tc01
  · exact sT_tc10
  · exact sT_tc11
  · exact sT_tc20
  · exact sT_tc21
  · exact sT_tc30
  · exact sT_tc31
  · exact sT_tc40
  · exact sT_tc41
  · exact sT_tc50
  · exact sT_tc51
  · exact sT_tc60
  · exact sT_tc61 hp

private theorem stepAt_dw {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {kk : Fin 3} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.dw kk, v, k⟩ := by
  fin_cases kk
  · exact sT_dw0 hp
  · exact sT_dw1 hp
  · exact sT_dw2 hp

private theorem stepAt_dq {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m) {v : V}
    {k : Fin 2} : SAt (code p L g w) ⟨.dq, v, k⟩ := sT_dq hp

private theorem stepAt_de {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.de, v, k⟩ := sT_de

private theorem stepAt_da {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.da, v, k⟩ := sT_da

/-! ### 7.9 Top-level `stepAt` -/

/-- The strict step obligations of every site of `Ref/Loader.lean`. -/
private theorem stepAtS {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    (hg : g < L.threads) (d : D) : SAt (code p L g w) d := by
  rcases d with ⟨s, v, k⟩
  cases s with
  | setmax => exact stepAt_setmax
  | word sc => exact stepAt_word
  | down sc => exact stepAt_down hp
  | up sc j => exact stepAt_up hp
  | total sc => exact stepAt_total hp hg
  | vote l => exact stepAt_vote hp
  | pre l => exact stepAt_pre hp
  | tiles l => exact stepAt_tiles hp
  | q0 => exact stepAt_q0
  | q1 => exact stepAt_q1
  | uk => exact stepAt_uk
  | pgLd per it => exact stepAt_pgLd
  | pgSt per it => exact stepAt_pgSt
  | rwSt per it => exact stepAt_rwSt
  | slot per half => exact stepAt_slot hp
  | ptP per half it => exact stepAt_ptP hp
  | ptR per half it => exact stepAt_ptR hp
  | ptS per half it => exact stepAt_ptS
  | lw per half h => exact stepAt_lw hp
  | xl per half i => exact stepAt_xl hp
  | xh per half i => exact stepAt_xh hp
  | cp per half i c => exact stepAt_cp
  | commit per half => exact stepAt_commit
  | arrive per half => exact stepAt_arrive hp
  | tw tg => exact stepAt_tw hp
  | te tg e => exact stepAt_te hp
  | ta tg => exact stepAt_ta
  | tc tg c => exact stepAt_tc hp
  | dw kk => exact stepAt_dw hp
  | dq => exact stepAt_dq hp
  | de => exact stepAt_de
  | da => exact stepAt_da
  | exit => exact stepAt_exit_site

/-- **Per-site soundness of the loader machine** (every site of `Ref/Loader.lean`). -/
public theorem stepAt {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    (hg : g < L.threads) (d : D) : (code p L g w).StepAt d :=
  (stepAtS hp hg d).stepAt

/-- **The loader's steps are strict.** -/
public theorem stepFor {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    (hg : g < L.threads) (d : D) (e : Event) : (code p L g w).StepFor d e :=
  (stepAtS hp hg d).stepFor e

end
end PTX.Kernels.TmlFa4Fwd.Proof.Loader
