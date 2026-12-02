-- SPDX-License-Identifier: Apache-2.0
module

import Tactics.KernelRfl
public import Kernels.TmlFa4Fwd.Proof.Lib.CodeLookup

public import Kernels.TmlFa4Fwd.Proof.Ref.Loader
public import Kernels.TmlFa4Fwd.Assumptions.Transparency
import Kernels.TmlFa4Fwd.Proof.Cert.Shard0
public import Kernels.TmlFa4Fwd.Data.Shard0Code
import Kernels.TmlFa4Fwd.Proof.Cert.Shard1
public import Kernels.TmlFa4Fwd.Data.Shard1Code
import Kernels.TmlFa4Fwd.Proof.Cert.Shard6
public import Kernels.TmlFa4Fwd.Data.Shard6Code
import Kernels.TmlFa4Fwd.Proof.Cert.Regs
public import Lemmas.V5.Cert.ShardLookup
public import Lemmas.V5.Domain.LocalMem
public import Lemmas.V5.SiteStep.Sync
public import Lemmas.V5.SiteStep.Tma
public import Lemmas.V5.SiteStep.Mem
public import Lemmas.V5.Step.Combinators
import Tactics.PccClose
import Mathlib.Tactic.FinCases
public import Lemmas.V5.Cert.SymExec
public import Lemmas.V5.Cert.UnrollCheck

public section

namespace PTX.Kernels.TmlFa4Fwd.Proof.Loader
open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain PTX.V5.Cert PTX.V5.Arith PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.Epilogue (Scan)
open Cert

noncomputable section
set_option maxRecDepth 4096

/-! ## 1. Assumption transparency and shard lookup -/

theorem execLocalA_loader {L : Launch} {g : Nat} {t : TState} {op : Op}
    (hpc : t.pc < 1907) (hop : Assumptions.coreOp op = true) :
    execLocalA Assumptions.all L g t op = execLocal L g t op := by
  rw [Assumptions.execLocalA_all_eq_numeric, Assumptions.execLocalA_eq_nil _ hop]
  · rfl
  · intro hmem
    have hlt : ∀ pc ∈ Assumptions.swExp2Sites, 1907 ≤ pc := by decide
    exact Nat.not_lt.mpr (hlt t.pc hmem) hpc

theorem execPath_core_eq {L : Launch} {g : Nat} {path : List (Nat × Instr)} {t : TState}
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


/-- Instruction lookup in `Shard0` (0..191) or `Shard1` (192..1919). -/
@[expose] def s01Instr (pc : Nat) : Option Instr :=
  if pc < 192 then CodeLookup.shard0Instr pc
  else CodeLookup.shard1Instr pc

theorem s01_code {pc : Nat} {ins : Instr} (h : s01Instr pc = some ins) :
    kernel.code[pc]? = some ins := by
  unfold s01Instr at h
  split at h
  · exact shard_code Shard0.shardCode_ok ((CodeLookup.shard0Instr_eq pc) ▸ h)
  · exact shard_code Shard1.shardCode_ok ((CodeLookup.shard1Instr_eq pc) ▸ h)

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

theorem wrapAddr32_mod8 {x : BitVec 64} {off : Int}
    (hx : x.toNat % 8 = 0) (ho : (BitVec.ofInt 64 off).toNat % 8 = 0) :
    wrapAddr 32 x off % 8 = 0 := by
  simp only [wrapAddr, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, mod64_mod8, mod32_mod8]
  omega

theorem readBits_of_reg {L : Launch} {g w r : Nat} {t : TState} {x : BitVec 64}
    (hr : t.regs r = some (.bits w x)) :
    readBits L g t w (.reg r) = .ok (truncBits w x) := by
  simp [readBits, readReg, hr, bind, Except.bind, pure, Except.pure]

private theorem wrapAddr32_trunc (x : BitVec 64) (off : Int) :
    wrapAddr 32 (truncBits 32 x) off = wrapAddr 32 x off := by
  simp only [wrapAddr, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add]
  omega

theorem mbarLoc_mod8 {L : Launch} {g r : Nat} {t : TState} {x : BitVec 64} {off : Int}
    (hr : t.regs r = some (.bits 32 x)) (hal : wrapAddr 32 x off % 8 = 0) :
    mbarLoc L g t r off = .ok (smLoc L g x off) := by
  have htr : (truncBits 32 (truncBits 32 x + BitVec.ofInt 64 off)).toNat = wrapAddr 32 x off :=
    wrapAddr32_trunc x off
  simp only [mbarLoc, sharedEffAddr, effAddr, readReg, hr, readBits_of_reg hr, htr, bind,
    Except.bind, pure, Except.pure, smLoc]
  rw [ite_eq_left hal]

theorem sbW_mod8 {L : Launch} (h : L.sharedBase % 1024 = 0) : (sbW L).toNat % 8 = 0 := by
  simp only [sbW, BitVec.toNat_ofNat, mod64_mod8]; omega

theorem addi_mod8 {x : BitVec 64} {c : Int}
    (hx : x.toNat % 8 = 0) (hc : (i32 c).toNat % 8 = 0) :
    (addi x c).toNat % 8 = 0 := by
  simp only [addi, r32, i32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, mod64_mod8,
    mod32_mod8] at hc ⊢
  omega

theorem shl3_mod8 (s : BitVec 64) : (shl s 3).toNat % 8 = 0 := by
  have h3 : (i32 3).toNat = 3 := by decide
  show (if (i32 3).toNat ≥ 32 then (0 : BitVec 64)
    else truncBits 32 (r32 s <<< (i32 3).toNat)).toNat % 8 = 0
  rw [h3]
  simp only [show ¬ (3 ≥ 32) by decide, ↓reduceIte, truncBits, BitVec.toNat_ofNat,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, mod64_mod8, mod32_mod8]
  omega

theorem add32_mod8 {x y : BitVec 64} (hx : x.toNat % 8 = 0) (hy : y.toNat % 8 = 0) :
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

theorem fires_ld_global_or_ub {L : Launch} {g pc r d : Nat} {off : Int}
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

theorem fires_st_local_or_ub {L : Launch} {g pc r rs bw : Nat} {off : Int}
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

theorem fires_cpAsync_or_ub {L : Launch} {g pc db sb sz : Nat} {doff soff : Int}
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

theorem widenMbarScope_tml (pc : Nat) (m : Tmpl) :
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

theorem rStart_eq :
    dstRegAt 26 = 1061 ∧ dstRegAt 35 = 1062 ∧ dstRegAt 174 = 1072 ∧ dstRegAt 4 = 1663 ∧
    dstRegAt 25 = 2535 ∧ dstRegAt 18 = 7289 ∧ dstRegAt 17 = 7290 ∧ dstRegAt 16 = 7291 ∧
    dstRegAt 20 = 7292 ∧ dstRegAt 21 = 7293 ∧ dstRegAt 22 = 7294 ∧ dstRegAt 23 = 7295 ∧
    dstRegAt 5 = 7492 ∧ dstRegAt 3 = 7493 ∧ dstRegAt 2 = 7494 ∧ dstRegAt 1 = 7495 ∧
    dstRegAt 9 = 7496 ∧ dstRegAt 8 = 7497 ∧ dstRegAt 7 = 7498 ∧ dstRegAt 6 = 7499 ∧
    dstRegAt 12 = 7502 ∧ dstRegAt 13 = 7503 ∧ dstRegAt 15 = 7504 ∧ dstRegAt 14 = 7505 ∧
    dstRegAt 19 = 7506 := by
  decide +kernel

@[expose] def startRegList : List Nat :=
  [1061, 1062, 1072, 1663, 2535, 7289, 7290, 7291, 7292, 7293, 7294, 7295, 7492, 7493, 7494,
   7495, 7496, 7497, 7498, 7499, 7502, 7503, 7504, 7505, 7506]

theorem startRegs_frame {p : Params} {L : Launch} {g w : Nat} {t t' : TState}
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

theorem startRegs_over {p : Params} {L : Launch} {g w pc pc' sub : Nat}
    {regs : Nat → Option Value} {cf : Option Bool} {acc : List Value} {m : List (Nat × Value)}
    (h : StartRegs p L g w ⟨pc, regs, cf, sub, acc, none⟩)
    (hf : startRegList.all (freshFrom (m.map Prod.fst)) = true := by
      simp only [List.map_cons, List.map_nil]; decide +kernel) :
    StartRegs p L g w ⟨pc', toRegsOver m regs, cf, sub, acc, none⟩ :=
  startRegs_frame h fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp hf r hr)

theorem rSetup_eq :
    dstRegAt 387 = 1087 ∧ dstRegAt 385 = 1086 ∧ dstRegAt 291 = 7169 ∧ dstRegAt 178 = 7170 ∧
    dstRegAt 355 = 7296 ∧ dstRegAt 425 = 7299 ∧ dstRegAt 435 = 7300 ∧ dstRegAt 438 = 7301 ∧
    dstRegAt 462 = 1088 ∧ dstRegAt 475 = 1089 ∧ dstRegAt 476 = 1090 ∧ dstRegAt 477 = 121 ∧
    dstRegAt 478 = 1091 ∧ dstRegAt 479 = 1092 ∧ dstRegAt 481 = 1093 ∧ dstRegAt 482 = 1094 ∧
    dstRegAt 484 = 1095 ∧ dstRegAt 485 = 7302 ∧ dstRegAt 357 = 1081 ∧ dstRegAt 359 = 1082 ∧
    dstRegAt 366 = 1083 ∧ dstRegAt 370 = 1084 ∧ dstRegAt 180 = 1073 ∧ dstRegAt 193 = 64 := by
  decide +kernel

@[expose] def setupRegList : List Nat :=
  [1087, 1086, 7169, 7170, 7296, 7299, 7300, 7301, 1088, 1089, 1090, 121, 1091, 1092, 1093,
   1094, 1095, 7302, 1081, 1082, 1083, 1084, 1073, 64]

theorem setupRegs_frame {p : Params} {L : Launch} {g : Nat} {v : V} {t t' : TState}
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

theorem setupRegs_over {p : Params} {L : Launch} {g pc pc' sub : Nat} {v : V}
    {regs : Nat → Option Value} {cf : Option Bool} {acc : List Value} {m : List (Nat × Value)}
    (h : SetupRegs p L g v ⟨pc, regs, cf, sub, acc, none⟩)
    (hf : setupRegList.all (freshFrom (m.map Prod.fst)) = true := by
      simp only [List.map_cons, List.map_nil]; decide +kernel) :
    SetupRegs p L g v ⟨pc', toRegsOver m regs, cf, sub, acc, none⟩ :=
  setupRegs_frame h fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp hf r hr)

theorem szReady_frame {k lim : Nat} {len : BitVec 64} {t t' : TState}
    (h : SzReady k len lim t)
    (heq : ∀ j : Fin 16, j.val < lim →
      t'.regs (cpAsyncSzAt (cpPc k j)) = t.regs (cpAsyncSzAt (cpPc k j))) :
    SzReady k len lim t' :=
  fun j hj => (heq j hj).trans (h j hj)

theorem szReady_extend {k : Nat} {len : BitVec 64} {i : Fin 16} {t t' : TState}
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

theorem fin2_all {N M : Nat} {f : Fin N → Fin M → Bool}
    (h : (List.finRange N).all (fun i => (List.finRange M).all (f i)) = true)
    (i : Fin N) (j : Fin M) : f i j = true :=
  List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_finRange i)) j (List.mem_finRange j)

theorem fin3_all {N M K : Nat} {f : Fin N → Fin M → Fin K → Bool}
    (h : (List.finRange N).all (fun i => (List.finRange M).all
      (fun j => (List.finRange K).all (f i j))) = true)
    (i : Fin N) (j : Fin M) (k : Fin K) : f i j k = true :=
  List.all_eq_true.mp (fin2_all h i j) k (List.mem_finRange k)

@[expose] def pkFin (per : Per) (half : Bool) : Fin 6 :=
  ⟨pk per half, by cases per <;> cases half <;> decide⟩

private def scanFin : Scan → Fin 4
  | .first => 0 | .loop => 1 | .second => 2 | .loop2 => 3

private theorem localBase_mod4 {L : Launch} (h : L.localBase % 32 = 0) (c : Nat) :
    (L.localBase + c) % 2 ^ 64 % 4 = c % 4 := by omega

theorem localBase_mod8 {L : Launch} (h : L.localBase % 32 = 0) (c : Nat) :
    (L.localBase + c) % 2 ^ 64 % 8 = c % 8 := by omega

private theorem add64_ofNat_w (a b : Nat) :
    add64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [add64, r64, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add]
  omega

private theorem shl64_2_fin2 (j : Fin 2) :
    shl64 (m64 (j.val : Int)) 2 = BitVec.ofNat 64 (4 * j.val) := by
  fin_cases j <;> decide

theorem wrap64_zero_ofNat (n : Nat) :
    wrapAddr 64 (BitVec.ofNat 64 n) 0 = n % 2 ^ 64 := by
  simp [wrapAddr, truncBits]

theorem wrap64_eight_ofNat (n : Nat) :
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

theorem xl_xh_chk : (List.finRange 6).all (fun pkf => (List.finRange 16).all (fun i' =>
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

theorem commit_chk : (List.finRange 6).all (fun pkf =>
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

theorem lw_chk : (List.finRange 6).all (fun pkf => (List.finRange 2).all (fun h =>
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

theorem wait_par_reg_eq :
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
public theorem shapeProof {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m) :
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

theorem inv_k0 {p : Params} {L : Launch} {g w : Nat} {s : Site} {v : V} {k : Fin 2}
    (hinv : (code p L g w).inv ⟨s, v, k⟩) (hnot : ¬ s.midOk k) : k = 0 := by
  rcases hinv with h | h
  · exact h
  · exact (hnot h).elim

theorem setReg_regs_ne {t : TState} {d r : Nat} {val : Value} (hne : r ≠ d) :
    (setReg t d val).regs r = t.regs r := by
  simp [setReg, hne]

theorem setReg_regs_eq {t : TState} {d : Nat} {val : Value} :
    (setReg t d val).regs d = some val := by
  simp [setReg]

theorem next_regs (t : TState) : (PTX.next t).regs = t.regs := rfl

private theorem startRegs_of_ne {p : Params} {L : Launch} {g w : Nat} {t t' : TState}
    (h : StartRegs p L g w t) (heq : ∀ r ∈ startRegList, t'.regs r = t.regs r) :
    StartRegs p L g w t' := startRegs_frame h heq

private theorem setupRegs_of_ne {p : Params} {L : Launch} {g : Nat} {v : V} {t t' : TState}
    (h : SetupRegs p L g v t) (heq : ∀ r ∈ setupRegList, t'.regs r = t.regs r) :
    SetupRegs p L g v t' := setupRegs_frame h heq

@[expose] def packetFixedRegs : List Nat :=
  startRegList ++ setupRegList ++
  ([371, 374, 538, 541, 675, 803, 906, 907, 912, 913, 916, 926, 958, 991, 995, 1001,
    1140, 1204, 1227, 1233, 1237, 1354, 1428, 1467, 1605, 1609, 1387, 1389, 1390,
    1394, 1395, 1396, 1397, 1459, 1463, 1142, 1607].map dstRegAt)

theorem ringRegs_frame {v : V} {t t' : TState} (h : RingRegs v t)
    (heq : ∀ r ∈ packetFixedRegs, t'.regs r = t.regs r) : RingRegs v t' :=
  ⟨(heq _ (by simp [packetFixedRegs])).trans h.1, (heq _ (by simp [packetFixedRegs])).trans h.2⟩

theorem warmRegs_frame {L : Launch} {g w : Nat} {v : V} {t t' : TState}
    (h : WarmRegs L g w v t)
    (heq : ∀ r ∈ packetFixedRegs, t'.regs r = t.regs r) : WarmRegs L g w v t' := by
  obtain ⟨h1, h2, h3, hr, h4, h5, h6, h7, h8⟩ := h
  exact ⟨(heq _ (by simp [packetFixedRegs])).trans h1, (heq _ (by simp [packetFixedRegs])).trans h2,
    (heq _ (by simp [packetFixedRegs])).trans h3, ringRegs_frame hr heq,
    (heq _ (by simp [packetFixedRegs])).trans h4, (heq _ (by simp [packetFixedRegs])).trans h5,
    (heq _ (by simp [packetFixedRegs])).trans h6, (heq _ (by simp [packetFixedRegs])).trans h7,
    (heq _ (by simp [packetFixedRegs])).trans h8⟩

theorem steadyRegs_frame {p : Params} {L : Launch} {g : Nat} {v : V} {t t' : TState}
    (h : SteadyRegs p L g v t)
    (heq : ∀ r ∈ packetFixedRegs, t'.regs r = t.regs r) : SteadyRegs p L g v t' := by
  obtain ⟨h1, hr, h2, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨(heq _ (by simp [packetFixedRegs])).trans h1, ringRegs_frame hr heq,
    (heq _ (by simp [packetFixedRegs])).trans h2,
    (heq _ (by simp [packetFixedRegs])).trans h4, (heq _ (by simp [packetFixedRegs])).trans h5,
    (heq _ (by simp [packetFixedRegs])).trans h6, (heq _ (by simp [packetFixedRegs])).trans h7,
    (heq _ (by simp [packetFixedRegs])).trans h8, (heq _ (by simp [packetFixedRegs])).trans h9,
    (heq _ (by simp [packetFixedRegs])).trans h10⟩

theorem steadyRowRegs_frame {L : Launch} {g : Nat} {t t' : TState}
    (h : SteadyRowRegs L g t)
    (heq : ∀ r ∈ packetFixedRegs, t'.regs r = t.regs r) : SteadyRowRegs L g t' :=
  ⟨(heq _ (by simp [packetFixedRegs])).trans h.1, (heq _ (by simp [packetFixedRegs])).trans h.2⟩

theorem packetRegs_frame {p : Params} {L : Launch} {g w : Nat} {v : V}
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

theorem execPath_one_local {L : Launch} {g pc : Nat} {op : Op} {t t' : TState}
    (hpc : t.pc = pc) (hfl : t.fault = none) (hloc : op.isLocal = true)
    (hcore : Assumptions.coreOp op = true) (hlt : pc < 1907)
    (heval : execLocal L g t op = .ok t') :
    execPath Assumptions.all L g [(pc, ⟨none, op⟩)] t = some t' := by
  have hstep : execInstr Assumptions.all L g ⟨none, op⟩ t = some t' := by
    simp only [execInstr, hfl, hloc, ↓reduceIte, guardHolds, pure, Except.pure,
      execLocalA_loader (hpc ▸ hlt) hcore, heval]
  simp only [execPath, hpc, ↓reduceIte, hstep, Option.bind_some]

theorem execPath_cons_local {L : Launch} {g pc : Nat} {op : Op} {rest : List (Nat × Instr)}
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

structure SAt {L : Launch} {g : Nat} (C : SiteMachine .deferred kernel Assumptions.all L g)
    (d : C.D) : Prop where
  site : C.inv d → ∃ ins, kernel.code[C.pc d]? = some ins ∧ ins.op.isLocal = false ∧
    C.guardOk d ins.guard
  step : ∀ {t e u} ins, C.AtD d t → C.inv d → kernel.code[C.pc d]? = some ins →
    Fires (C.pc d) (eventTmpl Assumptions.all L g t ins.op) e (some u) →
    (C.next d e = some none ∨
      ∃ d' t', C.next d e = some (some d') ∧
        Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' ∧ C.AtD d' t' ∧ C.inv d') ∨
    (C.next d e = none ∧ UbEnd kernel Assumptions.all L g u)

theorem SAt.stepAt {L : Launch} {g : Nat}
    {C : SiteMachine .deferred kernel Assumptions.all L g} {d : C.D} (h : SAt C d) :
    C.StepAt d where
  site := h.site
  step := fun ins ha hi hc hf => by
    rcases h.step ins ha hi hc hf with (hn | ⟨d', t', hn, hl, ha', hi'⟩) | hd
    · exact .inl (.inl hn)
    · exact .inl (.inr ⟨d', t', hn, hl, .inl ⟨ha', hi'⟩⟩)
    · exact .inr hd

theorem SAt.stepFor {L : Launch} {g : Nat}
    {C : SiteMachine .deferred kernel Assumptions.all L g} {d : C.D} (h : SAt C d) (e : Event) :
    C.StepFor d e :=
  fun ins ha hi hc hf => h.step ins ha hi hc hf

section PostS
variable {L : Launch} {g : Nat} {C : SiteMachine .deferred kernel Assumptions.all L g}
  {d d' : C.D} {e : Event} {u : TState} {ins : Instr} {path : List (Nat × Instr)}

@[expose] def PostS (C : SiteMachine .deferred kernel Assumptions.all L g) (d : C.D) (e : Event)
    (u : TState) : Prop :=
  C.next d e = some none ∨
  (∃ d' path t', C.next d e = some (some d') ∧ checkCodeTable kernel path ∧
    execPath Assumptions.all L g path u = some t' ∧ C.AtD d' t' ∧ C.inv d') ∨
  (C.next d e = none ∧ UbEnd kernel Assumptions.all L g u)

theorem PostS.stop (h : C.next d e = some none) : PostS C d e u := .inl h

theorem PostS.lands (hn : C.next d e = some (some d')) (ht : checkCodeTable kernel path)
    (hl : Step.Lands C path d' u) : PostS C d e u := by
  obtain ⟨t', hx, ha, hi⟩ := hl
  exact .inr (.inl ⟨d', path, t', hn, ht, hx, ha, hi⟩)

theorem PostS.here (hn : C.next d e = some (some d')) (ha : C.AtD d' u) (hi : C.inv d') :
    PostS C d e u :=
  .lands (path := []) hn checkCodeTable_nil ⟨u, rfl, ha, hi⟩

theorem PostS.dead (hn : C.next d e = none) (hd : UbEnd kernel Assumptions.all L g u) :
    PostS C d e u :=
  .inr (.inr ⟨hn, hd⟩)

theorem PostS.fault {f : Fault} (hn : C.next d e = none) (hf : u.fault = some f) :
    PostS C d e u :=
  .dead hn ⟨u, f, .refl, Step.out_fault hf⟩

theorem sAt_of_post (hcode : kernel.code[C.pc d]? = some ins)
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

theorem not_mem_of_contains_false {l : List Nat} {x : Nat} (h : l.contains x = false) :
    x ∉ l := by
  intro hm
  have : l.contains x = true := List.contains_iff_mem.mpr hm
  rw [this] at h
  cases h
theorem execPath_cons_bra_taken {L : Launch} {g pc tgt : Nat} {gd : Option (Nat × Bool)}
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
theorem execPath_one_bra_taken {L : Launch} {g pc tgt : Nat} {gd : Option (Nat × Bool)}
    {u : Bool} {t : TState} (hpc : t.pc = pc) (hft : t.fault = none) (hlt : pc < 1907)
    (hgd : guardHolds t gd = .ok true) :
    execPath Assumptions.all L g [(pc, ⟨gd, .bra tgt u⟩)] t = some { t with pc := tgt } :=
  execPath_cons_bra_taken hpc hft hlt hgd rfl
theorem execPath_cons_guard_false {L : Launch} {g pc : Nat} {ins : Instr}
    {rest : List (Nat × Instr)} {t t' : TState}
    (hpc : t.pc = pc) (hft : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hgd : guardHolds t ins.guard = .ok false)
    (hrest : execPath Assumptions.all L g rest (PTX.next t) = some t') :
    execPath Assumptions.all L g ((pc, ins) :: rest) t = some t' := by
  rcases t with ⟨tpc, regs, cf, sub, acc, fault⟩
  simp only at hpc hft hsub hacc; subst hpc hft hsub hacc
  simp only [execPath, ↓reduceIte, execInstr, hgd, PTX.skip, Option.bind]
  simpa [PTX.next] using hrest
theorem ptAux_frame {p : Params} {L : Launch} {g w : Nat} {v : V} {per : Per} {half : Bool}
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
theorem sA_execPath_next_setReg {L : Launch} {g r : Nat} {v : Value}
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
theorem sA_shfl_site {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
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
theorem sA_if_pos {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by split_ifs; rfl
theorem sA_if_neg {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by split_ifs; rfl

theorem sA_regs0 :
    dstRegAt 180 = 1073 ∧ dstRegAt 178 = 7170 ∧ dstRegAt 193 = 64 ∧ dstRegAt 185 = 7511 ∧
    dstRegAt 205 = 7136 ∧ dstRegAt 231 = 1075 ∧ dstRegAt 239 = 1077 ∧ dstRegAt 233 = 7160 ∧
    dstRegAt 229 = 7165 ∧ dstRegAt 244 = 7513 ∧ dstRegAt 1744 = 7145 ∧ dstRegAt 1749 = 7858 ∧
    dstRegAt 1765 = 7137 ∧ dstRegAt 1791 = 1173 ∧ dstRegAt 1799 = 1175 ∧ dstRegAt 1793 = 7185 ∧
    dstRegAt 1789 = 7190 ∧ dstRegAt 1804 = 7860 := by
  decide +kernel
theorem sA_regs1 :
    dstRegAt 182 = 7159 ∧ dstRegAt 241 = 7161 ∧ dstRegAt 246 = 76 ∧ dstRegAt 1746 = 7184 ∧
    dstRegAt 1801 = 7186 ∧ dstRegAt 1806 = 243 ∧ dstRegAt 192 = 7162 ∧ dstRegAt 209 = 1716 ∧
    dstRegAt 213 = 1719 ∧ dstRegAt 217 = 1722 ∧ dstRegAt 221 = 1725 ∧ dstRegAt 225 = 7163 ∧
    dstRegAt 263 = 82 ∧ dstRegAt 264 = 83 ∧ dstRegAt 265 = 84 ∧ dstRegAt 266 = 85 ∧
    dstRegAt 267 = 86 ∧ dstRegAt 270 = 1737 := by
  decide +kernel
theorem sA_regs2 :
    dstRegAt 273 = 1740 ∧ dstRegAt 276 = 1743 ∧ dstRegAt 279 = 1746 ∧ dstRegAt 1766 = 235 ∧
    dstRegAt 1767 = 236 ∧ dstRegAt 1768 = 237 ∧ dstRegAt 1769 = 238 ∧ dstRegAt 1770 = 239 ∧
    dstRegAt 1753 = 7187 ∧ dstRegAt 1773 = 2248 ∧ dstRegAt 1776 = 2251 ∧ dstRegAt 1779 = 2254 ∧
    dstRegAt 1782 = 2257 ∧ dstRegAt 1785 = 7188 ∧ dstRegAt 1823 = 249 ∧ dstRegAt 1824 = 250 ∧
    dstRegAt 1825 = 251 ∧ dstRegAt 1826 = 252 := by
  decide +kernel
theorem sA_regs3 :
    dstRegAt 1827 = 253 ∧ dstRegAt 1830 = 2269 ∧ dstRegAt 1833 = 2272 ∧ dstRegAt 1836 = 2275 ∧
    dstRegAt 1839 = 2278 ∧ dstRegAt 371 = 7179 ∧ dstRegAt 374 = 7180 ∧ dstRegAt 296 = 89 ∧
    dstRegAt 294 = 1079 ∧ dstRegAt 372 = 7192 ∧ dstRegAt 1854 = 256 ∧ dstRegAt 1862 = 258 ∧
    mbarAddrAt 1866 = 2288 := by
  decide +kernel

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

theorem sA_execPath_cons_selp {L : Launch} {g pc pc0 sub d p : Nat} {a b : Opnd}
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

theorem sA_natCast_ne (a b : Nat) : ((a : Int) ≠ (b : Int)) ↔ (a ≠ b) :=
  not_congr Int.ofNat_inj

theorem sA_mod32_mod64 (n : Nat) :
    n % 4294967296 % 18446744073709551616 = n % 4294967296 :=
  Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))

theorem sA_trunc32_idem (x : BitVec 64) :
    truncBits 32 (truncBits 32 x) = truncBits 32 x := by
  simp [truncBits]

theorem sA_execPath_ite_true {A : List Assumption} {L : Launch} {g : Nat}
    {path : List (Nat × Instr)} {c : Prop} [Decidable c] {t1 t2 : TState} {r : Option TState}
    (hc : c) (h : execPath A L g path t1 = r) :
    execPath A L g path (if c then t1 else t2) = r := by
  rw [sA_if_pos hc]; exact h

theorem sA_execPath_ite_false {A : List Assumption} {L : Launch} {g : Nat}
    {path : List (Nat × Instr)} {c : Prop} [Decidable c] {t1 t2 : TState} {r : Option TState}
    (hc : ¬c) (h : execPath A L g path t2 = r) :
    execPath A L g path (if c then t1 else t2) = r := by
  rw [sA_if_neg hc]; exact h

theorem sA_toSigned32_mod (n : Nat) :
    toSigned 32 (BitVec.ofNat 64 (n % 4294967296)) = toSigned 32 (BitVec.ofNat 64 n) := by
  simp only [toSigned, BitVec.toNat_ofNat, Nat.reducePow, sA_mod32_mod64]
  have h : n % 18446744073709551616 % 4294967296 = n % 4294967296 := by
    rw [Nat.mod_mod_of_dvd _ (by decide)]
  simp only [Nat.mod_mod, h]

theorem sA_toSigned32_trunc (x : BitVec 64) :
    toSigned 32 (truncBits 32 x) = toSigned 32 x := by
  simp only [toSigned, truncBits, BitVec.toNat_ofNat, Nat.reducePow, sA_mod32_mod64, Nat.mod_mod]

theorem sA_not_le_32_24 : ¬(32 ≤ 24) := by decide

theorem sA_not_ge_24_32 : ¬(24 ≥ 32) := by decide

theorem sA_min_31_32 : min 31 32 = 31 := rfl

theorem sA_min_8_32 : min 8 32 = 8 := rfl

theorem sA_min_beq_max : (IntOp.min false == IntOp.max false) = false := rfl

theorem sA_execPath_cons_ldparam {L : Launch} {g pc pc0 sub d : Nat} {a : MemAccess}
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


/-- Every register read by `TmaRegsAt` for some group. -/
@[expose] def sT_U : List Nat :=
  packetFixedRegs ++ [dstRegAt 1142] ++
  (List.finRange 16).map (fun j => cpAsyncSzAt (cpPc 0 j)) ++
  (List.finRange 16).map (fun j => cpAsyncSzAt (cpPc 2 j)) ++
  (List.finRange 7).map (fun i => mbarAddrAt (twPc i)) ++
  (List.finRange 4).map (fun i => mbarParAt (twPc ⟨i.val, by omega⟩)) ++
  [cpTensorBarAt (tcPc 1 0), cpTensorBarAt (tcPc 4 0), cpTensorBarAt (tcPc 6 0)]

theorem sT_tma_frame {p : Params} {L : Launch} {g w : Nat} {v : V} {tg : Fin 7}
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

theorem sT_next_set2 {t : TState} (hf : t.fault = none) (a b : Nat) (x y : Value) :
    PTX.next (setReg (setReg t a x) b y) =
      ⟨t.pc + 1, toRegsOver (insReg b y (insReg a x [])) t.regs, t.cf, t.sub, t.acc, none⟩ := by
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only at hf; subst hf
  have h0 : regs = toRegsOver [] regs := by funext r; rfl
  simp only [PTX.next, setReg]
  conv => lhs; rw [h0]
  rw [update_toRegsOver, update_toRegsOver]

theorem sT_start_over {p : Params} {L : Launch} {g w : Nat} {t : TState} {pc' sub' : Nat}
    {cf' : Option Bool} {acc' : List Value} {m : List (Nat × Value)}
    (h : StartRegs p L g w t)
    (hf : startRegList.all (freshFrom (m.map Prod.fst)) = true) :
    StartRegs p L g w ⟨pc', toRegsOver m t.regs, cf', sub', acc', none⟩ :=
  startRegs_frame h fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp hf r hr)

theorem sT_tma_over {p : Params} {L : Launch} {g w : Nat} {v : V} {tg : Fin 7} {t : TState}
    {pc' sub' : Nat}
    {cf' : Option Bool} {acc' : List Value} {m : List (Nat × Value)}
    (h : TmaRegsAt p L g w v tg t)
    (hf : sT_U.all (freshFrom (m.map Prod.fst)) = true) :
    TmaRegsAt p L g w v tg ⟨pc', toRegsOver m t.regs, cf', sub', acc', none⟩ :=
  sT_tma_frame h fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp hf r hr)

theorem sT_mask_bits {L : Launch} {g : Nat} {t : TState} :
    readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := by
  pcc_close [readBits, truncBits, pure, Except.pure]

theorem sT_elect_member {L : Launch} {g : Nat} :
    electMember (BitVec.ofNat 64 (2 ^ 32 - 1)).toNat (laneOf L g) := by
  have hl : laneOf L g < 32 := Nat.mod_lt _ (by decide)
  refine ⟨hl, ?_⟩
  have h : (BitVec.ofNat 64 (2 ^ 32 - 1)).toNat = 2 ^ 32 - 1 := by decide
  rw [h, Nat.testBit_two_pow_sub_one]
  simpa using hl

theorem sT_te_chk : (List.finRange 7).all (fun tg => (List.finRange 3).all (fun e =>
    match s01Instr (tePc tg e) with
    | some ⟨none, .warp ⟨.elect, none, [some _, some _], [], some (.imm (-1))⟩⟩ => true
    | _ => false)) = true := by decide +kernel

/-- An `elect` site `te tg ei` reduces to its post-event obligation. -/
theorem sT_te_site {p : Params} {L : Launch} {g w : Nat} {tg : Fin 7} {ei : Fin 3} {v : V}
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

theorem sT_cpTensor_cont {L : Launch} {g pc dreg mbar : Nat}
    {doff moff : Int} {groupTwo : Bool} {mapOp : Opnd} {cs : List Opnd}
    {hint : Option Opnd} {mode : TensorMode} {t u : TState} {e : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.cpTensor false groupTwo dreg doff mapOp cs mbar moff none mode hint)) e (some u)) :
    u = PTX.next t := by
  simp only [eventTmpl, tensorTmpl, tensorLoadCopy, bind, Except.bind, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at hf
  repeat' split at hf
  all_goals simp_all [ofExec, Fires]

theorem sT_tc_site {p : Params} {L : Launch} {g w : Nat} {tg : Fin 7} {c : Fin 2} {v : V}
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

theorem sT_dwR : dstRegAt 1862 = 258 ∧ dstRegAt 372 = 7192 ∧ dstRegAt 371 = 7179 ∧
    dstRegAt 374 = 7180 ∧ mbarAddrAt 1866 = 2288 ∧ mbarAddrAt 1877 = 2289 ∧
    mbarParAt 1877 = 2290 ∧ dstRegAt 1871 = 2296 ∧ mbarAddrAt 1888 = 2291 ∧
    mbarParAt 1888 = 2292 ∧ mbarAddrAt 1893 = 2305 ∧ mbarTxAt 1900 = 2307 := by
  decide +kernel

theorem sT_param19 : param 19 =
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

theorem sT_lParam19 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) :
    L.params "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
      ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensor\
      ptrbf16gmemalign16o1i64div8_0_param_19" = some (BitVec.ofNat 64 p.batch) := by
  rw [← sT_param19]; exact (hp.values (19, p.batch) (by simp [Params.scalarWords])).2

theorem sT_scanR : dstRegAt 180 = 1073 ∧ dstRegAt 193 = 64 ∧ dstRegAt 1744 = 7145 ∧
    dstRegAt 1746 = 7184 ∧ dstRegAt 1749 = 7858 := by
  decide +kernel

theorem sT_setup_lane {p : Params} {L : Launch} {g : Nat} {v : V} {t : TState}
    (h : SetupRegs p L g v t) :
    t.regs 1073 = some (w32 (laneW L g)) ∧ t.regs 64 = some (.pred (skipFirst p L g)) := by
  simp only [SetupRegs, rSetup_eq] at h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h1, h2⟩ := h
  exact ⟨h1, h2⟩

/-- `ScanRegs .second` after the `1744..` pass-start prologue. -/
theorem sT_scan2 {p : Params} {L : Launch} {g : Nat} {v : V} {c : SchedD} {pc pc' : Nat}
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

theorem sT_ring_over {v : V} {pc' : Nat} {regs : Nat → Option Value} {cf : Option Bool}
    {m : List (Nat × Value)} (h1 : regs 7179 = some (w32 v.slot))
    (h2 : regs 7180 = some (w32 v.par))
    (hf : ([7179, 7180] : List Nat).all (freshFrom (m.map Prod.fst)) = true) :
    RingRegs v ⟨pc', toRegsOver m regs, cf, 0, [], none⟩ := by
  refine ⟨?_, ?_⟩
  · rw [sT_dwR.2.2.1]
    exact (toRegsOver_of_fresh (List.all_eq_true.mp hf 7179 (by simp))).trans h1
  · rw [sT_dwR.2.2.2.1]
    exact (toRegsOver_of_fresh (List.all_eq_true.mp hf 7180 (by simp))).trans h2

theorem sT_sR : dstRegAt 1354 = 7181 ∧ dstRegAt 907 = 1116 ∧ dstRegAt 1396 = 1144 ∧
    dstRegAt 1397 = 1145 ∧ dstRegAt 1387 = 1146 ∧ dstRegAt 1389 = 1147 ∧
    dstRegAt 1390 = 2130 ∧ dstRegAt 1394 = 7763 ∧ dstRegAt 1395 = 7781 ∧ dstRegAt 1401 = 11 ∧
    dstRegAt 1399 = 7182 ∧ dstRegAt 1398 = 1148 ∧ dstRegAt 1403 = 1149 ∧ dstRegAt 1410 = 1150 ∧
    dstRegAt 1412 = 7183 ∧ dstRegAt 1417 = 7766 ∧ dstRegAt 1418 = 7767 ∧
    dstRegAt 1415 = 7765 := by
  decide +kernel


theorem sT_arrive_cont {L : Launch} {g pc base : Nat} {off : Int} {tx count : Opnd}
    {rel : Bool} {sc : MbarScope} {st : Option Nat} {t u : TState} {e : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.mbarArrive base off tx count false rel sc st)) e (some u)) :
    u = PTX.next (mbarStateDest t st) := by
  simp only [eventTmpl, tmaTmpl, widenMbarScope_tml, bind, Except.bind, pure, Except.pure,
    Bool.false_eq_true, ↓reduceIte] at hf
  repeat' split at hf
  all_goals simp_all [ofExec, Fires]

theorem sT_start_upd {p : Params} {L : Launch} {g w : Nat} {pc : Nat}
    {regs : Nat → Option Value} {cf : Option Bool} {st : Nat} (hst : st ∉ startRegList)
    (h : StartRegs p L g w ⟨pc, regs, cf, 0, [], none⟩) :
    StartRegs p L g w ⟨pc, Function.update regs st none, cf, 0, [], none⟩ :=
  startRegs_frame h fun r hr => Function.update_of_ne (fun h => hst (by rw [← h]; exact hr)) _ _

end
end PTX.Kernels.TmlFa4Fwd.Proof.Loader
