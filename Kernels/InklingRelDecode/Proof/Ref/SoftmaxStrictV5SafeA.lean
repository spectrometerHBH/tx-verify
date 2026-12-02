-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.SiteStep.Sync
public import Lemmas.V5.SiteStep.Tma
public import Lemmas.V5.SiteStep.Mem
public import Lemmas.V5.SiteStep.Tc
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrictV5Even
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrictV5Facts
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxV5Sites

/-! ## Ref.SoftmaxStrictV5SafeA -/

section

public section

/-! # Templates of the softmax's events that are not undefined behaviour (pure V5)

The launch facts the softmax's events need (`SoftLaunch`), the warp's lane group a broadcast word
names (`Names`), and the event templates of the instruction shapes of the softmax's sites that
are not undefined behaviour given the registers they read: the global bias loads through an even
64-bit word, the full-mask shuffles of a four-byte word, the mbarrier polls and arrival, the
named barriers, the Tensor Memory loads and stores, and the shared word store and load. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert

noncomputable section

/-- The launch facts the softmax's events need. -/
structure SoftLaunch (L : Launch) : Prop where
  block : L.block % 32 = 0
  align : L.sharedBase % 1024 = 0
  room : L.sharedBase + 213344 ≤ 2 ^ 32

/-- The warp's lane group: the broadcast word selects the warp's lane quarter. -/
@[expose] def Names (L : Launch) (g : Nat) (v : Value) : Prop :=
  Ref.Softmax.offOf v = g % L.block / 32 % 4 * 2 ^ 21

variable {L : Launch} {g : Nat} {t : TState} {ins : Instr}

theorem offOf_names {v : Value} (h : Names L g v) :
    Ref.Softmax.offOf v = g % L.block / 32 % 4 * 2 ^ 21 := h

/-- A word whose low two bits are the warp's quarter names it. -/
theorem names_b32 {x : Nat} (hx : x % 4 = g % L.block / 32 % 4) : Names L g (b32 x) := by
  simp only [Names, Ref.Softmax.offOf, Softmax.Control.bitsOf, b32, Option.getD_some,
    BitVec.toNat_ofNat]
  have : x % 2 ^ 64 % 4 = x % 4 := Nat.mod_mod_of_dvd _ (by decide)
  omega

theorem u32_lt {n : Nat} (h : n < 2 ^ 32) : Ref.Softmax.u32 n = b32 n := by
  simp only [Ref.Softmax.u32, Nat.mod_eq_of_lt h]

/-! ## Register facts from the typed invariant -/

theorem tag_of {pc r : Nat} {tg : VTag} (hT : TabOk pc t) (h : tagAt r pc = some tg) :
    ∃ v, t.regs r = some v ∧ tg.sat v := hT r tg h

theorem fd_bytes {v : Value} (h : (VTag.floatData .f32).sat v) : v.bytes = 4 := by
  rcases h with ⟨h, -⟩ | rfl
  · exact h
  · rfl

theorem b32_bytes {v : Value} (h : (VTag.bits 32).sat v) : v.bytes = 4 := by
  obtain ⟨x, rfl⟩ := h
  rfl

/-- A register of a four-byte tag: `.f32` data, a 32-bit word or four data bytes. -/
@[expose] def tag4 : Option VTag → Bool
  | some (.floatData .f32) | some (.bits 32) | some (.dat 4) => true
  | _ => false

theorem tag4_ok {pc r : Nat} (hT : TabOk pc t) (h : tag4 (tagAt r pc) = true) :
    ∃ v, t.regs r = some v ∧ v.bytes = 4 := by
  unfold tag4 at h
  split at h
  · rename_i hk
    obtain ⟨v, hv, hs⟩ := tag_of hT hk
    exact ⟨v, hv, fd_bytes hs⟩
  · rename_i hk
    obtain ⟨v, hv, hs⟩ := tag_of hT hk
    exact ⟨v, hv, b32_bytes hs⟩
  · rename_i hk
    obtain ⟨v, hv, hs⟩ := tag_of hT hk
    exact ⟨v, hv, hs.1⟩
  · cases h

/-! ## Global bias loads -/

/-- The code at `pc` is a weak 16-bit global load into one register through register `base`. -/
@[expose] def gld16 (pc base : Nat) : Bool :=
  match kernel.code[pc]? with
  | some ⟨_, .mem a⟩ =>
    a.rule == some .threadAccess && a.locSpace? == some .global &&
      a.addr.base == .reg base 64 && a.kind == .load && a.sem == .weak && a.nc == false &&
      a.addr.off == 0 && a.regs.length == 1 && a.elem.width == 16
  | _ => false

/-- **A 16-bit global load through an even 64-bit word is not undefined behaviour.** -/
theorem gld16_ok {pc base : Nat} (hc : kernel.code[pc]? = some ins) (h : gld16 pc base = true)
    (hsub : t.sub = 0) (he : EvenReg t base) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  unfold gld16 at h
  rw [hc] at h
  split at h
  · rename_i gd a hins
    obtain rfl := Option.some.inj hins
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
    obtain ⟨d, hd⟩ := List.length_eq_one_iff.mp h8
    obtain ⟨x, hx, hev⟩ := he
    have hr : t.regs base = some (b64 x.toNat) := by
      rw [hx]; simp [b64]
    rw [tmpl_load_global (A := Assumptions.all) (L := L) (g := g) hc hc h1 h2 h3 h4 h5 h6 h7 hd
      hsub hr x.isLt (by rw [h9]; decide) (by rw [h9]; omega)]
    intro h; cases h
  · cases h

/-! ## Shuffles, barriers, polls and the arrival -/

theorem mask_full : readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := by
  simp only [readBits, pure, Except.pure, Except.ok.injEq]
  decide

/-- **A full-mask shuffle of a four-byte word is not undefined behaviour.** -/
theorem shfl_ok {pc : Nat} {gd : Option (Nat × Bool)} {m : ShflMode} {d r : Nat} {b c : Opnd}
    {bv cv : BitVec 64} {v : Value} (hb32 : L.block % 32 = 0) (hc : kernel.code[pc]? = some ins)
    (hcode : kernel.code[pc]? = some ⟨gd, .warp ⟨.shfl m, some (.int .b 32), [some d],
      [.reg r, b, c], some (.imm (-1))⟩⟩)
    (hv : t.regs r = some v) (hby : v.bytes = 4) (hb : readBits L g t 32 b = .ok bv)
    (hcv : readBits L g t 32 c = .ok cv) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  rw [tmpl_shfl (p := none) hc hcode mask_full (by decide) hb32
    (by simp [readValue, readReg, hv, pure, Except.pure]) hby hb hcv]
  intro h; cases h

/-- **A `bar.sync 0, 128` is not undefined behaviour.** -/
theorem barN_ok {pc : Nat} {gd : Option (Nat × Bool)} (hc : kernel.code[pc]? = some ins)
    (hcode : kernel.code[pc]? = some ⟨gd, .barSyncN (.imm 0) (.imm 128) true⟩) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  rw [tmpl_bar_sync_n hc hcode (PTX.V5.Core.readBits_imm (n := 0) (by decide)) (by decide)
    (PTX.V5.Core.readBits_imm (n := 128) (by decide)) (by decide)]
  intro h; cases h

/-- **A `bar.sync 1` is not undefined behaviour.** -/
theorem bar1_ok {pc : Nat} {gd : Option (Nat × Bool)} (hc : kernel.code[pc]? = some ins)
    (hcode : kernel.code[pc]? = some ⟨gd, .barSync (.imm 1) false⟩) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  rw [tmpl_bar_sync hc hcode (PTX.V5.Core.readBits_imm (n := 1) (by decide)) (by decide)]
  intro h; cases h

/-- **A poll of an aligned shared mbarrier with a 32-bit word parity is not undefined
behaviour.** -/
theorem wait_ok {pc p r q : Nat} {gd : Option (Nat × Bool)} {acq : Bool} {sc : MbarScope}
    {a x : Nat} (hc : kernel.code[pc]? = some ins)
    (hcode : kernel.code[pc]? = some ⟨gd, .mbarWait p r 0 (.reg q) acq sc⟩)
    (hr : t.regs r = some (b32 a)) (ha : a < 2 ^ 32) (hal : a % 8 = 0)
    (hq : t.regs q = some (b32 x)) (hx : x < 2 ^ 32) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  obtain ⟨sc', h⟩ := tmpl_mbar_wait_at (A := Assumptions.all) hc hcode (mbarLoc_b32 hr ha hal)
    (readBits_b32 hq hx)
  rw [h]
  intro h; cases h

/-- **An arrival at an aligned shared mbarrier is not undefined behaviour.** -/
theorem arrive_ok {pc r a : Nat} {gd : Option (Nat × Bool)} (hc : kernel.code[pc]? = some ins)
    (hcode : kernel.code[pc]? = some
      ⟨gd, .mbarArrive r 0 (.imm 0) (.imm 1) false true .cta none⟩)
    (hr : t.regs r = some (b32 a)) (ha : a < 2 ^ 32) (hal : a % 8 = 0) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  obtain ⟨sc', h⟩ := tmpl_mbar_arrive (A := Assumptions.all) (L := L) (g := g) (tx := 0)
    (count := 1) hc hcode hr ha hal (by decide) (by decide)
  rw [h]
  intro h; cases h

/-! ## Tensor Memory -/

/-- A column and the warp's lane group name a supported address of a `16x32bx2` access. -/
theorem tcAddr_ok {off col : Nat} (hc : col + off < 2 ^ 16) :
    tcDataAddressOk L g (.s16x32bx2 off) (col + g % L.block / 32 % 4 * 2 ^ 21) = true := by
  have key : ∀ q, q < 4 → q = g % L.block / 32 % 4 →
      tcDataAddressOk L g (.s16x32bx2 off) (col + q * 2 ^ 21) = true := by
    intro q hq hqd
    simp only [tcDataAddressOk, TcShape.splitOk, tmemLaneFieldOk, laneBase, TcShape.lanes,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ← hqd]
    have hA : (col + q * 2 ^ 21) % 2 ^ 16 = col := by omega
    have hB : (col + q * 2 ^ 21) / 2 ^ 16 = q * 32 := by omega
    rw [hA, hB]
    exact ⟨by omega, by norm_num, Or.inr ⟨by omega, by omega⟩⟩
  exact key _ (Nat.mod_lt _ (by norm_num)) rfl

theorem q_lt (L : Launch) (g : Nat) : g % L.block / 32 % 4 < 4 := Nat.mod_lt _ (by norm_num)

/-- **A `16x32bx2` Tensor Memory load of 64 registers is not undefined behaviour.** -/
theorem tcLd_ok {pc ta col : Nat} {ds : List Nat} {gd : Option (Nat × Bool)}
    (hb32 : L.block % 32 = 0) (hc : kernel.code[pc]? = some ins)
    (hcode : kernel.code[pc]? = some ⟨gd, .tcLd ds ta (.s16x32bx2 64) none⟩)
    (hn : ds.length = 64) (hcol : col + 64 < 2 ^ 16)
    (hr : t.regs ta = some (b32 (col + g % L.block / 32 % 4 * 2 ^ 21))) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  have hq := q_lt L g
  rw [tmpl_tc_ld hc hcode (Ref.Softmax.no_tcLdWait t.pc) (fun s h => by cases h) hb32 hr
    (by omega) (by rw [hn]; decide) (tcAddr_ok (by omega))]
  intro h; cases h

/-- Registers of four bytes read as a list of four-byte values. -/
theorem mapM_ok : ∀ {ss : List Opnd},
    (∀ o ∈ ss, ∃ r v, o = .reg r ∧ t.regs r = some v ∧ v.bytes = 4) →
    ∃ vals, ss.mapM (readValue L g t 32) = .ok vals ∧ vals.all (·.bytes = 4) = true
  | [], _ => ⟨[], rfl, rfl⟩
  | o :: ss, h => by
    obtain ⟨r, v, rfl, hv, hb⟩ := h _ List.mem_cons_self
    obtain ⟨vals, hm, ha⟩ := mapM_ok (ss := ss) (fun o' ho' => h o' (List.mem_cons_of_mem _ ho'))
    refine ⟨v :: vals, ?_, ?_⟩
    · simp [List.mapM_cons, readValue, readReg, hv, hm, bind, Except.bind, pure, Except.pure]
    · simp only [List.all_cons, hb, decide_true, Bool.true_and]
      exact ha

/-- **A `16x32bx2` Tensor Memory store of four-byte registers is not undefined behaviour.** -/
theorem tcSt_ok {pc ta col n : Nat} {ss : List Opnd} {gd : Option (Nat × Bool)}
    (hb32 : L.block % 32 = 0) (hc : kernel.code[pc]? = some ins)
    (hcode : kernel.code[pc]? = some ⟨gd, .tcSt ta ss (.s16x32bx2 n)⟩)
    (hn : (TcShape.s16x32bx2 n).countOk ss.length = true) (hcol : col + n < 2 ^ 16)
    (hr : t.regs ta = some (b32 (col + g % L.block / 32 % 4 * 2 ^ 21)))
    (hs : ∀ o ∈ ss, ∃ r v, o = .reg r ∧ t.regs r = some v ∧ v.bytes = 4) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  have hq := q_lt L g
  obtain ⟨vals, hv, h4⟩ := mapM_ok (L := L) (g := g) hs
  rw [tmpl_tc_st hc hcode (Ref.Softmax.no_tcStWait t.pc) (fun s h => by cases h) hb32 hn hr
    (by omega) (tcAddr_ok (by omega)) hv h4]
  intro h; cases h

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict

end
end
