-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Core.Tmpl
public import Lemmas.V5.Cert.CodeCert

@[expose] public section

/-! # Template-first `tcgen05` event-site combinators (`SiteStep.Tc`)

Each site combinator proves an `eventTmpl` equation (`tmpl_<op>`) and derives a `Fires`
corollary (`site_<op>`). -/

namespace PTX.Proof

-- Preserve the template lemma names used by existing site proofs.
export PTX.V5.Core (readBits_b32 sharedDecode_canon)

end PTX.Proof

namespace PTX.V5
open PTX PTX.V5.Core PTX.V5.Cert

noncomputable section

variable {K : Kernel} {A : List Assumption} {L : Launch} {g pc : Nat}
  {t : TState} {ins : Instr} {e : Event} {o : Option TState}

/-! ## Allocation, deallocation, and permit relinquish sites -/

/-- Exact template for `tcgen05.alloc` at sub-step 0 (request event). -/
theorem tmpl_tc_alloc {gd : Option (Nat × Bool)} {group : CtaGroup} {base : Nat} {off : Int}
    {nc : Opnd} {dst : Loc} {n : BitVec 64}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .tcAlloc group base off nc })
    (hb : L.block % 32 = 0) (hd : effAddr L g t .shared base off = .ok dst)
    (hn : readBits L g t 32 nc = .ok n) (hal : dst.addr % 4 = 0)
    (hcol : Tmem.validColumns n.toNat = true) (hsub : t.sub = 0) :
    eventTmpl A L g t ins.op =
      .tc (.resource group (some dst) (.alloc n.toNat))
        (if laneOf L g = 0 then { t with sub := 1 } else PTX.next t) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  simp only [eventTmpl, tcTmpl, hb, hd, hn, hal, hcol, hsub, ↓reduceIte, bind, Except.bind,
    pure, Except.pure, ofExec]

/-- `tcgen05.alloc` at sub-step 0 (request event). -/
theorem site_tc_alloc {gd : Option (Nat × Bool)} {group : CtaGroup} {base : Nat} {off : Int}
    {nc : Opnd} {dst : Loc} {n : BitVec 64}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .tcAlloc group base off nc })
    (hb : L.block % 32 = 0) (hd : effAddr L g t .shared base off = .ok dst)
    (hn : readBits L g t 32 nc = .ok n) (hal : dst.addr % 4 = 0)
    (hcol : Tmem.validColumns n.toNat = true) (hsub : t.sub = 0)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨pc, .tc (.resource group (some dst) (.alloc n.toNat))⟩ ∧
      o = some (if laneOf L g = 0 then { t with sub := 1 } else PTX.next t) := by
  rw [tmpl_tc_alloc hc hcode hb hd hn hal hcol hsub] at hf
  exact hf

/-- Exact template for `tcgen05.alloc` at sub-step 1 (lane-0 shared store of allocated column). -/
theorem tmpl_tc_alloc_store {gd : Option (Nat × Bool)} {group : CtaGroup} {base : Nat} {off : Int}
    {nc : Opnd} {dst : Loc} {n : BitVec 64}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .tcAlloc group base off nc })
    (hb : L.block % 32 = 0) (hd : effAddr L g t .shared base off = .ok dst)
    (hn : readBits L g t 32 nc = .ok n) (hal : dst.addr % 4 = 0)
    (hcol : Tmem.validColumns n.toNat = true) (hsub : t.sub ≠ 0) :
    eventTmpl A L g t ins.op = .tcAllocStore dst { t with pc := t.pc + 1, sub := 0 } := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  simp only [eventTmpl, tcTmpl, hb, hd, hn, hal, hcol, hsub, ↓reduceIte, bind, Except.bind,
    pure, Except.pure, ofExec]

/-- `tcgen05.alloc` at sub-step 1 (lane-0 shared store of allocated column). -/
theorem site_tc_alloc_store {gd : Option (Nat × Bool)} {group : CtaGroup} {base : Nat} {off : Int}
    {nc : Opnd} {dst : Loc} {n : BitVec 64}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .tcAlloc group base off nc })
    (hb : L.block % 32 = 0) (hd : effAddr L g t .shared base off = .ok dst)
    (hn : readBits L g t 32 nc = .ok n) (hal : dst.addr % 4 = 0)
    (hcol : Tmem.validColumns n.toNat = true) (hsub : t.sub ≠ 0)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    ∃ col, col < 2 ^ 16 ∧
      e = ⟨pc, .wr { loc := dst, size := 4 } (Value.bits 32 (BitVec.ofNat 64 col)).toBytes⟩ ∧
      o = some { t with pc := t.pc + 1, sub := 0 } := by
  rw [tmpl_tc_alloc_store hc hcode hb hd hn hal hcol hsub] at hf
  exact hf

/-- Exact template for `tcgen05.dealloc`. -/
theorem tmpl_tc_dealloc {gd : Option (Nat × Bool)} {group : CtaGroup} {ta nc : Opnd}
    {a n : BitVec 64}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .tcDealloc group ta nc })
    (hb : L.block % 32 = 0) (ha : readBits L g t 32 ta = .ok a)
    (hn : readBits L g t 32 nc = .ok n) (hcol : Tmem.validColumns n.toNat = true) :
    eventTmpl A L g t ins.op =
      .tc (.resource group none (.dealloc a.toNat n.toNat)) (PTX.next t) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  simp only [eventTmpl, tcTmpl, hb, ha, hn, hcol, ↓reduceIte, bind, Except.bind, pure,
    Except.pure, ofExec]

/-- `tcgen05.dealloc` site. -/
theorem site_tc_dealloc {gd : Option (Nat × Bool)} {group : CtaGroup} {ta nc : Opnd}
    {a n : BitVec 64}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .tcDealloc group ta nc })
    (hb : L.block % 32 = 0) (ha : readBits L g t 32 ta = .ok a)
    (hn : readBits L g t 32 nc = .ok n) (hcol : Tmem.validColumns n.toNat = true)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨pc, .tc (.resource group none (.dealloc a.toNat n.toNat))⟩ ∧
      o = some (PTX.next t) := by
  rw [tmpl_tc_dealloc hc hcode hb ha hn hcol] at hf
  exact hf

/-- Exact template for `tcgen05.relinquish_alloc_permit`. -/
theorem tmpl_tc_relinquish {gd : Option (Nat × Bool)} {group : CtaGroup}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .tcRelinquish group })
    (hb : L.block % 32 = 0) :
    eventTmpl A L g t ins.op = .tc (.resource group none .relinquish) (PTX.next t) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  simp only [eventTmpl, tcTmpl, hb, ↓reduceIte, pure, Except.pure, ofExec]

/-- `tcgen05.relinquish_alloc_permit` site. -/
theorem site_tc_relinquish {gd : Option (Nat × Bool)} {group : CtaGroup}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .tcRelinquish group })
    (hb : L.block % 32 = 0)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨pc, .tc (.resource group none .relinquish)⟩ ∧ o = some (PTX.next t) := by
  rw [tmpl_tc_relinquish hc hcode hb] at hf
  exact hf

/-! ## MMA, load, store, and copy sites -/

/-- Exact template for dense `tcgen05.mma` with A in shared memory. -/
theorem tmpl_tc_mma {gd : Option (Nat × Bool)} {group : CtaGroup} {kind : MmaKind}
    {d rA rB rI p : Nat} {mask : List Opnd} {c a b i : Nat} {ms : List (BitVec 64)}
    {accumulate : Bool} {da db : TcShared.Descriptor} {desc : TcMma.Descriptor}
    {spec : TcMma.OperandSpec}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some
      { guard := gd,
        op := .tcMma (.dense group false kind d (.smem (.reg rA)) (.reg rB) (.reg rI) mask
          (.reg p)) })
    (hg : g < L.threads) (hd : t.regs d = some (b32 c)) (hcd : c < 2 ^ 32)
    (hA : t.regs rA = some (b64 a)) (ha : a < 2 ^ 64)
    (hB : t.regs rB = some (b64 b)) (hb : b < 2 ^ 64)
    (hI : t.regs rI = some (b32 i)) (hi : i < 2 ^ 32)
    (hm : mask.mapM (readBits L g t 32) = .ok ms) (hn : mask.length = 4 * group.size)
    (hp : t.regs p = some (.pred accumulate))
    (hda : TcShared.decode a = some da) (hdb : TcShared.decode b = some db)
    (hdi : TcMma.decode group false kind i = some desc)
    (hs : TcMma.makeOperands L (g / L.block) desc da db = some spec) :
    eventTmpl A L g t ins.op =
      .tc (.mma c { spec with collector := {} } accumulate (ms.map BitVec.toNat)) (PTX.next t) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  exact tc_mma hg hd hcd hA ha hB hb hI hi hm hn hp hda hdb hdi hs

/-- Dense `tcgen05.mma` with A in shared memory. -/
theorem site_tc_mma {gd : Option (Nat × Bool)} {group : CtaGroup} {kind : MmaKind}
    {d rA rB rI p : Nat} {mask : List Opnd} {c a b i : Nat} {ms : List (BitVec 64)}
    {accumulate : Bool} {da db : TcShared.Descriptor} {desc : TcMma.Descriptor}
    {spec : TcMma.OperandSpec}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some
      { guard := gd,
        op := .tcMma (.dense group false kind d (.smem (.reg rA)) (.reg rB) (.reg rI) mask
          (.reg p)) })
    (hg : g < L.threads) (hd : t.regs d = some (b32 c)) (hcd : c < 2 ^ 32)
    (hA : t.regs rA = some (b64 a)) (ha : a < 2 ^ 64)
    (hB : t.regs rB = some (b64 b)) (hb : b < 2 ^ 64)
    (hI : t.regs rI = some (b32 i)) (hi : i < 2 ^ 32)
    (hm : mask.mapM (readBits L g t 32) = .ok ms) (hn : mask.length = 4 * group.size)
    (hp : t.regs p = some (.pred accumulate))
    (hda : TcShared.decode a = some da) (hdb : TcShared.decode b = some db)
    (hdi : TcMma.decode group false kind i = some desc)
    (hs : TcMma.makeOperands L (g / L.block) desc da db = some spec)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨pc, .tc (.mma c { spec with collector := {} } accumulate (ms.map BitVec.toNat))⟩ ∧
      o = some (PTX.next t) := by
  rw [tmpl_tc_mma hc hcode hg hd hcd hA ha hB hb hI hi hm hn hp hda hdb hdi hs] at hf
  exact hf

/-- Exact template for dense `tcgen05.mma` with A in Tensor Memory. -/
theorem tmpl_tc_mma_tmem {gd : Option (Nat × Bool)} {group : CtaGroup} {kind : MmaKind}
    {d ta rB rI : Nat} {aoff : Int} {mask : List Opnd} {enableD : Opnd}
    {c a a' b i : Nat} {ms : List (BitVec 64)}
    {accumulate : Bool} {db : TcShared.Descriptor} {desc : TcMma.Descriptor}
    {spec : TcMma.OperandSpec}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some
      { guard := gd,
        op := .tcMma (.dense group false kind d (.tmem ta aoff) (.reg rB) (.reg rI) mask
          enableD) })
    (hg : g < L.threads) (hd : t.regs d = some (b32 c)) (hcd : c < 2 ^ 32)
    (hA : t.regs ta = some (b32 a)) (ha : a < 2 ^ 32) (ho : tmemOffset a aoff = .ok a')
    (hB : t.regs rB = some (b64 b)) (hb : b < 2 ^ 64)
    (hI : t.regs rI = some (b32 i)) (hi : i < 2 ^ 32)
    (hm : mask.mapM (readBits L g t 32) = .ok ms) (hn : mask.length = 4 * group.size)
    (he : mmaEnable t enableD = .ok accumulate)
    (hdb : TcShared.decode b = some db)
    (hdi : TcMma.decode group false kind i = some desc)
    (ht : desc.transposeA = false)
    (hs : TcMma.makeOperands L (g / L.block) desc db db = some spec) :
    eventTmpl A L g t ins.op =
      .tc (.mma c { spec with aTmem := some a', collector := {} } accumulate
        (ms.map BitVec.toNat)) (PTX.next t) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  exact tc_mma_tmem hg hd hcd hA ha ho hB hb hI hi hm hn he hdb hdi ht hs

/-- Dense `tcgen05.mma` with A in Tensor Memory. -/
theorem site_tc_mma_tmem {gd : Option (Nat × Bool)} {group : CtaGroup} {kind : MmaKind}
    {d ta rB rI : Nat} {aoff : Int} {mask : List Opnd} {enableD : Opnd}
    {c a a' b i : Nat} {ms : List (BitVec 64)}
    {accumulate : Bool} {db : TcShared.Descriptor} {desc : TcMma.Descriptor}
    {spec : TcMma.OperandSpec}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some
      { guard := gd,
        op := .tcMma (.dense group false kind d (.tmem ta aoff) (.reg rB) (.reg rI) mask
          enableD) })
    (hg : g < L.threads) (hd : t.regs d = some (b32 c)) (hcd : c < 2 ^ 32)
    (hA : t.regs ta = some (b32 a)) (ha : a < 2 ^ 32) (ho : tmemOffset a aoff = .ok a')
    (hB : t.regs rB = some (b64 b)) (hb : b < 2 ^ 64)
    (hI : t.regs rI = some (b32 i)) (hi : i < 2 ^ 32)
    (hm : mask.mapM (readBits L g t 32) = .ok ms) (hn : mask.length = 4 * group.size)
    (he : mmaEnable t enableD = .ok accumulate)
    (hdb : TcShared.decode b = some db)
    (hdi : TcMma.decode group false kind i = some desc)
    (ht : desc.transposeA = false)
    (hs : TcMma.makeOperands L (g / L.block) desc db db = some spec)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨pc, .tc (.mma c { spec with aTmem := some a', collector := {} } accumulate
      (ms.map BitVec.toNat))⟩ ∧
      o = some (PTX.next t) := by
  rw [tmpl_tc_mma_tmem hc hcode hg hd hcd hA ha ho hB hb hI hi hm hn he hdb hdi ht hs] at hf
  exact hf

/-- Exact template for non-packed `tcgen05.ld` (without `tcLdWait` hook). -/
theorem tmpl_tc_ld {gd : Option (Nat × Bool)} {ds : List Nat} {ta a : Nat} {sh : TcShape}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .tcLd ds ta sh none })
    (hw : A.any (·.tcLdWait t.pc) = false)
    (hsh : ∀ s, sh ≠ .packed16 s)
    (hb : L.block % 32 = 0) (hr : t.regs ta = some (b32 a)) (ha : a < 2 ^ 32)
    (hn : sh.countOk ds.length = true) (haddr : tcDataAddressOk L g sh a = true) :
    eventTmpl A L g t ins.op =
      .tcLd a ds.length sh (fun vals => setRegs (PTX.next t) ds vals) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  rw [eventTmpl_tcLd_noWait hw]
  exact tc_ld_supported hsh hb hr ha hn haddr

/-- Non-packed `tcgen05.ld` site (without `tcLdWait` hook). -/
theorem site_tc_ld {gd : Option (Nat × Bool)} {ds : List Nat} {ta a : Nat} {sh : TcShape}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .tcLd ds ta sh none })
    (hw : A.any (·.tcLdWait t.pc) = false)
    (hsh : ∀ s, sh ≠ .packed16 s)
    (hb : L.block % 32 = 0) (hr : t.regs ta = some (b32 a)) (ha : a < 2 ^ 32)
    (hn : sh.countOk ds.length = true) (haddr : tcDataAddressOk L g sh a = true)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    ∃ vals, vals.length = ds.length ∧ e = ⟨pc, .tc (.ld a vals sh)⟩ ∧
      o = some (setRegs (PTX.next t) ds vals) := by
  rw [tmpl_tc_ld hc hcode hw hsh hb hr ha hn haddr] at hf
  exact hf

/-- A hooked load produces values and stays at the instruction for the following wait. -/
theorem tmpl_tc_ld_wait0 {gd : Option (Nat × Bool)} {ds : List Nat} {ta a : Nat} {sh : TcShape}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .tcLd ds ta sh none })
    (hw : A.any (·.tcLdWait t.pc) = true) (hsub : t.sub = 0)
    (hsh : ∀ s, sh ≠ .packed16 s) (hb : L.block % 32 = 0)
    (hr : t.regs ta = some (b32 a)) (ha : a < 2 ^ 32)
    (hn : sh.countOk ds.length = true) (haddr : tcDataAddressOk L g sh a = true) :
    eventTmpl A L g t ins.op = .tcLd a ds.length sh
      (fun vals => { setRegs (PTX.next t) ds vals with pc := t.pc, sub := 1 }) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  rw [tc_ld_load_tmpl hw hsub, tc_ld_supported hsh hb hr ha hn haddr]
  rfl

theorem site_tc_ld_wait0 {gd : Option (Nat × Bool)} {ds : List Nat} {ta a : Nat} {sh : TcShape}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .tcLd ds ta sh none })
    (hw : A.any (·.tcLdWait t.pc) = true) (hsub : t.sub = 0)
    (hsh : ∀ s, sh ≠ .packed16 s) (hb : L.block % 32 = 0)
    (hr : t.regs ta = some (b32 a)) (ha : a < 2 ^ 32)
    (hn : sh.countOk ds.length = true) (haddr : tcDataAddressOk L g sh a = true)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    ∃ vals, vals.length = ds.length ∧ e = ⟨pc, .tc (.ld a vals sh)⟩ ∧
      o = some { setRegs (PTX.next t) ds vals with pc := t.pc, sub := 1 } := by
  rwa [tmpl_tc_ld_wait0 hc hcode hw hsub hsh hb hr ha hn haddr] at hf

/-- The wait sub-step of a hooked load advances and resets the sub-step. -/
theorem tmpl_tc_ld_wait1 {gd : Option (Nat × Bool)} {ds : List Nat} {ta : Nat} {sh : TcShape}
    {red : Option TcLdRed} (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .tcLd ds ta sh red })
    (hw : A.any (·.tcLdWait t.pc) = true) (hsub : t.sub = 1) :
    eventTmpl A L g t ins.op = .tc .waitLd { PTX.next t with sub := 0 } := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  exact tc_ld_wait_tmpl hw (by omega)

theorem site_tc_ld_wait1 {gd : Option (Nat × Bool)} {ds : List Nat} {ta : Nat} {sh : TcShape}
    {red : Option TcLdRed} (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .tcLd ds ta sh red })
    (hw : A.any (·.tcLdWait t.pc) = true) (hsub : t.sub = 1)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨pc, .tc .waitLd⟩ ∧ o = some { PTX.next t with sub := 0 } := by
  rwa [tmpl_tc_ld_wait1 hc hcode hw hsub] at hf

/-- A hooked store writes at sub-step 1, after its load wait. -/
theorem tmpl_tc_st_afterWait {gd : Option (Nat × Bool)} {ta a : Nat} {ss : List Opnd}
    {sh : TcShape} {vals : List Value} (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .tcSt ta ss sh })
    (hw : A.any (·.tcStWaitLd t.pc) = true) (hsub : t.sub = 1)
    (hsh : ∀ s, sh ≠ .packed16 s) (hb : L.block % 32 = 0) (hn : sh.countOk ss.length = true)
    (hr : t.regs ta = some (b32 a)) (ha : a < 2 ^ 32)
    (haddr : tcDataAddressOk L g sh a = true)
    (hvals : ss.mapM (readValue L g t 32) = .ok vals) (h4 : vals.all (·.bytes = 4) = true) :
    eventTmpl A L g t ins.op = .tc (.st a vals sh) { PTX.next t with sub := 0 } := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  exact tc_st_afterWait hw hsub hsh hb hn hr ha haddr hvals h4

theorem site_tc_st_afterWait {gd : Option (Nat × Bool)} {ta a : Nat} {ss : List Opnd}
    {sh : TcShape} {vals : List Value} (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .tcSt ta ss sh })
    (hw : A.any (·.tcStWaitLd t.pc) = true) (hsub : t.sub = 1)
    (hsh : ∀ s, sh ≠ .packed16 s) (hb : L.block % 32 = 0) (hn : sh.countOk ss.length = true)
    (hr : t.regs ta = some (b32 a)) (ha : a < 2 ^ 32)
    (haddr : tcDataAddressOk L g sh a = true)
    (hvals : ss.mapM (readValue L g t 32) = .ok vals) (h4 : vals.all (·.bytes = 4) = true)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨pc, .tc (.st a vals sh)⟩ ∧ o = some { PTX.next t with sub := 0 } := by
  rwa [tmpl_tc_st_afterWait hc hcode hw hsub hsh hb hn hr ha haddr hvals h4] at hf

/-- Exact template for non-packed `tcgen05.st` (without `tcStWaitLd` hook). -/
theorem tmpl_tc_st {gd : Option (Nat × Bool)} {ta a : Nat} {ss : List Opnd} {sh : TcShape}
    {vals : List Value}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .tcSt ta ss sh })
    (hw : A.any (·.tcStWaitLd t.pc) = false)
    (hsh : ∀ s, sh ≠ .packed16 s)
    (hb : L.block % 32 = 0) (hn : sh.countOk ss.length = true)
    (hr : t.regs ta = some (b32 a)) (ha : a < 2 ^ 32)
    (haddr : tcDataAddressOk L g sh a = true)
    (hvals : ss.mapM (readValue L g t 32) = .ok vals)
    (h4 : vals.all (·.bytes = 4) = true) :
    eventTmpl A L g t ins.op = .tc (.st a vals sh) (PTX.next t) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  rw [eventTmpl_tcSt_noWait hw, tcTmpl_tcSt_plain hsh]
  simp only [ofExec, readBits_b32 hr ha, Core.toNat_ofNat_lt (show a < 2 ^ 64 by omega),
    hb, hn, haddr, hvals, h4, ↓reduceIte, bind, Except.bind, pure, Except.pure]

/-- Non-packed `tcgen05.st` site (without `tcStWaitLd` hook). -/
theorem site_tc_st {gd : Option (Nat × Bool)} {ta a : Nat} {ss : List Opnd} {sh : TcShape}
    {vals : List Value}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .tcSt ta ss sh })
    (hw : A.any (·.tcStWaitLd t.pc) = false)
    (hsh : ∀ s, sh ≠ .packed16 s)
    (hb : L.block % 32 = 0) (hn : sh.countOk ss.length = true)
    (hr : t.regs ta = some (b32 a)) (ha : a < 2 ^ 32)
    (haddr : tcDataAddressOk L g sh a = true)
    (hvals : ss.mapM (readValue L g t 32) = .ok vals)
    (h4 : vals.all (·.bytes = 4) = true)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨pc, .tc (.st a vals sh)⟩ ∧ o = some (PTX.next t) := by
  rw [tmpl_tc_st hc hcode hw hsh hb hn hr ha haddr hvals h4] at hf
  exact hf

/-- Exact template for `tcgen05.cp`. -/
theorem tmpl_tc_cp {gd : Option (Nat × Bool)} {group : CtaGroup} {sh : TcCpShape}
    {ta : Nat} {sd : Opnd} {fmt : Option TcCpFmt} {a s : BitVec 64}
    {src : TcShared.Descriptor} {ctas : List Nat}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .tcCp group sh ta sd fmt })
    (hg : g < L.threads) (ha : readBits L g t 32 (.reg ta) = .ok a)
    (haddr : TcCopy.AddressOk sh a.toNat)
    (hs : readBits L g t 64 sd = .ok s)
    (hsrc : TcShared.decode s.toNat = some src)
    (hctas : L.ctaGroup (g / L.block) group = some ctas) :
    eventTmpl A L g t ins.op =
      .tc (.cp { address := a.toNat, src, shape := sh, ctas, fmt }) (PTX.next t) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  simp only [eventTmpl, tcTmpl, hg, ha, haddr, hs, hsrc, hctas, ↓reduceIte, bind, Except.bind,
    pure, Except.pure, ofExec]

/-- `tcgen05.cp` site. -/
theorem site_tc_cp {gd : Option (Nat × Bool)} {group : CtaGroup} {sh : TcCpShape}
    {ta : Nat} {sd : Opnd} {fmt : Option TcCpFmt} {a s : BitVec 64}
    {src : TcShared.Descriptor} {ctas : List Nat}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .tcCp group sh ta sd fmt })
    (hg : g < L.threads) (ha : readBits L g t 32 (.reg ta) = .ok a)
    (haddr : TcCopy.AddressOk sh a.toNat)
    (hs : readBits L g t 64 sd = .ok s)
    (hsrc : TcShared.decode s.toNat = some src)
    (hctas : L.ctaGroup (g / L.block) group = some ctas)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨pc, .tc (.cp { address := a.toNat, src, shape := sh, ctas, fmt })⟩ ∧
      o = some (PTX.next t) := by
  rw [tmpl_tc_cp hc hcode hg ha haddr hs hsrc hctas] at hf
  exact hf

/-! ## Commit, wait, and fence sites -/

/-- Exact template for `tcgen05.commit` (without multicast mask). -/
theorem tmpl_tc_commit {gd : Option (Nat × Bool)} {group : CtaGroup} {base : Nat} {off : Int}
    {m : Loc} {s : TcCommit.Spec}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .tcCommit group base off none })
    (hg : g < L.threads) (hm : mbarClusterLoc L g t base off = .ok m)
    (hs : TcCommit.resolve L group (g / L.block) m (BitVec.ofNat 16 (2 ^ L.rankOfCta m.cta)) =
      some s) :
    eventTmpl A L g t ins.op = .tc (.commit s) (PTX.next t) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  simp only [eventTmpl, tcCommitTmpl, hg, hm, hs, ↓reduceIte, bind, Except.bind, pure,
    Except.pure, ofExec]

/-- `tcgen05.commit` site (without multicast mask). -/
theorem site_tc_commit {gd : Option (Nat × Bool)} {group : CtaGroup} {base : Nat} {off : Int}
    {m : Loc} {s : TcCommit.Spec}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .tcCommit group base off none })
    (hg : g < L.threads) (hm : mbarClusterLoc L g t base off = .ok m)
    (hs : TcCommit.resolve L group (g / L.block) m (BitVec.ofNat 16 (2 ^ L.rankOfCta m.cta)) =
      some s)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨pc, .tc (.commit s)⟩ ∧ o = some (PTX.next t) := by
  rw [tmpl_tc_commit hc hcode hg hm hs] at hf
  exact hf

/-- Exact template for `tcgen05.commit` with a 16-bit multicast mask. -/
theorem tmpl_tc_commit_mask {gd : Option (Nat × Bool)} {group : CtaGroup} {base : Nat} {off : Int}
    {mk : Opnd} {m : Loc} {k : BitVec 64} {s : TcCommit.Spec}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .tcCommit group base off (some mk) })
    (hg : g < L.threads) (hm : mbarClusterLoc L g t base off = .ok m)
    (hk : readBits L g t 16 mk = .ok k)
    (hs : TcCommit.resolve L group (g / L.block) m (BitVec.ofNat 16 k.toNat) = some s) :
    eventTmpl A L g t ins.op = .tc (.commit s) (PTX.next t) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  exact tc_commit_mc hg hm hk hs

/-- `tcgen05.commit` site with a 16-bit multicast mask. -/
theorem site_tc_commit_mask {gd : Option (Nat × Bool)} {group : CtaGroup} {base : Nat} {off : Int}
    {mk : Opnd} {m : Loc} {k : BitVec 64} {s : TcCommit.Spec}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .tcCommit group base off (some mk) })
    (hg : g < L.threads) (hm : mbarClusterLoc L g t base off = .ok m)
    (hk : readBits L g t 16 mk = .ok k)
    (hs : TcCommit.resolve L group (g / L.block) m (BitVec.ofNat 16 k.toNat) = some s)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨pc, .tc (.commit s)⟩ ∧ o = some (PTX.next t) := by
  rw [tmpl_tc_commit_mask hc hcode hg hm hk hs] at hf
  exact hf

/-- Exact template for `tcgen05.wait::ld`. -/
theorem tmpl_tc_wait_ld {gd : Option (Nat × Bool)} (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .tcWaitLd })
    (hb : L.block % 32 = 0) :
    eventTmpl A L g t ins.op = .tc .waitLd (PTX.next t) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  exact tc_waitLd (g := g) hb

/-- `tcgen05.wait::ld` site. -/
theorem site_tc_wait_ld {gd : Option (Nat × Bool)} (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .tcWaitLd })
    (hb : L.block % 32 = 0)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨pc, .tc .waitLd⟩ ∧ o = some (PTX.next t) := by
  rw [tmpl_tc_wait_ld hc hcode hb] at hf
  exact hf

/-- Exact template for `tcgen05.wait::st`. -/
theorem tmpl_tc_wait_st {gd : Option (Nat × Bool)} (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .tcWaitSt })
    (hb : L.block % 32 = 0) :
    eventTmpl A L g t ins.op = .tc .waitSt (PTX.next t) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  simp only [eventTmpl, tcTmpl, hb, ↓reduceIte, pure, Except.pure, ofExec]

/-- `tcgen05.wait::st` site. -/
theorem site_tc_wait_st {gd : Option (Nat × Bool)} (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .tcWaitSt })
    (hb : L.block % 32 = 0)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨pc, .tc .waitSt⟩ ∧ o = some (PTX.next t) := by
  rw [tmpl_tc_wait_st hc hcode hb] at hf
  exact hf

/-- Exact template for `tcgen05.fence::before_thread_sync`. -/
theorem tmpl_tc_fence_before {gd : Option (Nat × Bool)} (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .tcFenceBefore }) :
    eventTmpl A L g t ins.op = .tc .fenceBefore (PTX.next t) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  rfl

/-- `tcgen05.fence::before_thread_sync` site. -/
theorem site_tc_fence_before {gd : Option (Nat × Bool)} (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .tcFenceBefore })
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨pc, .tc .fenceBefore⟩ ∧ o = some (PTX.next t) := by
  rw [tmpl_tc_fence_before hc hcode] at hf
  exact hf

/-- Exact template for `tcgen05.fence::after_thread_sync`. -/
theorem tmpl_tc_fence_after {gd : Option (Nat × Bool)} (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .tcFenceAfter }) :
    eventTmpl A L g t ins.op = .tc .fenceAfter (PTX.next t) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  rfl

/-- `tcgen05.fence::after_thread_sync` site. -/
theorem site_tc_fence_after {gd : Option (Nat × Bool)} (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .tcFenceAfter })
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨pc, .tc .fenceAfter⟩ ∧ o = some (PTX.next t) := by
  rw [tmpl_tc_fence_after hc hcode] at hf
  exact hf

/-- Exact template for either thread-sync fence. -/
theorem tmpl_tc_fence {gd : Option (Nat × Bool)} {before : Bool}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some
      { guard := gd, op := if before then .tcFenceBefore else .tcFenceAfter }) :
    eventTmpl A L g t ins.op =
      .tc (if before then .fenceBefore else .fenceAfter) (PTX.next t) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  cases before <;> rfl

theorem tmpl_tc_commit_mc {gd : Option (Nat × Bool)} {group : CtaGroup} {base : Nat} {off : Int}
    {mk : Opnd} {m : Loc} {k : BitVec 64} {s : TcCommit.Spec}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .tcCommit group base off (some mk) })
    (hg : g < L.threads) (hm : mbarClusterLoc L g t base off = .ok m)
    (hk : readBits L g t 16 mk = .ok k)
    (hs : TcCommit.resolve L group (g / L.block) m (BitVec.ofNat 16 k.toNat) = some s) :
    eventTmpl A L g t ins.op = .tc (.commit s) (PTX.next t) :=
  tmpl_tc_commit_mask hc hcode hg hm hk hs
theorem site_tc_commit_mc {gd : Option (Nat × Bool)} {group : CtaGroup} {base : Nat} {off : Int}
    {mk : Opnd} {m : Loc} {k : BitVec 64} {s : TcCommit.Spec}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .tcCommit group base off (some mk) })
    (hg : g < L.threads) (hm : mbarClusterLoc L g t base off = .ok m)
    (hk : readBits L g t 16 mk = .ok k)
    (hs : TcCommit.resolve L group (g / L.block) m (BitVec.ofNat 16 k.toNat) = some s)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨pc, .tc (.commit s)⟩ ∧ o = some (PTX.next t) :=
  site_tc_commit_mask hc hcode hg hm hk hs hf

end
end PTX.V5
