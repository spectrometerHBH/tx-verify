-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Core.Tmpl
public import Lemmas.V5.Cert.CodeCert

@[expose] public section

/-! # Template-first TMA, mbarrier & bulk-group event-site combinators (`SiteStep.Tma`)

Each site combinator proves an `eventTmpl` equation (`tmpl_<op>`) and derives a `Fires`
corollary (`site_<op>`). -/

namespace PTX.Proof

-- Preserve the template lemma names used by existing site proofs.
export PTX.V5.Core (tma_arrive tma_tryWait)

end PTX.Proof

namespace PTX.V5
open PTX PTX.V5.Core PTX.V5.Cert

noncomputable section

variable {K : Kernel} {A : List Assumption} {L : Launch} {g pc : Nat}
  {t : TState} {ins : Instr} {e : Event} {o : Option TState}

/-! ## Mbarrier init, invalidate, arrive, and try_wait sites -/

/-- An aligned cluster mbarrier reached by a symbolic shared pointer. -/
theorem mbarAt_clusterPtr {base cta : Nat} {ptrOff : BitVec 64} {off : Int}
    (hr : t.regs base = some (.ptr 32 false (.shared (g / L.block) cta) ptrOff))
    (hg : g < L.threads) (hcta : cta < L.grid)
    (hcl : L.clusterOfCta cta = L.clusterOfCta (g / L.block)) (hp : ptrOff.toNat < 2 ^ 32)
    (hal : wrapAddr 32 ptrOff off % 8 = 0) :
    mbarClusterLoc L g t base off = .ok ⟨.shared, cta, wrapAddr 32 ptrOff off⟩ := by
  have hptr : readSharedAddress L g t 32 false true (.reg base) =
      .ok ⟨.shared, cta, ptrOff.toNat⟩ := by
    have hp' : ptrOff.toNat < 4294967296 := hp
    simp [readSharedAddress, readValue, readReg, hr, hg, hcta, hcl, hp', bind, Except.bind,
      pure, Except.pure]
  have hal' : (truncBits 32 (ptrOff + BitVec.ofInt 64 off)).toNat % 8 = 0 := hal
  simp [mbarClusterLoc, sharedEffAddr, readReg, hr, hptr, wrapAddr, hal', bind, Except.bind,
    pure, Except.pure]

/-- Exact template for `mbarrier.init` with a signed offset and an arbitrary count operand. -/
theorem tmpl_mbar_init_gen {gd : Option (Nat × Bool)} {r : Nat} {off : Int} {cnt : Opnd}
    {m : Loc} {n : BitVec 64} (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .mbarInit r off cnt })
    (hm : mbarLoc L g t r off = .ok m) (hn : readBits L g t 32 cnt = .ok n)
    (hn0 : 0 < n.toNat) (hn20 : n.toNat < 2 ^ 20) :
    eventTmpl A L g t ins.op = .mbInit m n.toNat (PTX.next t) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  simp only [eventTmpl, tmaTmpl, hm, hn, hn0, hn20, and_self, ↓reduceIte,
    bind, Except.bind, pure, Except.pure, ofExec]
  unfold widenMbarScope
  split <;> rfl

theorem site_mbar_init_gen {gd : Option (Nat × Bool)} {r : Nat} {off : Int} {cnt : Opnd}
    {m : Loc} {n : BitVec 64} (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .mbarInit r off cnt })
    (hm : mbarLoc L g t r off = .ok m) (hn : readBits L g t 32 cnt = .ok n)
    (hn0 : 0 < n.toNat) (hn20 : n.toNat < 2 ^ 20)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨pc, .mbInit m n.toNat⟩ ∧ o = some (PTX.next t) := by
  rwa [tmpl_mbar_init_gen hc hcode hm hn hn0 hn20] at hf

/-- Exact template for `mbarrier.init` with an immediate count at a CTA-shared address. -/
theorem tmpl_mbar_init {gd : Option (Nat × Bool)} {r a n : Nat}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .mbarInit r 0 (.imm n) })
    (hreg : t.regs r = some (b32 a)) (ha : a < 2 ^ 32) (hal : a % 8 = 0)
    (hn : 0 < n) (hn' : n < 2 ^ 20) :
    eventTmpl A L g t ins.op = .mbInit ⟨.shared, g / L.block, a⟩ n (PTX.next t) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  simp only [eventTmpl]
  rw [tma_mbarInit hreg ha hal hn hn']
  unfold widenMbarScope
  split <;> rfl

/-- `mbarrier.init` with an immediate count at a CTA-shared address. -/
theorem site_mbar_init {gd : Option (Nat × Bool)} {r a n : Nat}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .mbarInit r 0 (.imm n) })
    (hreg : t.regs r = some (b32 a)) (ha : a < 2 ^ 32) (hal : a % 8 = 0)
    (hn : 0 < n) (hn' : n < 2 ^ 20)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨pc, .mbInit ⟨.shared, g / L.block, a⟩ n⟩ ∧ o = some (PTX.next t) := by
  rw [tmpl_mbar_init hc hcode hreg ha hal hn hn'] at hf
  exact hf

/-- Exact template for `mbarrier.inval` at an evaluated mbarrier location. -/
theorem tmpl_mbar_inval {gd : Option (Nat × Bool)} {base : Nat} {off : Int} {m : Loc}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .mbarInval base off })
    (hm : mbarLoc L g t base off = .ok m) :
    eventTmpl A L g t ins.op = .mbInval m (PTX.next t) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  simp only [eventTmpl, tmaTmpl, hm, bind, Except.bind, pure, Except.pure, ofExec, widenMbarScope]
  split <;> rfl

/-- `mbarrier.inval` site. -/
theorem site_mbar_inval {gd : Option (Nat × Bool)} {base : Nat} {off : Int} {m : Loc}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .mbarInval base off })
    (hm : mbarLoc L g t base off = .ok m)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨pc, .mbInval m⟩ ∧ o = some (PTX.next t) := by
  rw [tmpl_mbar_inval hc hcode hm] at hf
  exact hf

/-- General template for `mbarrier.arrive` (CTA-local or cluster-scope, register or immediate
tx-bytes and count, optional state destination). -/
theorem tmpl_mbar_arrive_at {gd : Option (Nat × Bool)} {base : Nat} {off : Int}
    {tx count : Opnd} {cluster rel : Bool} {sc : MbarScope} {state : Option Nat}
    {m : Loc} {bytes n : BitVec 64}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some
      { guard := gd, op := .mbarArrive base off tx count cluster rel sc state })
    (hm : (if cluster then mbarClusterLoc L g t base off else mbarLoc L g t base off) = .ok m)
    (hbt : readBits L g t 32 tx = .ok bytes)
    (hbc : readBits L g t 32 count = .ok n) :
    ∃ sc', eventTmpl A L g t ins.op =
      .arrive m bytes.toNat (PTX.next (mbarStateDest t state)) n.toNat rel sc' := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  cases cluster <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm <;>
    simp only [eventTmpl, tmaTmpl, Bool.false_eq_true, ↓reduceIte, hm, hbt, hbc, bind,
      Except.bind, pure, Except.pure, ofExec] <;>
  cases rel <;> cases sc <;> simp only [widenMbarScope] <;> split_ifs <;> exact ⟨_, rfl⟩

/-- General `mbarrier.arrive` site (CTA-local or cluster-scope, register or immediate tx/count). -/
theorem site_mbar_arrive_at {gd : Option (Nat × Bool)} {base : Nat} {off : Int}
    {tx count : Opnd} {cluster rel : Bool} {sc : MbarScope} {state : Option Nat}
    {m : Loc} {bytes n : BitVec 64}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some
      { guard := gd, op := .mbarArrive base off tx count cluster rel sc state })
    (hm : (if cluster then mbarClusterLoc L g t base off else mbarLoc L g t base off) = .ok m)
    (hbt : readBits L g t 32 tx = .ok bytes)
    (hbc : readBits L g t 32 count = .ok n)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    ∃ sc', e = ⟨pc, .arrive m bytes.toNat n.toNat rel sc'⟩ ∧
      o = some (PTX.next (mbarStateDest t state)) := by
  obtain ⟨sc', htmpl⟩ := tmpl_mbar_arrive_at (A := A) hc hcode hm hbt hbc
  rw [htmpl] at hf
  exact ⟨sc', hf.1, hf.2⟩

/-- Template for CTA-local `mbarrier.arrive` (no state dst) with immediate tx-bytes and count. -/
theorem tmpl_mbar_arrive {gd : Option (Nat × Bool)} {r a tx count : Nat}
    {rel : Bool} {sc : MbarScope}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some
      { guard := gd, op := .mbarArrive r 0 (.imm tx) (.imm count) false rel sc none })
    (hreg : t.regs r = some (b32 a)) (ha : a < 2 ^ 32) (hal : a % 8 = 0)
    (htx : tx < 2 ^ 32) (hcnt : count < 2 ^ 32) :
    ∃ sc', eventTmpl A L g t ins.op =
      .arrive ⟨.shared, g / L.block, a⟩ tx (PTX.next t) count rel sc' := by
  have hm := mbarLoc_b32 (L := L) (g := g) hreg ha hal
  have hbt := readBits_imm (L := L) (g := g) (t := t) htx
  have hbc := readBits_imm (L := L) (g := g) (t := t) hcnt
  obtain ⟨sc', htmpl⟩ := tmpl_mbar_arrive_at (A := A) hc hcode (by simpa using hm) hbt hbc
  rw [toNat_ofNat_lt (show tx < 2 ^ 64 by omega),
      toNat_ofNat_lt (show count < 2 ^ 64 by omega)] at htmpl
  exact ⟨sc', htmpl⟩

/-- `mbarrier.arrive` (CTA-local, no state dst) with immediate tx-bytes and count. -/
theorem site_mbar_arrive {gd : Option (Nat × Bool)} {r a tx count : Nat}
    {rel : Bool} {sc : MbarScope}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some
      { guard := gd, op := .mbarArrive r 0 (.imm tx) (.imm count) false rel sc none })
    (hreg : t.regs r = some (b32 a)) (ha : a < 2 ^ 32) (hal : a % 8 = 0)
    (htx : tx < 2 ^ 32) (hcnt : count < 2 ^ 32)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    ∃ rel' sc', e = ⟨pc, .arrive ⟨.shared, g / L.block, a⟩ tx count rel' sc'⟩ ∧
      o = some (PTX.next t) := by
  obtain ⟨sc', htmpl⟩ := tmpl_mbar_arrive (A := A) hc hcode hreg ha hal htx hcnt
  rw [htmpl] at hf
  exact ⟨rel, sc', hf.1, hf.2⟩

/-- General template for `mbarrier.try_wait` (immediate or register parity). -/
theorem tmpl_mbar_wait_at {gd : Option (Nat × Bool)} {p base : Nat} {off : Int} {par : Opnd}
    {acq : Bool} {sc : MbarScope} {m : Loc} {q : BitVec 64}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .mbarWait p base off par acq sc })
    (hm : mbarLoc L g t base off = .ok m)
    (hq : readBits L g t 32 par = .ok q) :
    ∃ sc', eventTmpl A L g t ins.op =
      .wait m (q.toNat % 2) (fun ok => PTX.next (setReg t p (.pred ok))) acq sc' := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  simp only [eventTmpl, tmaTmpl, hm, hq, bind, Except.bind, pure, Except.pure, ofExec]
  cases acq <;> cases sc <;> simp only [widenMbarScope] <;> split_ifs <;> exact ⟨_, rfl⟩

/-- General `mbarrier.try_wait` site (immediate or register parity). -/
theorem site_mbar_wait_at {gd : Option (Nat × Bool)} {p base : Nat} {off : Int} {par : Opnd}
    {acq : Bool} {sc : MbarScope} {m : Loc} {q : BitVec 64}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .mbarWait p base off par acq sc })
    (hm : mbarLoc L g t base off = .ok m)
    (hq : readBits L g t 32 par = .ok q)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    ∃ ok sc', e = ⟨pc, .wait m (q.toNat % 2) ok acq sc'⟩ ∧
      o = some (PTX.next (setReg t p (.pred ok))) := by
  obtain ⟨sc', htmpl⟩ := tmpl_mbar_wait_at (A := A) hc hcode hm hq
  rw [htmpl] at hf
  obtain ⟨ok, rfl, ho⟩ := hf
  exact ⟨ok, sc', rfl, ho⟩

/-- Template for `mbarrier.try_wait` with an immediate parity at a CTA-shared address. -/
theorem tmpl_mbar_wait {gd : Option (Nat × Bool)} {p r a par : Nat}
    {acq : Bool} {sc : MbarScope}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .mbarWait p r 0 (.imm par) acq sc })
    (hreg : t.regs r = some (b32 a)) (ha : a < 2 ^ 32) (hal : a % 8 = 0)
    (hpar : par < 2 ^ 32) :
    ∃ sc', eventTmpl A L g t ins.op =
      .wait ⟨.shared, g / L.block, a⟩ (par % 2)
        (fun ok => PTX.next (setReg t p (.pred ok))) acq sc' := by
  have hm := mbarLoc_b32 (L := L) (g := g) hreg ha hal
  have hq := readBits_imm (L := L) (g := g) (t := t) hpar
  obtain ⟨sc', htmpl⟩ := tmpl_mbar_wait_at (A := A) hc hcode hm hq
  rw [toNat_ofNat_lt (show par < 2 ^ 64 by omega)] at htmpl
  exact ⟨sc', htmpl⟩

/-- `mbarrier.try_wait` with an immediate parity at a CTA-shared address. -/
theorem site_mbar_wait {gd : Option (Nat × Bool)} {p r a par : Nat}
    {acq : Bool} {sc : MbarScope}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .mbarWait p r 0 (.imm par) acq sc })
    (hreg : t.regs r = some (b32 a)) (ha : a < 2 ^ 32) (hal : a % 8 = 0)
    (hpar : par < 2 ^ 32)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    ∃ ok acq' sc', e = ⟨pc, .wait ⟨.shared, g / L.block, a⟩ (par % 2) ok acq' sc'⟩ ∧
      ∀ u, o = some u → u = PTX.next (setReg t p (.pred ok)) := by
  obtain ⟨sc', htmpl⟩ := tmpl_mbar_wait (A := A) hc hcode hreg ha hal hpar
  rw [htmpl] at hf
  obtain ⟨ok, rfl, ho⟩ := hf
  exact ⟨ok, acq, sc', rfl, fun u hu => by subst hu; exact Option.some.inj ho⟩

/-! ## TMA bulk copy, tensor copy, tensor store, and bulk-group sites -/

/-- Exact template for `cp.async.bulk.shared::cta.global.mbarrier::complete_tx::bytes`. -/
theorem tmpl_cp_bulk_g2s {gd : Option (Nat × Bool)} {rd rs rm d s m n : Nat}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some
      { guard := gd,
        op := .cpBulk (BulkCopy.mk .globalToCta rd 0 rs 0 (.imm n) (some (rm, 0))
          none none none none none none) })
    (hd : t.regs rd = some (b32 d)) (hda : d < 2 ^ 32)
    (hs : t.regs rs = some (b64 s)) (hsa : s < 2 ^ 64)
    (hm : t.regs rm = some (b32 m)) (hma : m < 2 ^ 32) (hmal : m % 8 = 0)
    (hn : 0 < n) (hn' : n < 2 ^ 32) (hn16 : n % 16 = 0)
    (hd16 : d % 16 = 0) (hs16 : s % 16 = 0)
    (hr : bulkRangeOk n ⟨.shared, g / L.block, d⟩ ⟨.global, 0, s⟩) :
    eventTmpl A L g t ins.op =
      .copy (bulkSpec { loc := ⟨.global, 0, s⟩, size := n }
        { loc := ⟨.shared, g / L.block, d⟩, size := n }
        (.mbarrier ⟨.shared, g / L.block, m⟩) .whole none) (PTX.next t) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  simp only [eventTmpl]
  rw [tma_cpBulk hd hda hs hsa hm hma hmal hn hn' hn16 hd16 hs16 hr]
  unfold widenMbarScope
  split <;> rfl

/-- `cp.async.bulk.shared::cta.global.mbarrier::complete_tx::bytes` with an immediate byte size. -/
theorem site_cp_bulk_g2s {gd : Option (Nat × Bool)} {rd rs rm d s m n : Nat}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some
      { guard := gd,
        op := .cpBulk (BulkCopy.mk .globalToCta rd 0 rs 0 (.imm n) (some (rm, 0))
          none none none none none none) })
    (hd : t.regs rd = some (b32 d)) (hda : d < 2 ^ 32)
    (hs : t.regs rs = some (b64 s)) (hsa : s < 2 ^ 64)
    (hm : t.regs rm = some (b32 m)) (hma : m < 2 ^ 32) (hmal : m % 8 = 0)
    (hn : 0 < n) (hn' : n < 2 ^ 32) (hn16 : n % 16 = 0)
    (hd16 : d % 16 = 0) (hs16 : s % 16 = 0)
    (hr : bulkRangeOk n ⟨.shared, g / L.block, d⟩ ⟨.global, 0, s⟩)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨pc, .copy (bulkSpec { loc := ⟨.global, 0, s⟩, size := n }
      { loc := ⟨.shared, g / L.block, d⟩, size := n }
      (.mbarrier ⟨.shared, g / L.block, m⟩) .whole none)⟩ ∧
    o = some (PTX.next t) := by
  rw [tmpl_cp_bulk_g2s hc hcode hd hda hs hsa hm hma hmal hn hn' hn16 hd16 hs16 hr] at hf
  exact hf

theorem tmpl_cp_tensor_gen {gd : Option (Nat × Bool)} {cluster groupTwo : Bool}
    {dst mb : Nat} {off moff : Int}
    {map : Opnd} {cs : List Opnd} {mode : TensorMode} {policy : Option Opnd} {a outer : Nat}
    {desc : TensorDescriptor.Descriptor outer} {dl ml : Loc} {vs : List (BitVec 64)}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some
      { guard := gd, op := .cpTensor cluster groupTwo dst off map cs mb moff none mode policy })
    (hm : tensorMap L g t map cs mode = .ok (a, ⟨outer, desc⟩))
    (hd : sharedEffAddr L g t cluster dst off = .ok dl) (h128 : dl.addr % 128 = 0)
    (hmb : (if cluster then mbarClusterLoc L g t mb moff else mbarLoc L g t mb moff) =
      .ok ml) (hvs : cs.mapM (readBits L g t 32) = .ok vs)
    (hbox : TensorDescriptor.BoxAligned (mode.transfer desc)
      (fun axis => (BitVec.ofNat 32 (vs.getD axis.val 0).toNat).toInt))
    (hr : TensorRoute L (g / L.block) cluster (if groupTwo then .two else .one) dl ml)
    (hp : cachePolicyRead L g t policy = .ok ()) :
    eventTmpl A L g t ins.op =
      .tensorIssue a ⟨⟨outer, mode.transfer desc,
        fun axis => (BitVec.ofNat 32 (vs.getD axis.val 0).toNat).toInt, dl,
        mode.rowCoordinates (fun j => (BitVec.ofNat 32 (vs.getD (j.val + 1) 0).toNat).toInt)⟩,
        ml, cluster, if groupTwo then .two else .one⟩ (next t) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  exact cpTensor_tmpl_gen hm hd h128 hmb hvs hbox hr hp

theorem site_cp_tensor_gen {gd : Option (Nat × Bool)} {cluster groupTwo : Bool}
    {dst mb : Nat} {off moff : Int}
    {map : Opnd} {cs : List Opnd} {mode : TensorMode} {policy : Option Opnd} {a outer : Nat}
    {desc : TensorDescriptor.Descriptor outer} {dl ml : Loc} {vs : List (BitVec 64)}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some
      { guard := gd, op := .cpTensor cluster groupTwo dst off map cs mb moff none mode policy })
    (hm : tensorMap L g t map cs mode = .ok (a, ⟨outer, desc⟩))
    (hd : sharedEffAddr L g t cluster dst off = .ok dl) (h128 : dl.addr % 128 = 0)
    (hmb : (if cluster then mbarClusterLoc L g t mb moff else mbarLoc L g t mb moff) =
      .ok ml) (hvs : cs.mapM (readBits L g t 32) = .ok vs)
    (hbox : TensorDescriptor.BoxAligned (mode.transfer desc)
      (fun axis => (BitVec.ofNat 32 (vs.getD axis.val 0).toNat).toInt))
    (hr : TensorRoute L (g / L.block) cluster (if groupTwo then .two else .one) dl ml)
    (hp : cachePolicyRead L g t policy = .ok ())
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨pc, .tensorIssue a ⟨⟨outer, mode.transfer desc,
        fun axis => (BitVec.ofNat 32 (vs.getD axis.val 0).toNat).toInt, dl,
        mode.rowCoordinates (fun j => (BitVec.ofNat 32 (vs.getD (j.val + 1) 0).toNat).toInt)⟩,
        ml, cluster, if groupTwo then .two else .one⟩⟩ ∧ o = some (PTX.next t) := by
  rwa [tmpl_cp_tensor_gen hc hcode hm hd h128 hmb hvs hbox hr hp] at hf

theorem tmpl_cp_tensor_store_gen {gd : Option (Nat × Bool)} {map : Opnd} {cs : List Opnd}
    {src : Nat} {off : Int}
    {mode : TensorMode} {policy : Option Opnd} {reduce : Option AtomOp} {a outer : Nat}
    {desc : TensorDescriptor.Descriptor outer} {sl : Loc} {vs : List (BitVec 64)}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some
      { guard := gd, op := .cpTensorStore map cs src off policy mode reduce })
    (hm : tensorMap L g t map cs mode = .ok (a, ⟨outer, desc⟩))
    (hr : reduce.all (fun op => decide (mode = .tile) &&
      TensorStore.ReduceSupported op desc.format) = true)
    (hd : sharedEffAddr L g t false src off = .ok sl) (h128 : sl.addr % 128 = 0)
    (hvs : cs.mapM (readBits L g t 32) = .ok vs) (hp : cachePolicyRead L g t policy = .ok ())
    (hOrigin : ∀ axis : Fin (outer + 1), 0 ≤ (BitVec.ofNat 32 (vs.getD axis.val 0).toNat).toInt)
    (hRows : mode = .tile ∨
      ∀ j : Fin 4, 0 ≤ (BitVec.ofNat 32 (vs.getD (j.val + 1) 0).toNat).toInt)
    (hbox : TensorDescriptor.BoxAligned (mode.transfer desc)
      (fun axis => (BitVec.ofNat 32 (vs.getD axis.val 0).toNat).toInt)) :
    eventTmpl A L g t ins.op =
      .tensorStore a ⟨⟨outer, mode.transfer desc,
        fun axis => (BitVec.ofNat 32 (vs.getD axis.val 0).toNat).toInt, sl,
        mode.rowCoordinates (fun j => (BitVec.ofNat 32 (vs.getD (j.val + 1) 0).toNat).toInt)⟩,
        reduce⟩ (next t) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  exact cpTensorStore_tmpl hm hr hd h128 hvs hp hOrigin hRows hbox

theorem site_cp_tensor_store_gen {gd : Option (Nat × Bool)} {map : Opnd} {cs : List Opnd}
    {src : Nat} {off : Int}
    {mode : TensorMode} {policy : Option Opnd} {reduce : Option AtomOp} {a outer : Nat}
    {desc : TensorDescriptor.Descriptor outer} {sl : Loc} {vs : List (BitVec 64)}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some
      { guard := gd, op := .cpTensorStore map cs src off policy mode reduce })
    (hm : tensorMap L g t map cs mode = .ok (a, ⟨outer, desc⟩))
    (hr : reduce.all (fun op => decide (mode = .tile) &&
      TensorStore.ReduceSupported op desc.format) = true)
    (hd : sharedEffAddr L g t false src off = .ok sl) (h128 : sl.addr % 128 = 0)
    (hvs : cs.mapM (readBits L g t 32) = .ok vs) (hp : cachePolicyRead L g t policy = .ok ())
    (hOrigin : ∀ axis : Fin (outer + 1), 0 ≤ (BitVec.ofNat 32 (vs.getD axis.val 0).toNat).toInt)
    (hRows : mode = .tile ∨
      ∀ j : Fin 4, 0 ≤ (BitVec.ofNat 32 (vs.getD (j.val + 1) 0).toNat).toInt)
    (hbox : TensorDescriptor.BoxAligned (mode.transfer desc)
      (fun axis => (BitVec.ofNat 32 (vs.getD axis.val 0).toNat).toInt))
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨pc, .tensorStore a ⟨⟨outer, mode.transfer desc,
        fun axis => (BitVec.ofNat 32 (vs.getD axis.val 0).toNat).toInt, sl,
        mode.rowCoordinates (fun j => (BitVec.ofNat 32 (vs.getD (j.val + 1) 0).toNat).toInt)⟩,
        reduce⟩⟩ ∧ o = some (PTX.next t) := by
  rwa [tmpl_cp_tensor_store_gen hc hcode hm hr hd h128 hvs hp hOrigin hRows hbox] at hf

/-- Exact template for a non-multicast `cp.async.bulk.tensor` load. -/
theorem tmpl_cp_tensor {gd : Option (Nat × Bool)} {cluster groupTwo : Bool}
    {dst mb : Nat} {off moff : Int} {map : Opnd} {cs : List Opnd}
    {mode : TensorMode} {policy : Option Opnd} {mapAddr : Nat} {s : TensorCopy.Spec}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some
      { guard := gd, op := .cpTensor cluster groupTwo dst off map cs mb moff none mode policy })
    (hp : cachePolicyRead L g t policy = .ok ())
    (hcopy : tensorLoadCopy L g t cluster groupTwo dst off map cs mb moff mode = .ok (mapAddr, s))
    (hroute : TensorRoute L (g / L.block) s.clusterAddress s.group s.sharedBase s.mbar) :
    eventTmpl A L g t ins.op = .tensorIssue mapAddr s (PTX.next t) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  simp only [eventTmpl, tensorTmpl, hp, hcopy, hroute, ↓reduceIte, bind, Except.bind, pure,
    Except.pure, ofExec]

/-- Non-multicast `cp.async.bulk.tensor` load site. -/
theorem site_cp_tensor {gd : Option (Nat × Bool)} {cluster groupTwo : Bool}
    {dst mb : Nat} {off moff : Int} {map : Opnd} {cs : List Opnd}
    {mode : TensorMode} {policy : Option Opnd} {mapAddr : Nat} {s : TensorCopy.Spec}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some
      { guard := gd, op := .cpTensor cluster groupTwo dst off map cs mb moff none mode policy })
    (hp : cachePolicyRead L g t policy = .ok ())
    (hcopy : tensorLoadCopy L g t cluster groupTwo dst off map cs mb moff mode = .ok (mapAddr, s))
    (hroute : TensorRoute L (g / L.block) s.clusterAddress s.group s.sharedBase s.mbar)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨pc, .tensorIssue mapAddr s⟩ ∧ o = some (PTX.next t) := by
  rw [tmpl_cp_tensor hc hcode hp hcopy hroute] at hf
  exact hf

/-- Exact template for `cp.async.bulk.tensor` store / reduction (`cpTensorStore`). -/
theorem tmpl_cp_tensor_store {gd : Option (Nat × Bool)} {map : Opnd} {cs : List Opnd}
    {src : Nat} {off : Int} {policy : Option Opnd} {mode : TensorMode} {reduce : Option AtomOp}
    {mapAddr : Nat} {s : TensorStore.Spec}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some
      { guard := gd, op := .cpTensorStore map cs src off policy mode reduce })
    (hspec : tensorStoreSpec L g t map cs src off policy mode reduce = .ok (mapAddr, s)) :
    eventTmpl A L g t ins.op = .tensorStore mapAddr s (PTX.next t) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  simp only [eventTmpl, tensorStoreTmpl, hspec, bind, Except.bind, pure, Except.pure, ofExec]

/-- `cp.async.bulk.tensor` store / reduction site. -/
theorem site_cp_tensor_store {gd : Option (Nat × Bool)} {map : Opnd} {cs : List Opnd}
    {src : Nat} {off : Int} {policy : Option Opnd} {mode : TensorMode} {reduce : Option AtomOp}
    {mapAddr : Nat} {s : TensorStore.Spec}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some
      { guard := gd, op := .cpTensorStore map cs src off policy mode reduce })
    (hspec : tensorStoreSpec L g t map cs src off policy mode reduce = .ok (mapAddr, s))
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨pc, .tensorStore mapAddr s⟩ ∧ o = some (PTX.next t) := by
  rw [tmpl_cp_tensor_store hc hcode hspec] at hf
  exact hf

/-- Exact template for `cp.async.bulk.commit_group`. -/
theorem tmpl_bulk_commit {gd : Option (Nat × Bool)} (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .bulkCommit }) :
    eventTmpl A L g t ins.op = .bulkCommit (PTX.next t) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  rfl

/-- `cp.async.bulk.commit_group` site. -/
theorem site_bulk_commit {gd : Option (Nat × Bool)} (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .bulkCommit })
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨pc, .bulkCommit⟩ ∧ o = some (PTX.next t) := by
  rw [tmpl_bulk_commit hc hcode] at hf
  exact hf

/-- Exact template for `cp.async.bulk.wait_group`. -/
theorem tmpl_bulk_wait {gd : Option (Nat × Bool)} {mode : BulkGroup.WaitMode} {n : Nat}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .bulkWait mode n }) :
    eventTmpl A L g t ins.op = .bulkWait mode n (PTX.next t) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  rfl

/-- `cp.async.bulk.wait_group` site. -/
theorem site_bulk_wait {gd : Option (Nat × Bool)} {mode : BulkGroup.WaitMode} {n : Nat}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .bulkWait mode n })
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨pc, .bulkWait mode n⟩ ∧ o = some (PTX.next t) := by
  rw [tmpl_bulk_wait hc hcode] at hf
  exact hf

theorem tmpl_cp_bulk_commit_group {gd : Option (Nat × Bool)} (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .bulkCommit }) :
    eventTmpl A L g t ins.op = .bulkCommit (PTX.next t) :=
  tmpl_bulk_commit hc hcode
theorem site_cp_bulk_commit_group {gd : Option (Nat × Bool)} (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .bulkCommit })
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨pc, .bulkCommit⟩ ∧ o = some (PTX.next t) :=
  site_bulk_commit hc hcode hf
theorem tmpl_cp_bulk_wait_group {gd : Option (Nat × Bool)} {mode : BulkGroup.WaitMode} {n : Nat}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .bulkWait mode n }) :
    eventTmpl A L g t ins.op = .bulkWait mode n (PTX.next t) :=
  tmpl_bulk_wait hc hcode
theorem site_cp_bulk_wait_group {gd : Option (Nat × Bool)} {mode : BulkGroup.WaitMode} {n : Nat}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .bulkWait mode n })
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨pc, .bulkWait mode n⟩ ∧ o = some (PTX.next t) :=
  site_bulk_wait hc hcode hf

end
end PTX.V5
