-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.Flow.TmaTmpl
public import Lemmas.Flow.Async
public import Lemmas.V5.Cert.CodeCert

@[expose] public section

/-! # Concise event-site dispatch combinators (`SiteStep`)

One-to-two-line combinators bridging `CodeCert`'s `code_<site>` lookup theorems and Core's
`eventTmpl` / `Fires` for scalar loads/stores, exits, and TMA/mbarrier/fence sites. -/

namespace PTX.V5
open PTX PTX.Proof PTX.Flow PTX.V5.Cert

noncomputable section

variable {K : Kernel} {A : List Assumption} {L : Launch} {g pc : Nat}
  {t : TState} {ins : Instr} {e : Event} {o : Option TState}

/-! ## Scalar memory sites -/

/-- Scalar weak global load at `pc`: produces a `.rd` event at `⟨.global, 0, addr⟩`. -/
theorem site_load_global {gd : Option (Nat × Bool)} {a : MemAccess} {base bw d addr : Nat}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .mem a })
    (hr : a.rule = some .threadAccess := by rfl)
    (hs : a.locSpace? = some .global := by rfl)
    (hb : a.addr.base = .reg base bw := by rfl)
    (hk : a.kind = .load := by rfl)
    (hsem : a.sem = .weak := by rfl)
    (hnc : a.nc = false := by rfl)
    (hoff : a.addr.off = 0 := by rfl)
    (hd : a.regs = [d] := by rfl)
    (hsub : t.sub = 0)
    (hreg : t.regs base = some (b64 addr))
    (ha : addr < 2 ^ 64)
    (hw : 0 < a.elem.width / 8 := by decide)
    (hal : addr % (a.elem.width / 8) = 0)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    ∃ bs, e = ⟨pc, .rd { loc := ⟨.global, 0, addr⟩, size := a.elem.width / 8 } bs⟩ ∧
      o = some (afterLoad t [d] bs) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  simp only [eventTmpl] at hf
  rw [memTmpl_load hr hs hb hk hsem, hnc, hoff, hd] at hf
  rw [loadTmpl_global hsub hreg ha hw hal] at hf
  obtain ⟨bs, -, rfl, ho⟩ := hf
  exact ⟨bs, rfl, ho⟩

/-- Scalar weak non-coherent (`ld.global.nc`) load at `pc`: produces a `.nc` event. -/
theorem site_load_nc {gd : Option (Nat × Bool)} {a : MemAccess} {base bw d addr : Nat}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .mem a })
    (hr : a.rule = some .threadAccess := by rfl)
    (hs : a.locSpace? = some .global := by rfl)
    (hb : a.addr.base = .reg base bw := by rfl)
    (hk : a.kind = .load := by rfl)
    (hsem : a.sem = .weak := by rfl)
    (hnc : a.nc = true := by rfl)
    (hoff : a.addr.off = 0 := by rfl)
    (hd : a.regs = [d] := by rfl)
    (hsub : t.sub = 0)
    (hreg : t.regs base = some (b64 addr))
    (ha : addr < 2 ^ 64)
    (hw : 0 < a.elem.width / 8 := by decide)
    (hal : addr % (a.elem.width / 8) = 0)
    (hA : A.any (·.ncLoads t.pc) = true)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    ∃ bs, e = ⟨pc, .nc { loc := ⟨.global, 0, addr⟩, size := a.elem.width / 8 } bs⟩ ∧
      o = some (afterLoad t [d] bs) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  simp only [eventTmpl] at hf
  rw [memTmpl_load hr hs hb hk hsem, hnc, hoff, hd] at hf
  rw [loadTmpl_global_nc hsub hreg ha hw hal hA] at hf
  obtain ⟨bs, -, rfl, ho⟩ := hf
  exact ⟨bs, rfl, ho⟩

/-- Scalar weak shared (`.shared::cta`) load at `pc`: produces a `.rd` event at
`⟨.shared, g / L.block, addr⟩`. -/
theorem site_load_shared {gd : Option (Nat × Bool)} {a : MemAccess} {base bw d addr : Nat}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .mem a })
    (hr : a.rule = some .threadAccess := by rfl)
    (hs : a.locSpace? = some .shared := by rfl)
    (hb : a.addr.base = .reg base bw := by rfl)
    (hk : a.kind = .load := by rfl)
    (hsem : a.sem = .weak := by rfl)
    (hnc : a.nc = false := by rfl)
    (hoff : a.addr.off = 0 := by rfl)
    (hd : a.regs = [d] := by rfl)
    (hsub : t.sub = 0)
    (hreg : t.regs base = some (b32 addr))
    (ha : addr < 2 ^ 32)
    (hw : 0 < a.elem.width / 8 := by decide)
    (hal : addr % (a.elem.width / 8) = 0)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    ∃ bs,
      e = ⟨pc, .rd { loc := ⟨.shared, g / L.block, addr⟩, size := a.elem.width / 8 } bs⟩ ∧
      o = some (afterLoad t [d] bs) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  simp only [eventTmpl] at hf
  rw [memTmpl_load hr hs hb hk hsem, hnc, hoff, hd] at hf
  rw [loadTmpl_shared hsub hreg ha hw hal] at hf
  obtain ⟨bs, -, rfl, ho⟩ := hf
  exact ⟨bs, rfl, ho⟩

/-- Scalar weak global store at `pc`: produces either an `ok` write event or an `error` UB event. -/
theorem site_store_global {gd : Option (Nat × Bool)} {a : MemAccess} {base bw src addr : Nat}
    {v : Value}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .mem a })
    (hr : a.rule = some .threadAccess := by rfl)
    (hs : a.locSpace? = some .global := by rfl)
    (hb : a.addr.base = .reg base bw := by rfl)
    (hk : a.kind = .store := by rfl)
    (hsem : a.sem = .weak := by rfl)
    (hoff : a.addr.off = 0 := by rfl)
    (hsrcs : a.srcs = [.reg src] := by rfl)
    (hsub : t.sub = 0)
    (hreg : t.regs base = some (b64 addr))
    (ha : addr < 2 ^ 64)
    (hw : 0 < a.elem.width / 8 := by decide)
    (hal : addr % (a.elem.width / 8) = 0)
    (hv : t.regs src = some v)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    (∃ v', storeValue a.elem.width v = .ok v' ∧
      e = ⟨pc, .wr { loc := ⟨.global, 0, addr⟩, size := a.elem.width / 8 } v'.toBytes⟩ ∧
      o = some (afterStore t [.reg src])) ∨
    (∃ f, storeValue a.elem.width v = .error f ∧ e = ⟨pc, .ub f⟩ ∧ o = none) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  simp only [eventTmpl] at hf
  rw [memTmpl_store hr hs hb hk hsem, hoff, hsrcs] at hf
  rw [storeTmpl_global hsub hreg ha hw hal hv] at hf
  cases hsv : storeValue a.elem.width v with
  | error f => simp only [hsv, Fires] at hf; exact .inr ⟨f, rfl, hf.1, hf.2⟩
  | ok v' => simp only [hsv, Fires] at hf; exact .inl ⟨v', rfl, hf.1, hf.2⟩

/-! ## Exit / return sites -/

/-- `ret` site: produces `⟨pc, .exit⟩` and `o = none`. -/
theorem site_ret {gd : Option (Nat × Bool)} (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .ret })
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨pc, .exit⟩ ∧ o = none := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  exact hf

/-- `exit` site: produces `⟨pc, .exit⟩` and `o = none`. -/
theorem site_exit {gd : Option (Nat × Bool)} (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .exit })
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨pc, .exit⟩ ∧ o = none := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  exact hf

/-- `ret` never produces a successor state `some u`. -/
theorem site_ret_succ {gd : Option (Nat × Bool)} {u : TState} (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .ret })
    (hf : Fires pc (eventTmpl A L g t ins.op) e (some u)) : False := by
  have := (site_ret hc hcode hf).2; cases this

/-- `exit` never produces a successor state `some u`. -/
theorem site_exit_succ {gd : Option (Nat × Bool)} {u : TState} (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .exit })
    (hf : Fires pc (eventTmpl A L g t ins.op) e (some u)) : False := by
  have := (site_exit hc hcode hf).2; cases this

/-! ## TMA, mbarrier, and proxy-fence sites -/

/-- `mbarrier.init` with an immediate count at a CTA-shared address. -/
theorem site_mbar_init {gd : Option (Nat × Bool)} {r a n : Nat}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .mbarInit r 0 (.imm n) })
    (hreg : t.regs r = some (b32 a)) (ha : a < 2 ^ 32) (hal : a % 8 = 0)
    (hn : 0 < n) (hn' : n < 2 ^ 20)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨pc, .mbInit ⟨.shared, g / L.block, a⟩ n⟩ ∧ o = some (PTX.next t) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  simp only [eventTmpl] at hf
  rw [tma_mbarInit hreg ha hal hn hn'] at hf
  unfold widenMbarScope at hf
  split at hf <;> exact hf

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
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  have hm := mbarLoc_b32 (L := L) (g := g) hreg ha hal
  have hbt := readBits_imm (L := L) (g := g) (t := t) htx
  have hbc := readBits_imm (L := L) (g := g) (t := t) hcnt
  obtain ⟨rel', sc', he, ho⟩ := fires_arrive_next (A := A) (cluster := false)
    (by simpa using hm) hbt hbc hf
  rw [toNat_ofNat_lt (show tx < 2 ^ 64 by omega),
      toNat_ofNat_lt (show count < 2 ^ 64 by omega)] at he
  exact ⟨rel', sc', he, ho⟩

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
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  have hm := mbarLoc_b32 (L := L) (g := g) hreg ha hal
  have hq := readBits_imm (L := L) (g := g) (t := t) hpar
  obtain ⟨ok, acq', sc', he, hu⟩ := fires_wait_at (A := A) hm hq hf
  rw [toNat_ofNat_lt (show par < 2 ^ 64 by omega)] at he
  exact ⟨ok, acq', sc', he, hu⟩

/-- Proxy fence (`fence.proxy.*`) site without address operand: produces
`⟨pc, .fenceProxy kind (ord.map (·.2))⟩` and `PTX.next t`. -/
theorem site_fence_proxy {gd : Option (Nat × Bool)} {kind : ProxyFence}
    {ord : Option (FenceSem × MbarScope)}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .fence (.proxy kind ord none) })
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨pc, .fenceProxy kind (ord.map (·.2))⟩ ∧ o = some (PTX.next t) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  exact hf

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
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  simp only [eventTmpl] at hf
  rw [tma_cpBulk hd hda hs hsa hm hma hmal hn hn' hn16 hd16 hs16 hr] at hf
  unfold widenMbarScope at hf
  split at hf <;> exact hf

end
end PTX.V5
