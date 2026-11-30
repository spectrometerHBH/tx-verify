-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Core.Tmpl
public import Lemmas.V5.Cert.CodeCert

@[expose] public section

/-! # Template-first memory & `cp.async` event-site combinators (`SiteStep.Mem`)

Each site combinator proves an `eventTmpl` equation (`tmpl_<op>`) and derives a `Fires`
corollary (`site_<op>`). -/

namespace PTX.V5
open PTX PTX.V5.Core PTX.V5.Cert

noncomputable section

variable {K : Kernel} {A : List Assumption} {L : Launch} {g pc : Nat}
  {t : TState} {ins : Instr} {e : Event} {o : Option TState}

/-! ## Effective-address helpers -/

private theorem effAddr_global_off {base a off : Nat} (hr : t.regs base = some (b64 a))
    (ha : a + off < 2 ^ 64) :
    effAddr L g t .global base (off : Int) = .ok ⟨.global, 0, a + off⟩ := by
  have h64a : a < 2 ^ 64 := by omega
  have ho : ((off : Int) % ((2 ^ 64 : Nat) : Int)).toNat = off := by
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; simp
  simp only [effAddr, readBits, readReg, hr, b64, bind, Except.bind, pure, Except.pure]
  congr 2
  simp only [truncBits, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt, ho,
    Nat.mod_eq_of_lt h64a, Nat.mod_eq_of_lt ha]

private theorem effAddr_shared_off {base a off : Nat} (hr : t.regs base = some (b32 a))
    (ha : a + off < 2 ^ 32) :
    effAddr L g t .shared base (off : Int) = .ok ⟨.shared, g / L.block, a + off⟩ := by
  have h64a : a < 18446744073709551616 := by omega
  have h64s : a + off < 18446744073709551616 := by omega
  have ho : ((off : Int) % ((2 ^ 64 : Nat) : Int)).toNat = off := by
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; simp
  simp only [effAddr, sharedEffAddr, readReg, hr, b32, readBits, bind, Except.bind, pure,
    Except.pure]
  congr 2
  simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt, ho,
    Nat.mod_eq_of_lt h64a, Nat.mod_eq_of_lt (show a < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt h64s, Nat.mod_eq_of_lt ha]

/-! ## Scalar weak loads and stores (zero offset) -/

/-- Exact template for a scalar weak global load at `pc`. -/
theorem tmpl_load_global {gd : Option (Nat × Bool)} {a : MemAccess} {base bw d addr : Nat}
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
    (hal : addr % (a.elem.width / 8) = 0) :
    eventTmpl A L g t ins.op =
      .read { loc := ⟨.global, 0, addr⟩, size := a.elem.width / 8 } (afterLoad t [d]) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  simp only [eventTmpl]
  rw [memTmpl_direct_weakLoad hr hs hb hk hsem, hnc, hoff, hd]
  exact loadTmpl_global hsub hreg ha hw hal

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
  rw [tmpl_load_global hc hcode hr hs hb hk hsem hnc hoff hd hsub hreg ha hw hal] at hf
  obtain ⟨bs, -, rfl, ho⟩ := hf
  exact ⟨bs, rfl, ho⟩

/-- Exact template for a scalar weak non-coherent (`ld.global.nc`) load at `pc`. -/
theorem tmpl_load_nc {gd : Option (Nat × Bool)} {a : MemAccess} {base bw d addr : Nat}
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
    (hA : A.any (·.ncLoads t.pc) = true) :
    eventTmpl A L g t ins.op =
      .readNC { loc := ⟨.global, 0, addr⟩, size := a.elem.width / 8 } (afterLoad t [d]) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  simp only [eventTmpl]
  rw [memTmpl_direct_weakLoad hr hs hb hk hsem, hnc, hoff, hd]
  exact loadTmpl_global_nc hsub hreg ha hw hal hA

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
  rw [tmpl_load_nc hc hcode hr hs hb hk hsem hnc hoff hd hsub hreg ha hw hal hA] at hf
  obtain ⟨bs, -, rfl, ho⟩ := hf
  exact ⟨bs, rfl, ho⟩

/-- Exact template for a scalar weak shared (`.shared::cta`) load at `pc`. -/
theorem tmpl_load_shared {gd : Option (Nat × Bool)} {a : MemAccess} {base bw d addr : Nat}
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
    (hal : addr % (a.elem.width / 8) = 0) :
    eventTmpl A L g t ins.op =
      .read { loc := ⟨.shared, g / L.block, addr⟩, size := a.elem.width / 8 }
        (afterLoad t [d]) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  simp only [eventTmpl]
  rw [memTmpl_direct_weakLoad hr hs hb hk hsem, hnc, hoff, hd]
  unfold loadTmpl
  have heff := effAddr_shared_off (L := L) (g := g) (off := 0) hreg (by omega)
  simp only [Nat.cast_zero, Nat.add_zero] at heff
  rw [heff]
  simp only [bind, Except.bind, List.length_singleton, hsub]
  rw [elemAcc_ok hw (by simpa using hal)]
  simp [Loc.at, Bool.false_eq_true, ↓reduceIte]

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
  rw [tmpl_load_shared hc hcode hr hs hb hk hsem hnc hoff hd hsub hreg ha hw hal] at hf
  obtain ⟨bs, -, rfl, ho⟩ := hf
  exact ⟨bs, rfl, ho⟩

/-- Exact template for a scalar weak global store at `pc`. -/
theorem tmpl_store_global {gd : Option (Nat × Bool)} {a : MemAccess} {base bw src addr : Nat}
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
    (hv : t.regs src = some v) :
    eventTmpl A L g t ins.op =
      match storeValue a.elem.width v with
      | .error f => .ub f
      | .ok v' => .write { loc := ⟨.global, 0, addr⟩, size := a.elem.width / 8 } v'.toBytes
          (afterStore t [.reg src]) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  simp only [eventTmpl]
  rw [memTmpl_direct_weakStore hr hs hb hk hsem, hoff, hsrcs]
  exact storeTmpl_global hsub hreg ha hw hal hv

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
  rw [tmpl_store_global hc hcode hr hs hb hk hsem hoff hsrcs hsub hreg ha hw hal hv] at hf
  cases hsv : storeValue a.elem.width v with
  | error f => simp only [hsv, Fires] at hf; exact .inr ⟨f, rfl, hf.1, hf.2⟩
  | ok v' => simp only [hsv, Fires] at hf; exact .inl ⟨v', rfl, hf.1, hf.2⟩

/-- Exact template for a scalar weak shared (`.shared::cta`) store at `pc`. -/
theorem tmpl_store_shared {gd : Option (Nat × Bool)} {a : MemAccess} {base bw src addr : Nat}
    {v : Value}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .mem a })
    (hr : a.rule = some .threadAccess := by rfl)
    (hs : a.locSpace? = some .shared := by rfl)
    (hb : a.addr.base = .reg base bw := by rfl)
    (hk : a.kind = .store := by rfl)
    (hsem : a.sem = .weak := by rfl)
    (hoff : a.addr.off = 0 := by rfl)
    (hsrcs : a.srcs = [.reg src] := by rfl)
    (hsub : t.sub = 0)
    (hreg : t.regs base = some (b32 addr))
    (ha : addr < 2 ^ 32)
    (hw : 0 < a.elem.width / 8 := by decide)
    (hal : addr % (a.elem.width / 8) = 0)
    (hv : t.regs src = some v) :
    eventTmpl A L g t ins.op =
      match storeValue a.elem.width v with
      | .error f => .ub f
      | .ok v' =>
        .write { loc := ⟨.shared, g / L.block, addr⟩, size := a.elem.width / 8 } v'.toBytes
          (afterStore t [.reg src]) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  simp only [eventTmpl]
  rw [memTmpl_direct_weakStore hr hs hb hk hsem, hoff, hsrcs]
  unfold storeTmpl
  have heff := effAddr_shared_off (L := L) (g := g) (off := 0) hreg (by omega)
  simp only [Nat.cast_zero, Nat.add_zero] at heff
  rw [heff]
  simp only [bind, Except.bind, List.length_singleton, hsub]
  rw [elemAcc_ok hw (by simpa using hal)]
  simp only [Loc.at, Nat.mul_zero, Nat.add_zero, List.getElem?_cons_zero, readValue, readReg, hv,
    pure, Except.pure]
  cases storeValue a.elem.width v <;> rfl

/-- Scalar weak shared (`.shared::cta`) store at `pc`. -/
theorem site_store_shared {gd : Option (Nat × Bool)} {a : MemAccess} {base bw src addr : Nat}
    {v : Value}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .mem a })
    (hr : a.rule = some .threadAccess := by rfl)
    (hs : a.locSpace? = some .shared := by rfl)
    (hb : a.addr.base = .reg base bw := by rfl)
    (hk : a.kind = .store := by rfl)
    (hsem : a.sem = .weak := by rfl)
    (hoff : a.addr.off = 0 := by rfl)
    (hsrcs : a.srcs = [.reg src] := by rfl)
    (hsub : t.sub = 0)
    (hreg : t.regs base = some (b32 addr))
    (ha : addr < 2 ^ 32)
    (hw : 0 < a.elem.width / 8 := by decide)
    (hal : addr % (a.elem.width / 8) = 0)
    (hv : t.regs src = some v)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    (∃ v', storeValue a.elem.width v = .ok v' ∧
      e = ⟨pc, .wr { loc := ⟨.shared, g / L.block, addr⟩,
                     size := a.elem.width / 8 } v'.toBytes⟩ ∧
      o = some (afterStore t [.reg src])) ∨
    (∃ f, storeValue a.elem.width v = .error f ∧ e = ⟨pc, .ub f⟩ ∧ o = none) := by
  rw [tmpl_store_shared hc hcode hr hs hb hk hsem hoff hsrcs hsub hreg ha hw hal hv] at hf
  cases hsv : storeValue a.elem.width v with
  | error f => simp only [hsv, Fires] at hf; exact .inr ⟨f, rfl, hf.1, hf.2⟩
  | ok v' => simp only [hsv, Fires] at hf; exact .inl ⟨v', rfl, hf.1, hf.2⟩

/-! ## Vector & offset loads and stores -/

/-- Exact template for a global weak load (scalar or vector, arbitrary nonnegative offset). -/
theorem tmpl_load_global_vec {gd : Option (Nat × Bool)} {a : MemAccess} {base bw addr off : Nat}
    {ds : List Nat}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .mem a })
    (hr : a.rule = some .threadAccess := by rfl)
    (hs : a.locSpace? = some .global := by rfl)
    (hb : a.addr.base = .reg base bw := by rfl)
    (hk : a.kind = .load := by rfl)
    (hsem : a.sem = .weak := by rfl)
    (hnc : a.nc = false := by rfl)
    (hoff : a.addr.off = (off : Int) := by rfl)
    (hd : a.regs = ds := by rfl)
    (hreg : t.regs base = some (b64 addr))
    (ha : addr + off < 2 ^ 64)
    (hw : 0 < a.elem.width / 8 := by decide)
    (hal : (addr + off) % (a.elem.width / 8 * ds.length) = 0) :
    eventTmpl A L g t ins.op =
      .read { loc := ⟨.global, 0, addr + off + a.elem.width / 8 * t.sub⟩,
              size := a.elem.width / 8, elem := t.sub } (afterLoad t ds) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  simp only [eventTmpl]
  rw [memTmpl_direct_weakLoad hr hs hb hk hsem, hnc, hoff, hd]
  unfold loadTmpl
  rw [effAddr_global_off hreg ha]
  simp only [bind, Except.bind]
  rw [elemAcc_ok hw hal]
  simp [Loc.at, Bool.false_eq_true, ↓reduceIte]

/-- Global weak load (scalar or vector, arbitrary nonnegative offset). -/
theorem site_load_global_vec {gd : Option (Nat × Bool)} {a : MemAccess} {base bw addr off : Nat}
    {ds : List Nat}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .mem a })
    (hr : a.rule = some .threadAccess := by rfl)
    (hs : a.locSpace? = some .global := by rfl)
    (hb : a.addr.base = .reg base bw := by rfl)
    (hk : a.kind = .load := by rfl)
    (hsem : a.sem = .weak := by rfl)
    (hnc : a.nc = false := by rfl)
    (hoff : a.addr.off = (off : Int) := by rfl)
    (hd : a.regs = ds := by rfl)
    (hreg : t.regs base = some (b64 addr))
    (ha : addr + off < 2 ^ 64)
    (hw : 0 < a.elem.width / 8 := by decide)
    (hal : (addr + off) % (a.elem.width / 8 * ds.length) = 0)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    ∃ bs, bs.length = a.elem.width / 8 ∧
      e = ⟨pc, .rd { loc := ⟨.global, 0, addr + off + a.elem.width / 8 * t.sub⟩,
                     size := a.elem.width / 8, elem := t.sub } bs⟩ ∧
      o = some (afterLoad t ds bs) := by
  rw [tmpl_load_global_vec hc hcode hr hs hb hk hsem hnc hoff hd hreg ha hw hal] at hf
  obtain ⟨bs, hlen, rfl, ho⟩ := hf
  exact ⟨bs, hlen, rfl, ho⟩

/-- Exact template for a shared weak load (scalar or vector, arbitrary nonnegative offset). -/
theorem tmpl_load_shared_vec {gd : Option (Nat × Bool)} {a : MemAccess} {base bw addr off : Nat}
    {ds : List Nat}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .mem a })
    (hr : a.rule = some .threadAccess := by rfl)
    (hs : a.locSpace? = some .shared := by rfl)
    (hb : a.addr.base = .reg base bw := by rfl)
    (hk : a.kind = .load := by rfl)
    (hsem : a.sem = .weak := by rfl)
    (hnc : a.nc = false := by rfl)
    (hoff : a.addr.off = (off : Int) := by rfl)
    (hd : a.regs = ds := by rfl)
    (hreg : t.regs base = some (b32 addr))
    (ha : addr + off < 2 ^ 32)
    (hw : 0 < a.elem.width / 8 := by decide)
    (hal : (addr + off) % (a.elem.width / 8 * ds.length) = 0) :
    eventTmpl A L g t ins.op =
      .read { loc := ⟨.shared, g / L.block, addr + off + a.elem.width / 8 * t.sub⟩,
              size := a.elem.width / 8, elem := t.sub } (afterLoad t ds) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  simp only [eventTmpl]
  rw [memTmpl_direct_weakLoad hr hs hb hk hsem, hnc, hoff, hd]
  unfold loadTmpl
  rw [effAddr_shared_off hreg ha]
  simp only [bind, Except.bind]
  rw [elemAcc_ok hw hal]
  simp [Loc.at, Bool.false_eq_true, ↓reduceIte]

/-- Shared weak load (scalar or vector, arbitrary nonnegative offset). -/
theorem site_load_shared_vec {gd : Option (Nat × Bool)} {a : MemAccess} {base bw addr off : Nat}
    {ds : List Nat}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .mem a })
    (hr : a.rule = some .threadAccess := by rfl)
    (hs : a.locSpace? = some .shared := by rfl)
    (hb : a.addr.base = .reg base bw := by rfl)
    (hk : a.kind = .load := by rfl)
    (hsem : a.sem = .weak := by rfl)
    (hnc : a.nc = false := by rfl)
    (hoff : a.addr.off = (off : Int) := by rfl)
    (hd : a.regs = ds := by rfl)
    (hreg : t.regs base = some (b32 addr))
    (ha : addr + off < 2 ^ 32)
    (hw : 0 < a.elem.width / 8 := by decide)
    (hal : (addr + off) % (a.elem.width / 8 * ds.length) = 0)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    ∃ bs, bs.length = a.elem.width / 8 ∧
      e = ⟨pc, .rd { loc := ⟨.shared, g / L.block, addr + off + a.elem.width / 8 * t.sub⟩,
                     size := a.elem.width / 8, elem := t.sub } bs⟩ ∧
      o = some (afterLoad t ds bs) := by
  rw [tmpl_load_shared_vec hc hcode hr hs hb hk hsem hnc hoff hd hreg ha hw hal] at hf
  obtain ⟨bs, hlen, rfl, ho⟩ := hf
  exact ⟨bs, hlen, rfl, ho⟩

/-- Exact template for a global weak store (scalar or vector, arbitrary nonnegative offset). -/
theorem tmpl_store_global_vec {gd : Option (Nat × Bool)} {a : MemAccess}
    {base bw src addr off : Nat} {srcs : List Opnd} {v : Value}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .mem a })
    (hr : a.rule = some .threadAccess := by rfl)
    (hs : a.locSpace? = some .global := by rfl)
    (hb : a.addr.base = .reg base bw := by rfl)
    (hk : a.kind = .store := by rfl)
    (hsem : a.sem = .weak := by rfl)
    (hoff : a.addr.off = (off : Int) := by rfl)
    (hsrcs : a.srcs = srcs := by rfl)
    (hsub : srcs[t.sub]? = some (.reg src))
    (hreg : t.regs base = some (b64 addr))
    (ha : addr + off < 2 ^ 64)
    (hw : 0 < a.elem.width / 8 := by decide)
    (hal : (addr + off) % (a.elem.width / 8 * srcs.length) = 0)
    (hv : t.regs src = some v) :
    eventTmpl A L g t ins.op =
      match storeValue a.elem.width v with
      | .error f => .ub f
      | .ok v' =>
        .write { loc := ⟨.global, 0, addr + off + a.elem.width / 8 * t.sub⟩,
                 size := a.elem.width / 8, elem := t.sub } v'.toBytes
          (afterStore t srcs) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  simp only [eventTmpl]
  rw [memTmpl_direct_weakStore hr hs hb hk hsem, hoff, hsrcs]
  unfold storeTmpl
  rw [effAddr_global_off hreg ha]
  simp only [bind, Except.bind]
  rw [elemAcc_ok hw hal]
  simp only [Loc.at, hsub, readValue, readReg, hv, pure, Except.pure]
  cases storeValue a.elem.width v <;> rfl

/-- Global weak store (scalar or vector, arbitrary nonnegative offset). -/
theorem site_store_global_vec {gd : Option (Nat × Bool)} {a : MemAccess}
    {base bw src addr off : Nat} {srcs : List Opnd} {v : Value}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .mem a })
    (hr : a.rule = some .threadAccess := by rfl)
    (hs : a.locSpace? = some .global := by rfl)
    (hb : a.addr.base = .reg base bw := by rfl)
    (hk : a.kind = .store := by rfl)
    (hsem : a.sem = .weak := by rfl)
    (hoff : a.addr.off = (off : Int) := by rfl)
    (hsrcs : a.srcs = srcs := by rfl)
    (hsub : srcs[t.sub]? = some (.reg src))
    (hreg : t.regs base = some (b64 addr))
    (ha : addr + off < 2 ^ 64)
    (hw : 0 < a.elem.width / 8 := by decide)
    (hal : (addr + off) % (a.elem.width / 8 * srcs.length) = 0)
    (hv : t.regs src = some v)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    (∃ v', storeValue a.elem.width v = .ok v' ∧
      e = ⟨pc, .wr { loc := ⟨.global, 0, addr + off + a.elem.width / 8 * t.sub⟩,
                     size := a.elem.width / 8, elem := t.sub } v'.toBytes⟩ ∧
      o = some (afterStore t srcs)) ∨
    (∃ f, storeValue a.elem.width v = .error f ∧ e = ⟨pc, .ub f⟩ ∧ o = none) := by
  rw [tmpl_store_global_vec hc hcode hr hs hb hk hsem hoff hsrcs hsub hreg ha hw hal hv] at hf
  cases hsv : storeValue a.elem.width v with
  | error f => simp only [hsv, Fires] at hf; exact .inr ⟨f, rfl, hf.1, hf.2⟩
  | ok v' => simp only [hsv, Fires] at hf; exact .inl ⟨v', rfl, hf.1, hf.2⟩

/-- Exact template for a shared weak store (scalar or vector, arbitrary nonnegative offset). -/
theorem tmpl_store_shared_vec {gd : Option (Nat × Bool)} {a : MemAccess}
    {base bw src addr off : Nat} {srcs : List Opnd} {v : Value}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .mem a })
    (hr : a.rule = some .threadAccess := by rfl)
    (hs : a.locSpace? = some .shared := by rfl)
    (hb : a.addr.base = .reg base bw := by rfl)
    (hk : a.kind = .store := by rfl)
    (hsem : a.sem = .weak := by rfl)
    (hoff : a.addr.off = (off : Int) := by rfl)
    (hsrcs : a.srcs = srcs := by rfl)
    (hsub : srcs[t.sub]? = some (.reg src))
    (hreg : t.regs base = some (b32 addr))
    (ha : addr + off < 2 ^ 32)
    (hw : 0 < a.elem.width / 8 := by decide)
    (hal : (addr + off) % (a.elem.width / 8 * srcs.length) = 0)
    (hv : t.regs src = some v) :
    eventTmpl A L g t ins.op =
      match storeValue a.elem.width v with
      | .error f => .ub f
      | .ok v' =>
        .write { loc := ⟨.shared, g / L.block, addr + off + a.elem.width / 8 * t.sub⟩,
                 size := a.elem.width / 8, elem := t.sub } v'.toBytes
          (afterStore t srcs) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  simp only [eventTmpl]
  rw [memTmpl_direct_weakStore hr hs hb hk hsem, hoff, hsrcs]
  unfold storeTmpl
  rw [effAddr_shared_off hreg ha]
  simp only [bind, Except.bind]
  rw [elemAcc_ok hw hal]
  simp only [Loc.at, hsub, readValue, readReg, hv, pure, Except.pure]
  cases storeValue a.elem.width v <;> rfl

/-- Shared weak store (scalar or vector, arbitrary nonnegative offset). -/
theorem site_store_shared_vec {gd : Option (Nat × Bool)} {a : MemAccess}
    {base bw src addr off : Nat} {srcs : List Opnd} {v : Value}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .mem a })
    (hr : a.rule = some .threadAccess := by rfl)
    (hs : a.locSpace? = some .shared := by rfl)
    (hb : a.addr.base = .reg base bw := by rfl)
    (hk : a.kind = .store := by rfl)
    (hsem : a.sem = .weak := by rfl)
    (hoff : a.addr.off = (off : Int) := by rfl)
    (hsrcs : a.srcs = srcs := by rfl)
    (hsub : srcs[t.sub]? = some (.reg src))
    (hreg : t.regs base = some (b32 addr))
    (ha : addr + off < 2 ^ 32)
    (hw : 0 < a.elem.width / 8 := by decide)
    (hal : (addr + off) % (a.elem.width / 8 * srcs.length) = 0)
    (hv : t.regs src = some v)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    (∃ v', storeValue a.elem.width v = .ok v' ∧
      e = ⟨pc, .wr { loc := ⟨.shared, g / L.block, addr + off + a.elem.width / 8 * t.sub⟩,
                     size := a.elem.width / 8, elem := t.sub } v'.toBytes⟩ ∧
      o = some (afterStore t srcs)) ∨
    (∃ f, storeValue a.elem.width v = .error f ∧ e = ⟨pc, .ub f⟩ ∧ o = none) := by
  rw [tmpl_store_shared_vec hc hcode hr hs hb hk hsem hoff hsrcs hsub hreg ha hw hal hv] at hf
  cases hsv : storeValue a.elem.width v with
  | error f => simp only [hsv, Fires] at hf; exact .inr ⟨f, rfl, hf.1, hf.2⟩
  | ok v' => simp only [hsv, Fires] at hf; exact .inl ⟨v', rfl, hf.1, hf.2⟩

/-! ## Weak direct accesses with signed offsets -/

/-- A global address wraps at 64 bits for either sign of the offset. -/
theorem effAddr_global_signed {base addr : Nat} {off : Int}
    (hr : t.regs base = some (b64 addr)) (ha : addr < 2 ^ 64) :
    effAddr L g t .global base off =
      .ok ⟨.global, 0, wrapAddr 64 (BitVec.ofNat 64 addr) off⟩ := by
  simp [effAddr, readBits_b64 hr ha, wrapAddr, truncBits_64, bind, Except.bind,
    pure, Except.pure]

/-- A weak global load with a signed offset, including the two elements of `ld.global.nc.v2`. -/
theorem tmpl_load_global_vec_int {gd : Option (Nat × Bool)} {a : MemAccess}
    {base addr : Nat} {off : Int} {ds : List Nat}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .mem a })
    (hr : a.rule = some .threadAccess := by rfl)
    (hs : a.locSpace? = some .global := by rfl)
    (hb : a.addr.base = .reg base 64 := by rfl)
    (hk : a.kind = .load := by rfl) (hsem : a.sem = .weak := by rfl)
    (hoff : a.addr.off = off := by rfl) (hd : a.regs = ds := by rfl)
    (hreg : t.regs base = some (b64 addr)) (ha : addr < 2 ^ 64)
    (hw : 0 < a.elem.width / 8 := by decide)
    (hal : wrapAddr 64 (BitVec.ofNat 64 addr) off % (a.elem.width / 8 * ds.length) = 0)
    (hnc : a.nc = true → A.any (·.ncLoads t.pc) = true) :
    let acc : Acc :=
      { loc := ⟨.global, 0, wrapAddr 64 (BitVec.ofNat 64 addr) off + a.elem.width / 8 * t.sub⟩
        size := a.elem.width / 8, elem := t.sub }
    eventTmpl A L g t ins.op =
      if a.nc then .readNC acc (afterLoad t ds) else .read acc (afterLoad t ds) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  simp only [eventTmpl]
  rw [memTmpl_direct_weakLoad hr hs hb hk hsem, hoff, hd]
  unfold loadTmpl
  rw [effAddr_global_signed hreg ha]
  simp only [bind, Except.bind]
  rw [elemAcc_ok hw hal]
  cases hc' : a.nc
  · rfl
  · simp [hnc hc', Loc.at]

/-- A signed-offset global load emits the corresponding coherent or non-coherent read. -/
theorem site_load_global_vec_int {gd : Option (Nat × Bool)} {a : MemAccess}
    {base addr : Nat} {off : Int} {ds : List Nat}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .mem a })
    (hr : a.rule = some .threadAccess := by rfl)
    (hs : a.locSpace? = some .global := by rfl)
    (hb : a.addr.base = .reg base 64 := by rfl)
    (hk : a.kind = .load := by rfl) (hsem : a.sem = .weak := by rfl)
    (hoff : a.addr.off = off := by rfl) (hd : a.regs = ds := by rfl)
    (hreg : t.regs base = some (b64 addr)) (ha : addr < 2 ^ 64)
    (hw : 0 < a.elem.width / 8 := by decide)
    (hal : wrapAddr 64 (BitVec.ofNat 64 addr) off % (a.elem.width / 8 * ds.length) = 0)
    (hnc : a.nc = true → A.any (·.ncLoads t.pc) = true)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    let acc : Acc :=
      { loc := ⟨.global, 0, wrapAddr 64 (BitVec.ofNat 64 addr) off + a.elem.width / 8 * t.sub⟩
        size := a.elem.width / 8, elem := t.sub }
    ∃ bs, bs.length = acc.size ∧ e = ⟨pc, if a.nc then .nc acc bs else .rd acc bs⟩ ∧
      o = some (afterLoad t ds bs) := by
  rw [tmpl_load_global_vec_int hc hcode hr hs hb hk hsem hoff hd hreg ha hw hal hnc] at hf
  cases hn : a.nc <;> simpa [hn, Fires] using hf

/-- The successful store path accepts any value converted by `storeValue`, including bf16. -/
theorem tmpl_store_global_vec_int {gd : Option (Nat × Bool)} {a : MemAccess}
    {base addr : Nat} {off : Int} {src : Opnd} {v sv : Value}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .mem a })
    (hr : a.rule = some .threadAccess := by rfl)
    (hs : a.locSpace? = some .global := by rfl)
    (hb : a.addr.base = .reg base 64 := by rfl)
    (hk : a.kind = .store := by rfl) (hsem : a.sem = .weak := by rfl)
    (hoff : a.addr.off = off := by rfl)
    (hsub : a.srcs[t.sub]? = some src)
    (hreg : t.regs base = some (b64 addr)) (ha : addr < 2 ^ 64)
    (hw : 0 < a.elem.width / 8 := by decide)
    (hal : wrapAddr 64 (BitVec.ofNat 64 addr) off % (a.elem.width / 8 * a.srcs.length) = 0)
    (hv : readValue L g t a.elem.width src = .ok v)
    (hsv : storeValue a.elem.width v = .ok sv) :
    eventTmpl A L g t ins.op = .write
      { loc := ⟨.global, 0, wrapAddr 64 (BitVec.ofNat 64 addr) off + a.elem.width / 8 * t.sub⟩
        size := a.elem.width / 8, elem := t.sub } sv.toBytes (afterStore t a.srcs) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  simp only [eventTmpl]
  rw [memTmpl_direct_weakStore hr hs hb hk hsem, hoff]
  unfold storeTmpl
  rw [effAddr_global_signed hreg ha]
  simp only [bind, Except.bind]
  rw [elemAcc_ok hw hal]
  simp only [Loc.at, hsub, hv, hsv]

/-- A successful weak global write with a signed offset. -/
theorem site_store_global_vec_int {gd : Option (Nat × Bool)} {a : MemAccess}
    {base addr : Nat} {off : Int} {src : Opnd} {v sv : Value}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .mem a })
    (hr : a.rule = some .threadAccess := by rfl)
    (hs : a.locSpace? = some .global := by rfl)
    (hb : a.addr.base = .reg base 64 := by rfl)
    (hk : a.kind = .store := by rfl) (hsem : a.sem = .weak := by rfl)
    (hoff : a.addr.off = off := by rfl)
    (hsub : a.srcs[t.sub]? = some src)
    (hreg : t.regs base = some (b64 addr)) (ha : addr < 2 ^ 64)
    (hw : 0 < a.elem.width / 8 := by decide)
    (hal : wrapAddr 64 (BitVec.ofNat 64 addr) off % (a.elem.width / 8 * a.srcs.length) = 0)
    (hv : readValue L g t a.elem.width src = .ok v)
    (hsv : storeValue a.elem.width v = .ok sv)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨pc, .wr
        { loc := ⟨.global, 0, wrapAddr 64 (BitVec.ofNat 64 addr) off + a.elem.width / 8 * t.sub⟩
          size := a.elem.width / 8, elem := t.sub } sv.toBytes⟩ ∧
      o = some (afterStore t a.srcs) := by
  rwa [tmpl_store_global_vec_int hc hcode hr hs hb hk hsem hoff hsub hreg ha hw hal hv hsv] at hf

/-- A non-coherent `ld.global.v2.b32` reads four bytes at its current sub-step. -/
theorem tmpl_load_nc_v2 {gd : Option (Nat × Bool)} {a : MemAccess}
    {base addr d₀ d₁ j : Nat} {off : Int}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .mem a })
    (hr : a.rule = some .threadAccess := by rfl)
    (hs : a.locSpace? = some .global := by rfl)
    (hb : a.addr.base = .reg base 64 := by rfl)
    (hk : a.kind = .load := by rfl) (hsem : a.sem = .weak := by rfl)
    (hoff : a.addr.off = off := by rfl) (hd : a.regs = [d₀, d₁] := by rfl)
    (hreg : t.regs base = some (b64 addr)) (ha : addr < 2 ^ 64)
    (hw : a.elem.width = 32 := by rfl)
    (hal : wrapAddr 64 (BitVec.ofNat 64 addr) off % 8 = 0)
    (hnc : a.nc = true := by rfl) (hA : A.any (·.ncLoads t.pc) = true)
    (hsub : t.sub = j) :
    eventTmpl A L g t ins.op = .readNC
      { loc := ⟨.global, 0, wrapAddr 64 (BitVec.ofNat 64 addr) off + 4 * j⟩
        size := 4, elem := j } (afterLoad t [d₀, d₁]) := by
  have h := tmpl_load_global_vec_int (L := L) (g := g) hc hcode hr hs hb hk hsem hoff hd
    hreg ha (by simp [hw]) (by simpa [hw] using hal) (fun _ => hA)
  simpa [hnc, hw, hsub] using h

theorem site_load_nc_v2 {gd : Option (Nat × Bool)} {a : MemAccess}
    {base addr d₀ d₁ j : Nat} {off : Int}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .mem a })
    (hr : a.rule = some .threadAccess := by rfl)
    (hs : a.locSpace? = some .global := by rfl)
    (hb : a.addr.base = .reg base 64 := by rfl)
    (hk : a.kind = .load := by rfl) (hsem : a.sem = .weak := by rfl)
    (hoff : a.addr.off = off := by rfl) (hd : a.regs = [d₀, d₁] := by rfl)
    (hreg : t.regs base = some (b64 addr)) (ha : addr < 2 ^ 64)
    (hw : a.elem.width = 32 := by rfl)
    (hal : wrapAddr 64 (BitVec.ofNat 64 addr) off % 8 = 0)
    (hnc : a.nc = true := by rfl) (hA : A.any (·.ncLoads t.pc) = true)
    (hsub : t.sub = j) (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    ∃ bs, bs.length = 4 ∧
      e = ⟨pc, .nc { loc := ⟨.global, 0, wrapAddr 64 (BitVec.ofNat 64 addr) off + 4 * j⟩
                     size := 4, elem := j } bs⟩ ∧ o = some (afterLoad t [d₀, d₁] bs) := by
  rwa [tmpl_load_nc_v2 hc hcode hr hs hb hk hsem hoff hd hreg ha hw hal hnc hA hsub] at hf

/-- A direct shared `ld.v2.b64` reads eight bytes at sub-step `j`. -/
theorem tmpl_load_shared_v2_b64 {gd : Option (Nat × Bool)} {a : MemAccess}
    {base addr off d₀ d₁ j : Nat}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .mem a })
    (hr : a.rule = some .threadAccess := by rfl)
    (hs : a.locSpace? = some .shared := by rfl)
    (hb : a.addr.base = .reg base 32 := by rfl)
    (hk : a.kind = .load := by rfl) (hsem : a.sem = .weak := by rfl)
    (hnc : a.nc = false := by rfl)
    (hoff : a.addr.off = (off : Int) := by rfl) (hd : a.regs = [d₀, d₁] := by rfl)
    (hreg : t.regs base = some (b32 addr)) (ha : addr + off < 2 ^ 32)
    (hw : a.elem.width = 64 := by rfl) (hal : (addr + off) % 16 = 0)
    (hsub : t.sub = j) :
    eventTmpl A L g t ins.op = .read
      { loc := ⟨.shared, g / L.block, addr + off + 8 * j⟩, size := 8, elem := j }
      (afterLoad t [d₀, d₁]) := by
  have h := tmpl_load_shared_vec (A := A) (L := L) (g := g) hc hcode hr hs hb hk hsem
    hnc hoff hd hreg ha (by simp [hw]) (by simpa [hw] using hal)
  simpa [hw, hsub] using h

/-- A direct shared store with any supported source operand and element width. -/
theorem tmpl_store_shared_opnd {gd : Option (Nat × Bool)} {a : MemAccess}
    {base : Nat} {dst : Loc} {src : Opnd} {v sv : Value}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .mem a })
    (hr : a.rule = some .threadAccess := by rfl)
    (hs : a.locSpace? = some .shared := by rfl)
    (hb : a.addr.base = .reg base 32 := by rfl)
    (hk : a.kind = .store := by rfl) (hsem : a.sem = .weak := by rfl)
    (hd : effAddr L g t .shared base a.addr.off = .ok dst)
    (hw : 0 < a.elem.width / 8 := by decide)
    (hal : dst.addr % (a.elem.width / 8 * a.srcs.length) = 0)
    (hsrc : a.srcs[t.sub]? = some src)
    (hv : readValue L g t a.elem.width src = .ok v)
    (hsv : storeValue a.elem.width v = .ok sv) :
    eventTmpl A L g t ins.op = .write
      { loc := dst.at (a.elem.width / 8 * t.sub), size := a.elem.width / 8, elem := t.sub }
      sv.toBytes (afterStore t a.srcs) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  simp only [eventTmpl, memTmpl_direct_weakStore hr hs hb hk hsem, storeTmpl, hd,
    bind, Except.bind, elemAcc_ok hw hal, hsrc, hv, hsv]

/-- A scalar shared store (including b8, b32 and b128) advances after one write. -/
theorem tmpl_store_shared_1 {gd : Option (Nat × Bool)} {a : MemAccess}
    {base : Nat} {dst : Loc} {src : Opnd} {v sv : Value}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .mem a })
    (hr : a.rule = some .threadAccess := by rfl)
    (hs : a.locSpace? = some .shared := by rfl)
    (hb : a.addr.base = .reg base 32 := by rfl)
    (hk : a.kind = .store := by rfl) (hsem : a.sem = .weak := by rfl)
    (hd : effAddr L g t .shared base a.addr.off = .ok dst)
    (hw : 0 < a.elem.width / 8 := by decide) (hal : dst.addr % (a.elem.width / 8) = 0)
    (hsrc : a.srcs = [src] := by rfl) (hsub : t.sub = 0)
    (hv : readValue L g t a.elem.width src = .ok v)
    (hsv : storeValue a.elem.width v = .ok sv) :
    eventTmpl A L g t ins.op = .write { loc := dst, size := a.elem.width / 8 }
      sv.toBytes { t with pc := t.pc + 1, sub := 0 } := by
  have h := tmpl_store_shared_opnd (A := A) hc hcode hr hs hb hk hsem hd hw
    (by simpa [hsrc] using hal) (by simp [hsrc, hsub]) hv hsv
  simpa [Loc.at, hsub, hsrc, afterStore] using h

/-- Each sub-step of a direct shared `st.v2` writes the corresponding source operand. -/
theorem tmpl_store_shared_v2 {gd : Option (Nat × Bool)} {a : MemAccess} {base j : Nat}
    {dst : Loc} {s₀ s₁ src : Opnd} {v sv : Value}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .mem a })
    (hr : a.rule = some .threadAccess := by rfl)
    (hs : a.locSpace? = some .shared := by rfl)
    (hb : a.addr.base = .reg base 32 := by rfl)
    (hk : a.kind = .store := by rfl) (hsem : a.sem = .weak := by rfl)
    (hd : effAddr L g t .shared base a.addr.off = .ok dst)
    (hw : 0 < a.elem.width / 8 := by decide) (hal : dst.addr % (a.elem.width / 8 * 2) = 0)
    (hsrcs : a.srcs = [s₀, s₁] := by rfl) (hsub : t.sub = j)
    (hsrc : [s₀, s₁][j]? = some src)
    (hv : readValue L g t a.elem.width src = .ok v)
    (hsv : storeValue a.elem.width v = .ok sv) :
    eventTmpl A L g t ins.op = .write
      { loc := dst.at (a.elem.width / 8 * j), size := a.elem.width / 8, elem := j }
      sv.toBytes (afterStore t [s₀, s₁]) := by
  have h := tmpl_store_shared_opnd (A := A) hc hcode hr hs hb hk hsem hd hw
    (by simpa [hsrcs] using hal) (by rwa [hsrcs, hsub]) hv hsv
  simpa only [hsrcs, hsub] using h

/-! ## Generic, symbolic shared, and local accesses -/

/-- The decoded instruction takes the `accessTmpl` path. -/
private theorem memTmpl_of_access {a : MemAccess} (hr : a.rule = some .threadAccess)
    (hl : a.locSpace? = none) :
    memTmpl A L g t a = accessTmpl A L g t a := by
  simp [memTmpl, hr, hl]

private theorem weakAccessAcc {a : MemAccess} {loc : Loc}
    (hsem : a.sem = .weak) (hloc : accessLoc L g t a = .ok loc)
    (hlegal : ((a.nc || a.hints.globalOnly || a.vec == 8 ||
      (a.vec == 4 && a.elem.width == 64)) && loc.space != .global) = false)
    (hw : 0 < a.elem.width / 8) (hal : loc.addr % (a.elem.width / 8 * a.vec) = 0) :
    accessAcc L g t a = .ok
      { loc := loc.at (a.elem.width / 8 * t.sub), size := a.elem.width / 8, elem := t.sub } := by
  rw [accessAcc_of_weak hsem]
  simpa only [hloc, hlegal, bind, Except.bind, Bool.false_eq_true, ↓reduceIte]
    using (elemAcc_ok (count := a.vec) (j := t.sub) hw hal)

theorem tmpl_access_load {gd : Option (Nat × Bool)} {a : MemAccess} {loc : Loc}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .mem a })
    (hr : a.rule = some .threadAccess := by rfl)
    (hl : a.locSpace? = none := by rfl)
    (hk : a.kind = .load := by rfl) (hsem : a.sem = .weak := by rfl)
    (hnc : a.nc = false := by rfl)
    (hloc : accessLoc L g t a = .ok loc)
    (hlegal : ((a.hints.globalOnly || a.vec == 8 ||
      (a.vec == 4 && a.elem.width == 64)) && loc.space != .global) = false := by decide)
    (hw : 0 < a.elem.width / 8 := by decide)
    (hal : loc.addr % (a.elem.width / 8 * a.vec) = 0) :
    eventTmpl A L g t ins.op = .read
      { loc := loc.at (a.elem.width / 8 * t.sub), size := a.elem.width / 8, elem := t.sub }
      (afterAccessLoad t a.ext a.elem.width a.regs) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  have ha := weakAccessAcc hsem hloc (by simpa only [hnc, Bool.false_or] using hlegal) hw hal
  simp only [eventTmpl, memTmpl_of_access hr hl, accessTmpl, hk, ha, hnc,
    Bool.false_eq_true, ↓reduceIte]

theorem tmpl_access_store {gd : Option (Nat × Bool)} {a : MemAccess} {loc : Loc}
    {src : Opnd} {v sv : Value} (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .mem a })
    (hr : a.rule = some .threadAccess := by rfl)
    (hl : a.locSpace? = none := by rfl)
    (hk : a.kind = .store := by rfl) (hsem : a.sem = .weak := by rfl)
    (hloc : accessLoc L g t a = .ok loc)
    (hlegal : ((a.nc || a.hints.globalOnly || a.vec == 8 ||
      (a.vec == 4 && a.elem.width == 64)) && loc.space != .global) = false := by decide)
    (hw : 0 < a.elem.width / 8 := by decide)
    (hal : loc.addr % (a.elem.width / 8 * a.vec) = 0)
    (hsrc : a.srcs[t.sub]? = some src)
    (hv : readValue L g t a.elem.width src = .ok v)
    (hsv : storeValue a.elem.width v = .ok sv) :
    eventTmpl A L g t ins.op = .write
      { loc := loc.at (a.elem.width / 8 * t.sub), size := a.elem.width / 8, elem := t.sub }
      sv.toBytes (afterStore t a.srcs) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  simp only [eventTmpl, memTmpl_of_access hr hl, accessTmpl, hk,
    weakAccessAcc hsem hloc hlegal hw hal, hsrc, hv, hsv, bind, Except.bind]

/-- Resolve a generic register pointer using Core's shared-window checks. -/
theorem accessLoc_generic_shared {a : MemAccess} {base width : Nat} {loc : Loc} {off : BitVec 64}
    {issuer cta : Nat}
    (hs : a.space = none) (hb : a.addr.base = .reg base width)
    (hr : t.regs base = some (.ptr width true (.shared issuer cta) off))
    (hread : readSharedAddress L g t width true true (.reg base) = .ok loc)
    (hrange : 0 ≤ (loc.addr : Int) + a.addr.off ∧ (loc.addr : Int) + a.addr.off < 2 ^ 32) :
    accessLoc L g t a = .ok ⟨.shared, loc.cta, ((loc.addr : Int) + a.addr.off).toNat⟩ := by
  simp only [accessLoc, hs, hb, readReg, hr, hread, hrange, and_self, ↓reduceIte,
    bind, Except.bind, pure, Except.pure]

/-- Generic global addressing uses the same 64-bit arithmetic as explicit global addressing. -/
theorem accessLoc_generic_global {a : MemAccess} {base addr : Nat}
    (hs : a.space = none) (hb : a.addr.base = .reg base 64)
    (hr : t.regs base = some (b64 addr)) (ha : addr < 2 ^ 64) :
    accessLoc L g t a = .ok ⟨.global, 0, wrapAddr 64 (BitVec.ofNat 64 addr) a.addr.off⟩ := by
  simp only [accessLoc, hs, hb, readReg, hr, b64, readBits_b64 hr ha, ↓reduceIte,
    bind, Except.bind, pure, Except.pure]

/-- Both widths of local register address use the address operand's wrapping width. -/
theorem accessLoc_local_reg {a : MemAccess} {base width : Nat} {bits : BitVec 64}
    (hs : a.space = some .local) (hb : a.addr.base = .reg base width)
    (hr : readBits L g t width (.reg base) = .ok bits) :
    accessLoc L g t a = .ok ⟨.local, g, wrapAddr width bits a.addr.off⟩ := by
  simp only [accessLoc, hs, hb, hr, bind, Except.bind, pure, Except.pure]

/-- A generic load from a resolved shared pointer, with the access extension preserved. -/
theorem site_load_generic_shared {gd : Option (Nat × Bool)} {a : MemAccess} {cta addr : Nat}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .mem a })
    (hs : a.space = none := by rfl) (hr : a.rule = some .threadAccess := by rfl)
    (hk : a.kind = .load := by rfl) (hsem : a.sem = .weak := by rfl)
    (hnc : a.nc = false := by rfl)
    (hloc : accessLoc L g t a = .ok ⟨.shared, cta, addr⟩)
    (hlegal : (a.hints.globalOnly || a.vec == 8 || (a.vec == 4 && a.elem.width == 64)) =
      false := by decide)
    (hw : 0 < a.elem.width / 8 := by decide) (hal : addr % (a.elem.width / 8 * a.vec) = 0)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    ∃ bs, bs.length = a.elem.width / 8 ∧
      e = ⟨pc, .rd
        { loc := ⟨.shared, cta, addr + a.elem.width / 8 * t.sub⟩
          size := a.elem.width / 8, elem := t.sub } bs⟩ ∧
      o = some (afterAccessLoad t a.ext a.elem.width a.regs bs) := by
  have hl : a.locSpace? = none := by simp [MemAccess.locSpace?, hs]
  rw [tmpl_access_load hc hcode hr hl hk hsem hnc hloc
    (by simp only [hlegal, Bool.false_and]) hw hal] at hf
  exact hf

/-- A generic load whose decoded address resolves to global memory. -/
theorem site_load_generic_global {gd : Option (Nat × Bool)} {a : MemAccess} {addr : Nat}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .mem a })
    (hs : a.space = none := by rfl) (hr : a.rule = some .threadAccess := by rfl)
    (hk : a.kind = .load := by rfl) (hsem : a.sem = .weak := by rfl)
    (hnc : a.nc = false := by rfl)
    (hloc : accessLoc L g t a = .ok ⟨.global, 0, addr⟩)
    (hw : 0 < a.elem.width / 8 := by decide) (hal : addr % (a.elem.width / 8 * a.vec) = 0)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    ∃ bs, bs.length = a.elem.width / 8 ∧
      e = ⟨pc, .rd
        { loc := ⟨.global, 0, addr + a.elem.width / 8 * t.sub⟩
          size := a.elem.width / 8, elem := t.sub } bs⟩ ∧
      o = some (afterAccessLoad t a.ext a.elem.width a.regs bs) := by
  have hl : a.locSpace? = none := by simp [MemAccess.locSpace?, hs]
  rw [tmpl_access_load hc hcode hr hl hk hsem hnc hloc (by simp) hw hal] at hf
  exact hf

theorem tmpl_store_generic_shared {gd : Option (Nat × Bool)} {a : MemAccess} {cta addr : Nat}
    {src : Opnd} {v sv : Value} (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .mem a })
    (hs : a.space = none := by rfl) (hr : a.rule = some .threadAccess := by rfl)
    (hk : a.kind = .store := by rfl) (hsem : a.sem = .weak := by rfl)
    (hloc : accessLoc L g t a = .ok ⟨.shared, cta, addr⟩)
    (hlegal : (a.nc || a.hints.globalOnly || a.vec == 8 || (a.vec == 4 && a.elem.width == 64)) =
      false := by decide)
    (hw : 0 < a.elem.width / 8 := by decide) (hal : addr % (a.elem.width / 8 * a.vec) = 0)
    (hsrc : a.srcs[t.sub]? = some src)
    (hv : readValue L g t a.elem.width src = .ok v) (hsv : storeValue a.elem.width v = .ok sv) :
    eventTmpl A L g t ins.op = .write
      { loc := ⟨.shared, cta, addr + a.elem.width / 8 * t.sub⟩,
        size := a.elem.width / 8, elem := t.sub } sv.toBytes (afterStore t a.srcs) := by
  have hl : a.locSpace? = none := by simp [MemAccess.locSpace?, hs]
  exact tmpl_access_store hc hcode hr hl hk hsem hloc
    (by simp only [hlegal, Bool.false_and]) hw hal hsrc hv hsv

theorem site_store_generic_shared {gd : Option (Nat × Bool)} {a : MemAccess} {cta addr : Nat}
    {src : Opnd} {v sv : Value} (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .mem a })
    (hs : a.space = none := by rfl) (hr : a.rule = some .threadAccess := by rfl)
    (hk : a.kind = .store := by rfl) (hsem : a.sem = .weak := by rfl)
    (hloc : accessLoc L g t a = .ok ⟨.shared, cta, addr⟩)
    (hlegal : (a.nc || a.hints.globalOnly || a.vec == 8 || (a.vec == 4 && a.elem.width == 64)) =
      false := by decide)
    (hw : 0 < a.elem.width / 8 := by decide) (hal : addr % (a.elem.width / 8 * a.vec) = 0)
    (hsrc : a.srcs[t.sub]? = some src)
    (hv : readValue L g t a.elem.width src = .ok v) (hsv : storeValue a.elem.width v = .ok sv)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨pc, .wr
        { loc := ⟨.shared, cta, addr + a.elem.width / 8 * t.sub⟩
          size := a.elem.width / 8, elem := t.sub } sv.toBytes⟩ ∧
      o = some (afterStore t a.srcs) := by
  rwa [tmpl_store_generic_shared hc hcode hs hr hk hsem hloc hlegal hw hal hsrc hv hsv] at hf

/-- A generic shared `st.v4` emits the write for the current sub-step. -/
theorem tmpl_st_generic_v4_shared {gd : Option (Nat × Bool)} {a : MemAccess} {cta addr : Nat}
    {src : Opnd} {v sv : Value} (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .mem a })
    (hs : a.space = none := by rfl) (hr : a.rule = some .threadAccess := by rfl)
    (hk : a.kind = .store := by rfl) (hsem : a.sem = .weak := by rfl)
    (hloc : accessLoc L g t a = .ok ⟨.shared, cta, addr⟩)
    (hvec : a.vec = 4 := by rfl)
    (hlegal : (a.nc || a.hints.globalOnly || a.elem.width == 64) = false := by decide)
    (hw : 0 < a.elem.width / 8 := by decide) (hal : addr % (a.elem.width / 8 * 4) = 0)
    (hsrc : a.srcs[t.sub]? = some src)
    (hv : readValue L g t a.elem.width src = .ok v) (hsv : storeValue a.elem.width v = .ok sv) :
    eventTmpl A L g t ins.op = .write
      { loc := ⟨.shared, cta, addr + a.elem.width / 8 * t.sub⟩,
        size := a.elem.width / 8, elem := t.sub } sv.toBytes (afterStore t a.srcs) :=
  tmpl_store_generic_shared hc hcode hs hr hk hsem hloc
    (by simpa only [hvec, show ((4 : Nat) == 8) = false by decide, beq_self_eq_true,
      Bool.or_false, Bool.true_and] using hlegal) hw (by rwa [hvec]) hsrc hv hsv

theorem tmpl_st_generic_global_1 {gd : Option (Nat × Bool)} {a : MemAccess} {addr : Nat}
    {src : Opnd} {v sv : Value} (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .mem a })
    (hs : a.space = none := by rfl) (hr : a.rule = some .threadAccess := by rfl)
    (hk : a.kind = .store := by rfl) (hsem : a.sem = .weak := by rfl)
    (hloc : accessLoc L g t a = .ok ⟨.global, 0, addr⟩)
    (hvec : a.vec = 1 := by rfl) (hsrc : a.srcs = [src] := by rfl) (hsub : t.sub = 0)
    (hw : 0 < a.elem.width / 8 := by decide) (hal : addr % (a.elem.width / 8) = 0)
    (hv : readValue L g t a.elem.width src = .ok v) (hsv : storeValue a.elem.width v = .ok sv) :
    eventTmpl A L g t ins.op = .write
      { loc := ⟨.global, 0, addr⟩, size := a.elem.width / 8 } sv.toBytes
      { t with pc := t.pc + 1, sub := 0 } := by
  have hl : a.locSpace? = none := by simp [MemAccess.locSpace?, hs]
  have h := tmpl_access_store (A := A) hc hcode hr hl hk hsem hloc (by simp) hw
    (by simpa [hvec] using hal) (by simp [hsrc, hsub]) hv hsv
  simpa [hsrc, hsub, Loc.at, afterStore] using h

/-- A shared symbol is relative to the launch's shared base and wraps at 32 bits. -/
theorem accessLoc_sharedSym {a : MemAccess} {win : SharedWindow} {sym : Nat}
    (hs : a.space = some (.shared win)) (hb : a.addr.base = .sharedSym sym) :
    accessLoc L g t a = .ok
      ⟨.shared, g / L.block,
        wrapAddr 32 (BitVec.ofNat 64 (L.sharedBase + sym)) a.addr.off⟩ := by
  simp [accessLoc, hs, hb, pure, Except.pure]


/-- Read an element of a shared-symbol load, using the whole vector's alignment. -/
theorem tmpl_load_sharedSym_vec {gd : Option (Nat × Bool)} {a : MemAccess}
    {win : SharedWindow} {sym addr : Nat}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .mem a })
    (hs : a.space = some (.shared win) := by rfl) (hb : a.addr.base = .sharedSym sym := by rfl)
    (hr : a.rule = some .threadAccess := by rfl)
    (hk : a.kind = .load := by rfl) (hsem : a.sem = .weak := by rfl)
    (hnc : a.nc = false := by rfl)
    (haddr : wrapAddr 32 (BitVec.ofNat 64 (L.sharedBase + sym)) a.addr.off = addr)
    (hlegal : (a.hints.globalOnly || a.vec == 8 || (a.vec == 4 && a.elem.width == 64)) =
      false := by decide)
    (hw : 0 < a.elem.width / 8 := by decide) (hal : addr % (a.elem.width / 8 * a.vec) = 0) :
    eventTmpl A L g t ins.op = .read
      { loc := ⟨.shared, g / L.block, addr + a.elem.width / 8 * t.sub⟩,
        size := a.elem.width / 8, elem := t.sub }
      (afterAccessLoad t a.ext a.elem.width a.regs) := by
  have hl : a.locSpace? = none := by simp [MemAccess.locSpace?, hb]
  exact tmpl_access_load hc hcode hr hl hk hsem hnc
    (by rw [accessLoc_sharedSym (L := L) (g := g) (t := t) hs hb, haddr])
    (by simp only [hlegal, Bool.false_and]) hw hal

/-- Write an element of a shared-symbol store from any supported operand. -/
theorem tmpl_store_sharedSym_vec {gd : Option (Nat × Bool)} {a : MemAccess}
    {win : SharedWindow} {sym addr : Nat} {src : Opnd} {v sv : Value}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .mem a })
    (hs : a.space = some (.shared win) := by rfl) (hb : a.addr.base = .sharedSym sym := by rfl)
    (hr : a.rule = some .threadAccess := by rfl)
    (hk : a.kind = .store := by rfl) (hsem : a.sem = .weak := by rfl)
    (haddr : wrapAddr 32 (BitVec.ofNat 64 (L.sharedBase + sym)) a.addr.off = addr)
    (hlegal : (a.nc || a.hints.globalOnly || a.vec == 8 || (a.vec == 4 && a.elem.width == 64)) =
      false := by decide)
    (hw : 0 < a.elem.width / 8 := by decide) (hal : addr % (a.elem.width / 8 * a.vec) = 0)
    (hsrc : a.srcs[t.sub]? = some src)
    (hv : readValue L g t a.elem.width src = .ok v) (hsv : storeValue a.elem.width v = .ok sv) :
    eventTmpl A L g t ins.op = .write
      { loc := ⟨.shared, g / L.block, addr + a.elem.width / 8 * t.sub⟩,
        size := a.elem.width / 8, elem := t.sub } sv.toBytes (afterStore t a.srcs) := by
  have hl : a.locSpace? = none := by simp [MemAccess.locSpace?, hb]
  exact tmpl_access_store hc hcode hr hl hk hsem
    (by rw [accessLoc_sharedSym (L := L) (g := g) (t := t) hs hb, haddr])
    (by simp only [hlegal, Bool.false_and]) hw hal hsrc hv hsv

/-- An extended shared byte load reads one byte and zero-extends its result to 32 bits. -/
theorem tmpl_load_shared_u8 {gd : Option (Nat × Bool)} {a : MemAccess}
    {cta addr d : Nat} (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .mem a })
    (hr : a.rule = some .threadAccess := by rfl)
    (hk : a.kind = .load := by rfl) (hsem : a.sem = .weak := by rfl)
    (hnc : a.nc = false := by rfl) (hh : a.hints.globalOnly = false := by rfl)
    (hext : a.ext = .zero 32 := by rfl) (hw : a.elem.width = 8 := by rfl)
    (hvec : a.vec = 1 := by rfl) (hd : a.regs = [d] := by rfl) (hsub : t.sub = 0)
    (hloc : accessLoc L g t a = .ok ⟨.shared, cta, addr⟩) :
    eventTmpl A L g t ins.op = .read { loc := ⟨.shared, cta, addr⟩, size := 1 }
      (afterAccessLoad t (.zero 32) 8 [d]) := by
  have hl : a.locSpace? = none := by simp [MemAccess.locSpace?, hext]
  have h := tmpl_access_load (A := A) hc hcode hr hl hk hsem hnc hloc
    (by simp only [hh, hvec, show ((1 : Nat) == 8) = false by decide,
      show ((1 : Nat) == 4) = false by decide, Bool.false_or, Bool.false_and]) (by simp [hw])
    (by simpa only [hw, hvec, Nat.mul_one] using Nat.mod_one addr)
  simpa [Loc.at, hsub, hw, hd, hext] using h

/-- A weak local store, including a 32- or 64-bit scalar or either element of a vector. -/
theorem tmpl_store_local {gd : Option (Nat × Bool)} {a : MemAccess} {addr : Nat}
    {src : Opnd} {v sv : Value} (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .mem a })
    (hs : a.space = some .local := by rfl) (hr : a.rule = some .threadAccess := by rfl)
    (hk : a.kind = .store := by rfl) (hsem : a.sem = .weak := by rfl)
    (hloc : accessLoc L g t a = .ok ⟨.local, g, addr⟩)
    (hlegal : (a.nc || a.hints.globalOnly || a.vec == 8 || (a.vec == 4 && a.elem.width == 64)) =
      false := by decide)
    (hw : 0 < a.elem.width / 8 := by decide) (hal : addr % (a.elem.width / 8 * a.vec) = 0)
    (hsrc : a.srcs[t.sub]? = some src)
    (hv : readValue L g t a.elem.width src = .ok v) (hsv : storeValue a.elem.width v = .ok sv) :
    eventTmpl A L g t ins.op = .write
      { loc := ⟨.local, g, addr + a.elem.width / 8 * t.sub⟩,
        size := a.elem.width / 8, elem := t.sub } sv.toBytes (afterStore t a.srcs) := by
  have hl : a.locSpace? = none := by simp [MemAccess.locSpace?, hs]
  exact tmpl_access_store hc hcode hr hl hk hsem hloc
    (by simp only [hlegal, Bool.false_and]) hw hal hsrc hv hsv

/-- A weak local load retaining its extension, including `.same` and `.sign 64`. -/
theorem tmpl_load_local_ext {gd : Option (Nat × Bool)} {a : MemAccess} {addr : Nat}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .mem a })
    (hs : a.space = some .local := by rfl) (hr : a.rule = some .threadAccess := by rfl)
    (hk : a.kind = .load := by rfl) (hsem : a.sem = .weak := by rfl)
    (hnc : a.nc = false := by rfl)
    (hloc : accessLoc L g t a = .ok ⟨.local, g, addr⟩)
    (hlegal : (a.hints.globalOnly || a.vec == 8 || (a.vec == 4 && a.elem.width == 64)) =
      false := by decide)
    (hw : 0 < a.elem.width / 8 := by decide) (hal : addr % (a.elem.width / 8 * a.vec) = 0) :
    eventTmpl A L g t ins.op = .read
      { loc := ⟨.local, g, addr + a.elem.width / 8 * t.sub⟩,
        size := a.elem.width / 8, elem := t.sub }
      (afterAccessLoad t a.ext a.elem.width a.regs) := by
  have hl : a.locSpace? = none := by simp [MemAccess.locSpace?, hs]
  exact tmpl_access_load hc hcode hr hl hk hsem hnc hloc
    (by simp only [hlegal, Bool.false_and]) hw hal

/-- The template at either sub-step of a two-element local load. -/
theorem tmpl_load_local_v2 {gd : Option (Nat × Bool)} {a : MemAccess} {addr j d₀ d₁ : Nat}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .mem a })
    (hs : a.space = some .local := by rfl) (hr : a.rule = some .threadAccess := by rfl)
    (hk : a.kind = .load := by rfl) (hsem : a.sem = .weak := by rfl)
    (hnc : a.nc = false := by rfl) (hh : a.hints.globalOnly = false := by rfl)
    (hvec : a.vec = 2 := by rfl) (hd : a.regs = [d₀, d₁] := by rfl)
    (hloc : accessLoc L g t a = .ok ⟨.local, g, addr⟩) (hsub : t.sub = j)
    (hw : 0 < a.elem.width / 8 := by decide) (hal : addr % (a.elem.width / 8 * 2) = 0) :
    eventTmpl A L g t ins.op = .read
      { loc := ⟨.local, g, addr + a.elem.width / 8 * j⟩, size := a.elem.width / 8, elem := j }
      (afterAccessLoad t a.ext a.elem.width [d₀, d₁]) := by
  have h := tmpl_load_local_ext (A := A) hc hcode hs hr hk hsem hnc hloc
    (by simp only [hh, hvec, show ((2 : Nat) == 8) = false by decide,
      show ((2 : Nat) == 4) = false by decide, Bool.false_or, Bool.false_and]) hw
    (by rwa [hvec])
  simpa only [hsub, hd] using h

/-! ## Non-bulk `cp.async` sites -/

/-- Exact template for a full-size `cp.async` without cache policy. -/
theorem tmpl_async_copy {gd : Option (Nat × Bool)} {db doff sb soff d s size : Nat}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some
      { guard := gd, op := .cpAsync db (doff : Int) sb (soff : Int) size .full none })
    (hd : t.regs db = some (b32 d)) (hda : d + doff < 2 ^ 32)
    (hs : t.regs sb = some (b64 s)) (hsa : s + soff < 2 ^ 64)
    (hsz : 0 < size) (hdal : (d + doff) % size = 0) (hsal : (s + soff) % size = 0) :
    eventTmpl A L g t ins.op =
      .copy (AsyncCopy.Spec.mk { loc := ⟨.global, 0, s + soff⟩, size := size }
        { loc := ⟨.shared, g / L.block, d + doff⟩, size := size }
        .asyncGroup .whole none true none) (PTX.next t) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  simp only [eventTmpl, cpAsyncTmpl, effAddr_shared_off hd hda, effAddr_global_off hs hsa,
    cpAsyncSourceSize, bulkPolicy, hsz, hdal, hsal, and_self, ↓reduceIte, bind, Except.bind,
    pure, Except.pure, ofExec]

/-- Full-size `cp.async` without cache policy. -/
theorem site_async_copy {gd : Option (Nat × Bool)} {db doff sb soff d s size : Nat}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some
      { guard := gd, op := .cpAsync db (doff : Int) sb (soff : Int) size .full none })
    (hd : t.regs db = some (b32 d)) (hda : d + doff < 2 ^ 32)
    (hs : t.regs sb = some (b64 s)) (hsa : s + soff < 2 ^ 64)
    (hsz : 0 < size) (hdal : (d + doff) % size = 0) (hsal : (s + soff) % size = 0)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨pc, .copy (AsyncCopy.Spec.mk { loc := ⟨.global, 0, s + soff⟩, size := size }
      { loc := ⟨.shared, g / L.block, d + doff⟩, size := size }
      .asyncGroup .whole none true none)⟩ ∧ o = some (PTX.next t) := by
  rw [tmpl_async_copy hc hcode hd hda hs hsa hsz hdal hsal] at hf
  exact hf

/-- A sized `cp.async` reads only the prefix named by its source-size operand. -/
theorem tmpl_async_copy_size {gd : Option (Nat × Bool)} {db sb size : Nat} {doff soff : Int}
    {srcSize : Opnd} {policy : Option Opnd} {d s : Loc} {n : BitVec 64}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some
      { guard := gd, op := .cpAsync db doff sb soff size (.size srcSize) policy })
    (hd : effAddr L g t .shared db doff = .ok d) (hs : effAddr L g t .global sb soff = .ok s)
    (hsz : 0 < size) (hdal : d.addr % size = 0) (hsal : s.addr % size = 0)
    (hn : readBits L g t 32 srcSize = .ok n) (hle : n.toNat ≤ size)
    (hp : bulkPolicy L g t policy = .ok () := by rfl) :
    eventTmpl A L g t ins.op = .copy
      (AsyncCopy.Spec.mk { loc := s, size := n.toNat } { loc := d, size := size }
        .asyncGroup .whole none true none) (PTX.next t) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  simp [eventTmpl, cpAsyncTmpl, hd, hs, hsz, hdal, hsal, cpAsyncSourceSize, hn, hle, hp,
    bind, Except.bind, pure, Except.pure, ofExec]

theorem site_async_copy_size {gd : Option (Nat × Bool)} {db sb size : Nat} {doff soff : Int}
    {srcSize : Opnd} {policy : Option Opnd} {d s : Loc} {n : BitVec 64}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some
      { guard := gd, op := .cpAsync db doff sb soff size (.size srcSize) policy })
    (hd : effAddr L g t .shared db doff = .ok d) (hs : effAddr L g t .global sb soff = .ok s)
    (hsz : 0 < size) (hdal : d.addr % size = 0) (hsal : s.addr % size = 0)
    (hn : readBits L g t 32 srcSize = .ok n) (hle : n.toNat ≤ size)
    (hp : bulkPolicy L g t policy = .ok () := by rfl)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨pc, .copy (AsyncCopy.Spec.mk { loc := s, size := n.toNat } { loc := d, size := size }
      .asyncGroup .whole none true none)⟩ ∧
      o = some (PTX.next t) := by
  rwa [tmpl_async_copy_size hc hcode hd hs hsz hdal hsal hn hle hp] at hf

/-- Both the generic and explicitly shared forms of `cp.async.mbarrier.arrive`. -/
theorem tmpl_async_arrive {gd : Option (Nat × Bool)} {noinc generic : Bool}
    {base : Nat} {off : Int} {m : Loc} (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .cpAsyncArrive noinc base off generic })
    (hm : (if generic then genericSharedLoc L g t false base off else mbarLoc L g t base off) =
      .ok m) (hal : generic = true → m.addr % 8 = 0) :
    eventTmpl A L g t ins.op = .asyncArrive m noinc (PTX.next t) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  cases generic
  · simp only [Bool.false_eq_true, ↓reduceIte] at hm
    simp [eventTmpl, cpAsyncTmpl, hm, bind, Except.bind, pure, Except.pure, ofExec]
  · simp only [↓reduceIte] at hm
    simp [eventTmpl, cpAsyncTmpl, hm, hal rfl, bind, Except.bind, pure, Except.pure, ofExec]

theorem site_async_arrive {gd : Option (Nat × Bool)} {noinc generic : Bool}
    {base : Nat} {off : Int} {m : Loc} (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .cpAsyncArrive noinc base off generic })
    (hm : (if generic then genericSharedLoc L g t false base off else mbarLoc L g t base off) =
      .ok m) (hal : generic = true → m.addr % 8 = 0)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨pc, .asyncArrive m noinc⟩ ∧ o = some (PTX.next t) := by
  rwa [tmpl_async_arrive hc hcode hm hal] at hf

/-- Exact template for `cp.async.commit_group`. -/
theorem tmpl_async_commit {gd : Option (Nat × Bool)} (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .cpAsyncCommit }) :
    eventTmpl A L g t ins.op = .asyncCommit (PTX.next t) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  rfl

/-- `cp.async.commit_group` site. -/
theorem site_async_commit {gd : Option (Nat × Bool)} (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .cpAsyncCommit })
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨pc, .asyncCommit⟩ ∧ o = some (PTX.next t) := by
  rw [tmpl_async_commit hc hcode] at hf
  exact hf

/-- Exact template for `cp.async.wait_group n`. -/
theorem tmpl_async_wait {gd : Option (Nat × Bool)} {n : Nat} (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .cpAsyncWait false n }) :
    eventTmpl A L g t ins.op = .asyncWait n (PTX.next t) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  rfl

/-- `cp.async.wait_group n` site. -/
theorem site_async_wait {gd : Option (Nat × Bool)} {n : Nat} (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .cpAsyncWait false n })
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨pc, .asyncWait n⟩ ∧ o = some (PTX.next t) := by
  rw [tmpl_async_wait hc hcode] at hf
  exact hf

end
end PTX.V5
