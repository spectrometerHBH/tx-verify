-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.Flow.MemTmpl
public import Lemmas.Flow.Async
public import Lemmas.V5.Cert.CodeCert

@[expose] public section

/-! # Template-first memory & `cp.async` event-site combinators (`SiteStep.Mem`)

Imports only `MemTmpl`, `Async`, and `CodeCert` (no TMA or TC dependencies). Every site combinator
first proves the exact `eventTmpl` equation (`tmpl_<op>`) and then derives the `Fires` corollary
(`site_<op>`) in 2–4 lines. -/

namespace PTX.V5
open PTX PTX.Proof PTX.Flow PTX.V5.Cert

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
  rw [memTmpl_load hr hs hb hk hsem, hnc, hoff, hd]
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
  rw [memTmpl_load hr hs hb hk hsem, hnc, hoff, hd]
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
  rw [memTmpl_load hr hs hb hk hsem, hnc, hoff, hd]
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
  rw [memTmpl_store hr hs hb hk hsem, hoff, hsrcs]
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
  rw [memTmpl_store hr hs hb hk hsem, hoff, hsrcs]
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
  rw [memTmpl_load hr hs hb hk hsem, hnc, hoff, hd]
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
  rw [memTmpl_load hr hs hb hk hsem, hnc, hoff, hd]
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
  rw [memTmpl_store hr hs hb hk hsem, hoff, hsrcs]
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
  rw [memTmpl_store hr hs hb hk hsem, hoff, hsrcs]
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
