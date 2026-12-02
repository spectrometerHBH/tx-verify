-- SPDX-License-Identifier: Apache-2.0
module
import Tactics.KernelRfl
public import Kernels.Fp16Gemm8192.Proof.Ref.ConsumerV5Load
import Kernels.Fp16Gemm8192.Proof.Cert.Shard4
import Kernels.Fp16Gemm8192.Proof.Cert.Paths4
import Kernels.Fp16Gemm8192.Proof.Cert.Regs
import Lemmas.V5.Arith
import Lemmas.V5.Cert.ShardLookup
import Lemmas.V5.Cert.UnrollCheck
import Lemmas.V5.SiteStep
import Lemmas.V5.SiteStep.Tc
import Tactics.PccClose
public section
/-! # Pure-PCC v5.3 consumer epilogue (8× slices), exit, and master `step_cons` -/
namespace PTX.Kernels.Fp16Gemm8192.Proof.Consumer
open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain PTX.V5.Cert PTX.V5.Arith
noncomputable section
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t u : TState}
  {e : Event} {ins : Instr}
local macro "prod_run" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| pcc_run [execLocalA_prod_int, execLocalA_prod_move, execLocalA_prod_bra,
    execLocalA_prod_addr, $ts,*])
local macro "fdec" : tactic => `(tactic| (simp only [List.map_cons, List.map_nil]; decide))
local macro "rto" : tactic => `(tactic| simp only [PTX.V5.Tactics.reduceToRegsOver])
local macro "rtob" : tactic => `(tactic| simp only [PTX.V5.Tactics.reduceToRegsOver, b32])
local macro "m_simp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [bind, Except.bind, pure, Except.pure, $ts,*])
local macro "l_int" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (rw [execLocalA_prod_int, execLocal_int rfl]; m_simp [execInt, DType.width, readValue, readBits,
    readReg, b32, PTX.next, setReg, $ts,*]))
local macro "l_mov" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (rw [execLocalA_prod_move, execLocal_move rfl]; m_simp [execMove, readValue, readBits, SReg.width,
    DType.width, Value.bytes, $ts,*]))
private abbrev st (t : TState) (r : Nat) (v : Value) : TState := PTX.next (setReg t r v)
local macro "sp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [st, PTX.next, setReg, ↓reduceIte, $ts,*])
local macro "land" d':term "," hn:term "," hc:term "," hi:term : tactic =>
  `(tactic| (refine cons_land_ex (d' := $d') $hn $hc ?_ $hi; apply Exists.intro; refine ⟨?_, ?_⟩))
private abbrev cpc := Ref.refPcs.consPc
private def sAtE (pc : Nat) := shardInstr Cert.Shard4.shardCode Cert.Shard4.basePc pc
private def sReg (pc : Nat) (f : Instr → Nat) := ((sAtE pc).map f).getD 0
private theorem regAt_sAtE {pc} {f : Instr → Nat} (h : (sAtE pc).isSome = true) :
    regAt pc f = sReg pc f := by
  unfold regAt sReg; cases hi : sAtE pc with
  | none => simp [hi] at h | some ins => rw [shard_code Cert.Shard4.shardCode_ok hi]
private theorem regAt_eqE {pc} {f : Instr → Nat} {r : Nat} (h : (sAtE pc).map f = some r) :
    regAt pc f = r := by rw [regAt_sAtE (by cases hi : sAtE pc <;> simp_all), sReg, h]; rfl
local macro "rw_r" r:term "," n:term : tactic =>
  `(tactic| rw [show $r = $n from regAt_eqE (by decide +kernel)])
local macro "rw_rh" r:term "," n:term "," h:ident : tactic =>
  `(tactic| rw [show $r = $n from regAt_eqE (by decide +kernel)] at $h:ident)
private def stAddr (b : Fin 2) (i : Fin 4) := sReg (cpc (.store ⟨b.val, by omega⟩ i 0)) memAddrReg
private def stSrcs (k : Fin 8) (i : Fin 4) :=
  (List.finRange 4).map fun el => sReg (cpc (.store k i 0)) (memSrcReg el.val)
private def tmaR (k : Fin 8) (f : Instr → Nat) := sReg (cpc (.tma k)) f
private def epiLP (k : Fin 8) := sReg (cpc (.barB k) + 1) guardReg
private def postTP (k : Fin 8) := sReg (cpc (.tma k) + 1) (dstReg 0)
private def epiTmp (k : Fin 8) (idx : Nat) := sReg (cpc (.fence k) + 1 + idx) (dstReg 0)
private theorem rStoreAddr_shard (b : Fin 2) (i : Fin 4) : rStoreAddr b i = stAddr b i :=
  regAt_sAtE (by revert b i; decide +kernel)
private theorem rStoreSrc_shard (k : Fin 8) (i el : Fin 4) :
    rStoreSrc k i el = (stSrcs k i).getD el.val 0 := by
  rw [rStoreSrc, regAt_sAtE (by revert k i; decide +kernel), stSrcs]
  simp [List.getD_eq_getElem?_getD, el.isLt]
private theorem rTma_shard (k : Fin 8) :
    rTmaMap k = tmaR k tmaMapReg ∧ rTmaC1 k = tmaR k (tmaCoordReg 0) ∧
    rTmaC2 k = tmaR k (tmaCoordReg 1) ∧ rTmaPolicy k = tmaR k tmaPolicyReg ∧
    rEpiLeadPred k = epiLP k := by
  refine ⟨regAt_sAtE ?_, regAt_sAtE ?_, regAt_sAtE ?_, regAt_sAtE ?_, regAt_sAtE ?_⟩ <;>
    (revert k; decide +kernel)
private theorem rStageBase_tma (k : Fin 8) :
    rStageBase ⟨k.val % 2, by omega⟩ = tmaR k tmaSrcReg := by
  rw [rStageBase, regAt_sAtE (by revert k; decide +kernel)]; revert k; decide +kernel
private def notPackReg (r : Nat) : Bool := (List.finRange 8).all fun k =>
  (List.finRange 4).all fun i => (List.finRange 4).all fun el => r != (stSrcs k i).getD el.val 0
private def notEpiLive (r : Nat) : Bool :=
  r != 47 && r != 48 && r != 894 && notSetupReg r && r != 887 && r != 888 && r != 889 &&
  r != 890 && r != 892 && r != 891 && r != 143 && notPackReg r
private theorem all_epiSlices_ok (k : Fin 8) :
    cpc (.barA k) = cpc (.drain k) + 1 ∧ cpc (.barB k) = cpc (.barA k) + 5 ∧
    cpc (.fence k) = cpc (.barB k) + 2 ∧ cpc (.commit k) = cpc (.tma k) + 2 ∧
    (∀ i : Fin 4, cpc (.store k i 0) = cpc (.barA k) + 1 + i.val) ∧
    notEpiLive (postTP k) = true ∧ (if h : k.val + 1 < 8 then
      cpc (.drain ⟨k.val + 1, h⟩) = cpc (.commit k) + 1 ∧ postTP k = epiLP ⟨k.val + 1, h⟩
      else postTP k = 19) := by revert k; decide +kernel
private abbrev storeMa (k : Fin 8) (i : Fin 4) : MemAccess :=
  { kind := .store, space := some (.shared .cta), sem := .weak, elem := .int .u 32, vec := 4,
    addr := ⟨.reg (stAddr ⟨k.val % 2, by omega⟩ i) 32, 0⟩, srcs := (stSrcs k i).map .reg }
private theorem code_epi8 (pc : Fin 8 → Nat) (ins : Fin 8 → Instr)
    (h : checkSliceFin Cert.Shard4.shardCode Cert.Shard4.basePc pc ins) (k : Fin 8) :
    kernel.code[pc k]? = some (ins k) := shard_code_fin Cert.Shard4.shardCode_ok h k
private theorem code_store_ki (k : Fin 8) (i : Fin 4) :
    kernel.code[cpc (.store k i 0)]? = some ⟨none, .mem (storeMa k i)⟩ := by
  let p : Fin 32 := ⟨4 * k.val + i.val, by omega⟩
  have h := shard_code_fin (N := 32) (pc := fun p : Fin 32 => cpc (.store ⟨p.val / 4, by omega⟩
    ⟨p.val % 4, by omega⟩ 0)) (ins := fun p : Fin 32 => ⟨none, .mem (storeMa ⟨p.val / 4, by omega⟩
    ⟨p.val % 4, by omega⟩)⟩) Cert.Shard4.shardCode_ok (by kernel_rfl) p
  simp only [show p.val / 4 = k.val by dsimp [p]; omega,
    show p.val % 4 = i.val by dsimp [p]; omega, Fin.eta] at h; exact h
private abbrev intI (op : IntOp) (ty : DType) (d : Nat) (ss : List Opnd) : Instr :=
  ⟨none, .int ⟨op, ty, false, [some d], ss⟩⟩
private abbrev movI (ty : DType) (d : Nat) (s : Opnd) : Instr :=
  ⟨none, .move ⟨.scalar, ty, [some d], [s]⟩⟩
private def fenceTail (k : Fin 8) (pc0 off : Nat) : List (Nat × Instr) :=
  [(pc0 + off + 0, intI .shl (.int .b 32) (epiTmp k (off + 0)) [.reg 887, .imm 9]),
   (pc0 + off + 1, movI (.int .u 32) (epiTmp k (off + 1)) (.sreg ⟨.clusterCtaid, some .x⟩)),
   (pc0 + off + 2, intI .shl (.int .b 32) (epiTmp k (off + 2)) [.reg (epiTmp k (off + 1)), .imm 8]),
   (pc0 + off + 3, intI .or (.int .b 32) (epiTmp k (off + 3)) [.reg (epiTmp k (off + 0)), .reg 54]),
   (pc0 + off + 4, intI .add (.int .s 32) (tmaR k (tmaCoordReg 1))
      [.reg (epiTmp k (off + 3)), .reg (epiTmp k (off + 2))]),
   (pc0 + off + 5, ⟨none, .addr (.cvta false .param 64 (tmaR k tmaMapReg) (.reg 894))⟩),
   (pc0 + off + 6, movI (.int .b 64) (tmaR k tmaPolicyReg) (.imm 1364590687093260288))]
private def fenceSpec : UnrollSpec (Fin 8) :=
  ⟨fun k => let pc0 := cpc (.fence k) + 1; if k.val = 0 then
      (pc0, intI .shl (.int .b 32) (tmaR k (tmaCoordReg 0)) [.reg 888, .imm 8]) :: fenceTail k pc0 1
    else (pc0, intI .shl (.int .b 32) (epiTmp k 0) [.reg 888, .imm 8]) ::
      (pc0 + 1, intI .or (.int .b 32) (tmaR k (tmaCoordReg 0))
        [.reg (epiTmp k 0), .imm (32 * k.val : Int)]) :: fenceTail k pc0 2, List.finRange 8⟩
private theorem fenceSpec_ok : checkUnrollCode kernel fenceSpec :=
  checkCodeTable_of_slice_extractAt (pcs := fenceSpec.allEntries.map Prod.fst)
    Cert.Shard4.shardCode_ok (by kernel_rfl)
private theorem tau1 {ins : Instr} {t' : TState} (hc : kernel.code[t.pc]? = some ins)
    (he : execInstr Prod L g ins t = some t') :
    Relation.ReflTransGen (Tau kernel Prod L g) t t' :=
  run_rtg (runPath_generic (path := [(t.pc, ins)]) (by simp [checkCodeTable, hc])
    (execPath_step rfl he rfl))
/-! ## Event-spec lemmas for Epilogue & Exit sites -/
private abbrev barI : Instr := ⟨none, .barSyncN (.reg Cert.Regs.reg_bar_4_val) (.imm 128) true⟩
theorem tmpl_drain (k : Fin 8) (hc : kernel.code[Ref.refPcs.consPc (.drain k)]? = some ins) :
    eventTmpl Prod L g t ins.op = .bulkWait .read 1 (PTX.next t) :=
  tmpl_bulk_wait hc (code_epi8 (cpc ∘ .drain) (fun _ => ⟨none, .bulkWait .read 1⟩)
    (by kernel_rfl) k)
private theorem tmpl_bar_epi {pc : Nat} (hpre : Pre P L mem0) (htid : tidOf L g < 256)
    (hid : t.regs rOutBarId = some (b32 (tidOf L g / 32 / 4 + 10)))
    (hc : kernel.code[pc]? = some ins) (hcode : kernel.code[pc]? = some barI) :
    eventTmpl Prod L g t ins.op = .bar (tidOf L g / 32 / 4 + 10) (PTX.next t) (some 128) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode); rw_rh rOutBarId, Cert.Regs.reg_bar_4_val, hid
  m_simp [eventTmpl, barTmpl, barI, readBits, readReg, hid, b32, hpre.block,
    trunc32_ofNat_lt (n := tidOf L g / 32 / 4 + 10) (by omega), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show tidOf L g / 32 / 4 + 10 < 18446744073709551616 by omega),
    show (truncBits 32 128#64).toNat = 128 by decide, show ¬(16 ≤ tidOf L g / 32 / 4 + 10) by omega]
theorem tmpl_barA (k : Fin 8) (hpre : Pre P L mem0) (htid : tidOf L g < 256)
    (hs : d.site = .barA k) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins) :
    eventTmpl Prod L g t ins.op = .bar (tidOf L g / 32 / 4 + 10) (PTX.next t) (some 128) := by
  cases d; simp only at hs hat hc ⊢; subst hs; exact tmpl_bar_epi hpre htid hat.2.2.2.2.2.1.2.2.1
    hc (code_epi8 (cpc ∘ .barA) (fun _ => barI) (by kernel_rfl) k)
theorem tmpl_barB (k : Fin 8) (hpre : Pre P L mem0) (htid : tidOf L g < 256)
    (hs : d.site = .barB k) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins) :
    eventTmpl Prod L g t ins.op = .bar (tidOf L g / 32 / 4 + 10) (PTX.next t) (some 128) := by
  cases d; simp only at hs hat hc ⊢; subst hs; exact tmpl_bar_epi hpre htid hat.2.2.2.2.2.1.2.2.1
    hc (code_epi8 (cpc ∘ .barB) (fun _ => barI) (by kernel_rfl) k)
private theorem sh_eff {r a : Nat} (hr : t.regs r = some (b32 a)) (hlt : a < 2 ^ 32) :
    sharedEffAddr L g t false r 0 = .ok ⟨.shared, g / L.block, a⟩ := by
  m_simp [sharedEffAddr, readBits, readReg, hr, b32, trunc32_ofNat_lt hlt, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show a < 18446744073709551616 by omega)]
theorem tmpl_store (k : Fin 8) (i el : Fin 4) (hpre : Pre P L mem0) (htid : tidOf L g < 256)
    (hs : d.site = .store k i el) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins) :
    eventTmpl Prod L g t ins.op = .write { loc := ⟨.shared, g / L.block,
      L.sharedBase + stagingOff (tidOf L g) (k.val % 2) i.val el.val⟩, size := 4, elem := el.val }
      (storeWord d.acc k.val i.val el.val).toBytes
      (if el.val + 1 < 4 then { t with sub := el.val + 1 }
       else { t with pc := t.pc + 1, sub := 0 }) := by
  cases d; simp only at hs hat hc ⊢; subst hs
  obtain rfl := Option.some.inj (hc.symm.trans (code_store_ki k i))
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase; have hal := hpre.sharedAlignment
  have hst := stage_lt (tidOf L g) htid i.val i.isLt
  have hlen4 : (stSrcs k i).length = 4 := by simp [stSrcs]
  have haddr := rStoreAddr_shard ⟨k.val % 2, by omega⟩ i ▸
    hat.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2 ⟨k.val % 2, by omega⟩ i
  have hsrc := hat.2.2.2.2.2.2.2.2 ⟨2 * k.val + i.val / 2, by omega⟩ (by omega)
    ⟨4 * (i.val % 2) + el.val, by omega⟩
  rw [rPackReg, rStoreSrc_shard] at hsrc
  simp only [show (2 * k.val + i.val / 2) / 2 = k.val by omega,
    show 2 * ((2 * k.val + i.val / 2) % 2) + (4 * (i.val % 2) + el.val) / 4 = i.val by omega,
    show (4 * (i.val % 2) + el.val) % 4 = el.val by omega,
    show 16 * (2 * k.val + i.val / 2) + 2 * (4 * (i.val % 2) + el.val) =
      32 * k.val + 8 * i.val + 2 * el.val by omega, Fin.eta] at hsrc
  let baseA := L.sharedBase + 197632 + 8192 * (k.val % 2) + 2 * stage (tidOf L g) i.val
  have helem : elemAcc ⟨.shared, g / L.block, baseA⟩ 4 4 el.val =
      .ok { loc := ⟨.shared, g / L.block, L.sharedBase +
        stagingOff (tidOf L g) (k.val % 2) i.val el.val⟩, size := 4, elem := el.val } := by
    have := (by decide +kernel : ∀ t < 256, ∀ j < 4, (2 * stage t j) % 16 = 0)
      (tidOf L g) htid i.val i.isLt
    rw [elemAcc_ok (loc := ⟨.shared, g / L.block, baseA⟩) (by decide) (by dsimp [baseA]; omega)]
    unfold Loc.at stagingOff; dsimp only [baseA]; congr 3; omega
  simp only [eventTmpl, memTmpl, show (storeMa k i).rule = some .threadAccess by
      simp [MemAccess.rule, MemAccess.weakOk, memTypeOk, MemExt.ok, MemAccess.baseOk, DType.width,
        hlen4], storeMa, MemAccess.locSpace?, DType.width, storeTmpl, List.length_map, hlen4,
    hat.2.1, Site.sub, or_true, and_self, ↓reduceIte,
    show effAddr L g t .shared (stAddr ⟨k.val % 2, by omega⟩ i) 0 =
      .ok ⟨.shared, g / L.block, baseA⟩ from sh_eff haddr (by dsimp [baseA]; omega),
    bind, Except.bind, show ((stSrcs k i).map Opnd.reg)[el.val]? =
      some (.reg ((stSrcs k i).getD el.val 0)) by
      rw [List.getElem?_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl,
    readValue, readReg, hsrc, storeValue_of_bytes (w := 32) (cvtPairV_bytes _ _), pure,
    Except.pure, show elemAcc ⟨.shared, g / L.block, baseA⟩ (32 / 8) 4 el.val = _ from helem,
    afterStore, storeWord]
theorem tmpl_fence (k : Fin 8) (hc : kernel.code[Ref.refPcs.consPc (.fence k)]? = some ins) :
    eventTmpl Prod L g t ins.op = .fenceProxy (.async (some (.shared .cta))) none (PTX.next t) :=
  tmpl_fence_proxy hc (code_epi8 (cpc ∘ .fence)
    (fun _ => ⟨none, .fence (.proxy (.async (some (.shared .cta))) none none)⟩) (by kernel_rfl) k)
theorem tmpl_tma (k : Fin 8) (hpre : Pre P L mem0) (hi : Inv d) (htid : tidOf L g < 256)
    (hs : d.site = .tma k) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins) :
    let x1 := 256 * d.n + 32 * k.val
    let x2 := 512 * d.m + 128 * (tidOf L g / 32 / 4) + 256 * ((g / L.block) % 2)
    let st := L.sharedBase + stagingBase (tidOf L g) (k.val % 2)
    eventTmpl Prod L g t ins.op = .tensorStore P.dMap ⟨⟨1, Fp16Gemm8192.mapD P.dBase P.dClass,
      fun axis => (BitVec.ofNat 32 ([truncBits 32 (BitVec.ofNat 64 x1),
        truncBits 32 (BitVec.ofNat 64 x2)].getD axis.val 0).toNat).toInt,
      ⟨.shared, g / L.block, st⟩, none⟩, none⟩ (PTX.next t) := by
  rcases d with ⟨_, m, n, m', n', cp, ap, resp, x, acc, base⟩; simp only at *; subst hs
  have hcode := code_epi8 (cpc ∘ .tma) (fun k => ⟨none, .cpTensorStore (.reg (tmaR k tmaMapReg))
    [.reg (tmaR k (tmaCoordReg 0)), .reg (tmaR k (tmaCoordReg 1))] (tmaR k tmaSrcReg) 0
    (some (.reg (tmaR k tmaPolicyReg))) .tile none⟩) (by kernel_rfl) k
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase; have hal := hpre.sharedAlignment
  have h1 := hpre.mapAlignment.2.2; have h2 := hpre.mapRange.2.2
  have : m < 16 := hi.m; have : n < 32 := hi.n; have := k.isLt
  obtain ⟨hmap, hc1, hc2, hpol⟩ := hat.2.2.2.2.2.2.2.2; simp only [rTma_shard] at hmap hc1 hc2 hpol
  let x1 := 256 * n + 32 * k.val; let st := L.sharedBase + stagingBase (tidOf L g) (k.val % 2)
  let x2 := 512 * m + 128 * (tidOf L g / 32 / 4) + 256 * ((g / L.block) % 2)
  have hsrc : t.regs (tmaR k tmaSrcReg) = some (b32 st) := by
    rw [← rStageBase_tma k]; rcases (by omega : k.val % 2 = 0 ∨ k.val % 2 = 1) with hk0 | hk1
    · simpa [hk0, st, stagingBase, Nat.add_assoc] using hat.2.2.2.2.2.1.2.2.2.2.2.2.1
    · simpa [hk1, st, show L.sharedBase + 205824 + 16384 * (tidOf L g / 32 / 4) =
        L.sharedBase + stagingBase (tidOf L g) 1 by unfold stagingBase; omega] using
        hat.2.2.2.2.2.1.2.2.2.2.2.2.2.1
  let orig : Fin 2 → Int := fun axis => (BitVec.ofNat 32 ([truncBits 32 (BitVec.ofNat 64 x1),
    truncBits 32 (BitVec.ofNat 64 x2)].getD axis.val 0).toNat).toInt
  have hbv : ∀ v < 2 ^ 31, (BitVec.ofNat 32 (truncBits 32 (BitVec.ofNat 64 v)).toNat).toInt = v :=
    fun v hv => by rw [trunc32_ofNat_lt (by omega), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]; simp [BitVec.toInt]; omega
  have horig0 : orig 0 = x1 := by simpa [orig] using hbv x1 (by omega)
  have horig1 : orig 1 = x2 := by simpa [orig] using hbv x2 (by omega)
  refine tmpl_cp_tensor_store hc hcode ?_
  simp only [tensorStoreSpec, show tensorMap L g t (.reg (tmaR k tmaMapReg))
      [.reg (tmaR k (tmaCoordReg 0)), .reg (tmaR k (tmaCoordReg 1))] .tile =
      .ok (P.dMap, ⟨1, Fp16Gemm8192.mapD P.dBase P.dClass⟩) by
      m_simp [tensorMap, tensorMapAddress, readValue, readReg, hmap, hpre.paramD, mapParam,
        ParamObjectDecl.bytes, h1, show P.dMap ≤ 18446744073709551488 by omega,
        show P.dMap % 64 = 0 by omega, hpre.mapD, Fp16Gemm8192.mapD_valid hpre.inputAlignment.2.2,
        TensorMode.coordinates],
    sh_eff hsrc (by unfold st stagingBase; omega),
    show st % 128 = 0 by unfold st stagingBase; omega,
    show ([.reg (tmaR k (tmaCoordReg 0)), .reg (tmaR k (tmaCoordReg 1))] : List Opnd).mapM
      (readBits L g t 32) = .ok [truncBits 32 (BitVec.ofNat 64 x1),
        truncBits 32 (BitVec.ofNat 64 x2)] by m_simp [readBits, readReg, hc1, hc2, b32, x1, x2],
    show cachePolicyRead L g t (some (.reg (tmaR k tmaPolicyReg))) = .ok () by
      m_simp [cachePolicyRead, readBits, readReg, hpol, b64], bind, Except.bind, pure, Except.pure]
  rw [show requireBoxAligned (TensorMode.tile.transfer (Fp16Gemm8192.mapD P.dBase P.dClass)) orig =
      .ok () from (requireBoxAligned_eq_ok _ _).2 (by
        simp only [TensorDescriptor.BoxAligned, TensorMode.transfer, Fp16Gemm8192.mapD, encodeTiled,
          TensorDescriptor.Format.bytes, horig0, x1]; omega)]
  simp only [show ∀ axis : Fin (1 + 1), 0 ≤ orig axis from fun a => by
      fin_cases a <;> simp [Fin.zero_eta, Fin.mk_one, horig0, horig1],
    orig, TensorMode.transfer, TensorMode.rowCoordinates, Option.all_none, true_or, ↓reduceIte]; rfl
theorem tmpl_commit (k : Fin 8) (hc : kernel.code[Ref.refPcs.consPc (.commit k)]? = some ins) :
    eventTmpl Prod L g t ins.op = .bulkCommit (PTX.next t) :=
  tmpl_bulk_commit hc (code_epi8 (cpc ∘ .commit) (fun _ => ⟨none, .bulkCommit⟩) (by kernel_rfl) k)
theorem tmpl_finalDrain (hc : kernel.code[Ref.refPcs.consPc .finalDrain]? = some ins) :
    eventTmpl Prod L g t ins.op = .bulkWait .full 0 (PTX.next t) :=
  tmpl_bulk_wait hc Cert.Shard4.code_bulkCopy_48
theorem tmpl_exitArrive (hc : kernel.code[Ref.refPcs.consPc .exitArrive]? = some ins) :
    eventTmpl Prod L g t ins.op = .cluster (.arrive true true) (PTX.next t) :=
  tmpl_cluster hc Cert.Shard4.code_bar_20
theorem tmpl_exitWait (hc : kernel.code[Ref.refPcs.consPc .exitWait]? = some ins) :
    eventTmpl Prod L g t ins.op = .cluster (.wait true) (PTX.next t) :=
  tmpl_cluster hc Cert.Shard4.code_bar_21
theorem tmpl_relinquish (hpre : Pre P L mem0)
    (hc : kernel.code[Ref.refPcs.consPc .relinquish]? = some ins) :
    eventTmpl Prod L g t ins.op = .tc (.resource .two none .relinquish) (PTX.next t) :=
  tmpl_tc_relinquish hc Cert.Shard4.code_tc_38 (by rw [hpre.block])
private theorem tmpl_ldBase_exact (hpre : Pre P L mem0) (hs : d.site = .ldBase)
    (hat : AtD L g d t) (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins) :
    eventTmpl Prod L g t ins.op = .read { loc := ⟨.shared, g / L.block, L.sharedBase⟩, size := 4 }
      (afterLoad t [Cert.Regs.reg_load_4_dst]) := by
  cases d; simp only at hs hat hc ⊢; subst hs
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_load_4)
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase; have hal := hpre.sharedAlignment
  have haddr := hat.2.2.2.2.2; dsimp only [SiteRegs] at haddr
  rw_rh rBaseAddr, Cert.Regs.reg_load_4_addr, haddr
  simp only [eventTmpl, memTmpl, Cert.Shard4.instr_load_4, MemAccess.locSpace?, MemAccess.regs,
    DType.width, loadTmpl, List.filterMap, id_eq]
  rw [show MemAccess.rule _ = some .threadAccess by decide]
  m_simp [effAddr, sh_eff haddr (by omega), show elemAcc ⟨.shared, g / L.block, L.sharedBase⟩
    (32 / 8) 1 t.sub = .ok { loc := ⟨.shared, g / L.block, L.sharedBase⟩, size := 4 } by
      rw [hat.2.1]; simpa [Loc.at, Site.sub] using elemAcc_ok (loc := ⟨.shared, g / L.block,
        L.sharedBase⟩) (n := 4) (count := 1) (j := 0) (by decide) (by dsimp; omega)]
theorem tmpl_ldBase (hpre : Pre P L mem0) (hs : d.site = .ldBase) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins) :
    ∃ k, eventTmpl Prod L g t ins.op =
      .read { loc := ⟨.shared, g / L.block, L.sharedBase⟩, size := 4 } k :=
  ⟨_, tmpl_ldBase_exact hpre hs hat hc⟩
theorem tmpl_dealloc {w : Nat} {bv : BitVec 64} (hpre : Pre P L mem0) (hs : d.site = .dealloc)
    (hb : d.base = .bits w bv) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins) :
    eventTmpl Prod L g t ins.op =
      .tc (.resource .two none (.dealloc (truncBits 32 bv).toNat 512)) (PTX.next t) := by
  cases d; simp only at hs hb hat hc ⊢; subst hs hb
  have hba := hat.2.2.2.2.2.1; rw_rh rBaseVal, Cert.Regs.reg_tc_39_val, hba
  have hnc := hat.2.2.2.2.2.2; rw_rh rDeallocCols, Cert.Regs.reg_tc_39_src1, hnc
  have h512 : (BitVec.ofNat 64 512).toNat = 512 := by decide
  simpa [h512] using tmpl_tc_dealloc (A := Prod) (g := g) (t := t) (a := truncBits 32 bv)
    (n := BitVec.ofNat 64 512) hc Cert.Shard4.code_tc_39 (by rw [hpre.block])
    (by m_simp [readBits, readReg, hba])
    (by m_simp [readBits, readReg, hnc, b32, trunc32_ofNat_lt (n := 512) (by decide)])
    (by rw [h512]; decide)
theorem tmpl_exit (hc : kernel.code[Ref.refPcs.consPc .exit]? = some ins) :
    eventTmpl Prod L g t ins.op = .exit := tmpl_ret hc Cert.Shard4.code_exit_0
private theorem notPackReg_storeSrc (j : Fin 16) (p : Fin 8) :
    notPackReg ((stSrcs ⟨j.val / 2, by omega⟩ ⟨2 * (j.val % 2) + p.val / 4, by omega⟩).getD
      (p.val % 4) 0) = false := by revert j p; decide +kernel
private theorem notEpiLive_frame {s' : Site} {t' : TState} {ws : List Nat} (hb : BaseRegs L g t)
    (hs : SetupRegs L g t) (hl : LoopRegs d t) (hp : PackedPrefix d.acc 16 t)
    (hnot : ∀ r, r ∉ ws → t'.regs r = t.regs r) (hall : ∀ r ∈ ws, notEpiLive r = true)
    (hab : ({ d with site := s' } : D).afterBar = true → d.afterBar = true) :
    BaseRegs L g t' ∧ SetupRegs L g t' ∧ LoopRegs { d with site := s' } t' ∧
      PackedPrefix d.acc 16 t' := by
  have hk : ∀ r, notEpiLive r = false → t'.regs r = t.regs r := fun r hr =>
    hnot r fun hm => absurd (hall r hm) (by rw [hr]; decide)
  refine ⟨baseRegs_of_eq hb fun r hr => hk r (by unfold notEpiLive; simp_all),
    setupRegs_of_eq hs fun r hr => hk r (by unfold notEpiLive; simp_all),
    loopRegs_of_eq hl (fun r hr => hk r (by unfold notEpiLive; simp_all))
      rfl rfl rfl rfl rfl rfl rfl hab, fun j hj p => (hk _ (by
      have hnp : notPackReg (rPackReg j p) = false := by
        rw [rPackReg, rStoreSrc_shard]; exact notPackReg_storeSrc j p
      unfold notEpiLive; simp [hnp])).trans (hp j hj p)⟩
private theorem bv_coord1 (n : Nat) (hn : n < 32) (k : Fin 8) :
    truncBits 32 (truncBits 32 (BitVec.ofNat 64 n) <<< 8) = BitVec.ofNat 64 (256 * n) ∧
    truncBits 32 (BitVec.ofNat 64 (256 * n)) ||| truncBits 32 (BitVec.ofInt 64 (32 * k.val : Int)) =
      BitVec.ofNat 64 (256 * n + 32 * k.val) := by revert n hn k; decide +kernel
private theorem bv_c2 (m : Nat) (hm : m < 16) (wg : Nat) (hwg : wg < 2) (rk : Nat) (hrk : rk < 2) :
    (truncBits 32 (truncBits 32 (BitVec.ofNat 64 m) <<< 9) = BitVec.ofNat 64 (512 * m)) ∧
    (truncBits 32 (truncBits 32 (BitVec.ofNat 64 rk) <<< 8) = BitVec.ofNat 64 (256 * rk)) ∧
    (truncBits 32 (BitVec.ofNat 64 (512 * m)) ||| truncBits 32 (BitVec.ofNat 64 (128 * wg)) =
      BitVec.ofNat 64 (512 * m + 128 * wg)) ∧
    (truncBits 32 (truncBits 32 (BitVec.ofNat 64 (512 * m + 128 * wg)) +
      truncBits 32 (BitVec.ofNat 64 (256 * rk))) =
      BitVec.ofNat 64 (512 * m + 128 * wg + 256 * rk)) := by
  revert m hm wg hwg rk hrk; decide +kernel
private theorem bv_ne_none32 {x : Nat} (hx : x < 2 ^ 32) :
    decide (((truncBits 32 (BitVec.ofNat 64 x)).toNat : Int) ≠
      ((truncBits 32 (BitVec.ofInt 64 (-1))).toNat : Int)) = decide (x ≠ Loader.none32) := by
  rw [trunc32_ofNat_lt hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : x < 2 ^ 64),
    show (truncBits 32 (BitVec.ofInt 64 (-1))).toNat = Loader.none32 by decide]
  simp only [ne_eq, Int.ofNat_inj]
private theorem bv_tid_ne (tid : Nat) (htid : tid < 256) :
    (decide (((truncBits 32 (BitVec.ofNat 64 ((tid / 32 % 4) ||| (tid % 32)))).toNat : Int) ≠
      ((truncBits 32 (BitVec.ofInt 64 0)).toNat : Int)) =
      decide (((tid / 32 % 4) ||| (tid % 32)) ≠ 0)) ∧
    (decide (((truncBits 32 (BitVec.ofNat 64 (tid / 32))).toNat : Int) ≠
      ((truncBits 32 (BitVec.ofInt 64 0)).toNat : Int)) = decide (tid / 32 ≠ 0)) := by
  revert tid htid; decide +kernel
private theorem step_u {pc} {t0 t1 t' : TState} {op : Op} {rest : List (Nat × Instr)}
    (h1 : t0.pc = pc) (h2 : t0.fault = none) (h3 : execLocalA Prod L g t0 op = .ok t1)
    (h4 : execPath Prod L g rest t1 = some t')
    (hl : op.isLocal = true := by
      first | rfl | (simp [Op.isLocal, Op.varyingSregs, Opnd.varying?, SReg.kind];
                     try split_ifs <;> simp)) :
    execPath Prod L g ((pc, ⟨none, op⟩) :: rest) t0 = some t' :=
  execPath_step h1 (execInstr_unguarded h2 hl h3) h4
private theorem next_regsOver {pc : Nat} (hat : AtD L g d t)
    (hpc : cpc d.site + 1 = pc) (hsub : d.site.sub = 0 := by rfl) :
    PTX.next t = { pc := pc, regs := toRegsOver [] (PTX.next t).regs, cf := (PTX.next t).cf } :=
  state_toRegsOver (by simp [PTX.next, hat.1, hpc]) (by simp [PTX.next, hat.2.1, hsub])
    hat.2.2.1 hat.2.2.2.1
private theorem cons_next [CodeParams] {s' : Site}
    (hn : next L g d e = some (some { d with site := s' })) (hi : Inv d)
    (hpc : t.pc + 1 = cpc s') (hsub : t.sub = s'.sub) (hat : AtD L g d t)
    (hr : SiteRegs L g { d with site := s' } (PTX.next t)) : ConsStep L g d e (PTX.next t) :=
  .inl (.inr ⟨{ d with site := s' }, PTX.next t, hn, .refl,
    ⟨by simp [PTX.next, hpc, cpc], by simp [PTX.next, hsub], hat.2.2.1, hat.2.2.2.1,
     hat.2.2.2.2.1, hr⟩, inv_same hi⟩)
theorem step_drain [CodeParams] (k : Fin 8) (hs : d.site = .drain k) (hi : Inv d)
    (hat : AtD L g d t) (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.consPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ConsStep L g d e u := by
  cases d; simp only at hs hat hc hf ⊢; subst hs
  rw [tmpl_drain k hc] at hf; rcases hf with ⟨rfl, ⟨⟩⟩
  exact cons_next (s' := .barA k) (by simp [next]) hi (by simp [hat.1, (all_epiSlices_ok k).1, cpc])
    (by simp [hat.2.1, Site.sub]) hat hat.2.2.2.2.2
theorem step_barA [CodeParams] (k : Fin 8) (hpre : Pre P L mem0) (htid : tidOf L g < 256)
    (hs : d.site = .barA k) (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.consPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ConsStep L g d e u := by
  cases d; simp only at hs hat hc hf ⊢; subst hs
  rw [tmpl_barA k hpre htid rfl hat hc] at hf; rcases hf with ⟨rfl, ⟨⟩⟩
  exact cons_next (s' := .store k 0 0) (by simp [next]) hi
    (by simp [hat.1, (all_epiSlices_ok k).2.2.2.2.1 0, cpc]) (by simp [hat.2.1, Site.sub]) hat
    hat.2.2.2.2.2
theorem step_store [CodeParams] (k : Fin 8) (i el : Fin 4) (hpre : Pre P L mem0)
    (htid : tidOf L g < 256) (hs : d.site = .store k i el) (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.consPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ConsStep L g d e u := by
  rcases d with ⟨_, m, n, m', n', cp, ap, resp, x, acc, base⟩; simp only at *; subst hs
  rw [tmpl_store k i el hpre htid rfl hat hc] at hf; rcases hf with ⟨rfl, ⟨⟩⟩
  let d0 : D := ⟨.store k i el, m, n, m', n', cp, ap, resp, x, acc, base⟩
  have h1 := (all_epiSlices_ok k).2.2.2.2.1 i
  have hpc0 : cpc (.store k i el) = cpc (.store k i 0) := rfl
  by_cases hel : el.val + 1 < 4
  · simp only [hel, ↓reduceIte]
    exact .inl (.inr ⟨{ d0 with site := .store k i ⟨el.val + 1, hel⟩ },
      { t with sub := el.val + 1 }, by simp [next, d0, hel], .refl,
      ⟨by simp [hat.1, Ref.refPcs], by simp [Site.sub], hat.2.2.1, hat.2.2.2.1, hat.2.2.2.2⟩,
      inv_same hi⟩)
  · simp only [hel, ↓reduceIte]; by_cases hi' : i.val + 1 < 4
    · have h2 := (all_epiSlices_ok k).2.2.2.2.1 ⟨i.val + 1, hi'⟩
      exact .inl (.inr ⟨{ d0 with site := .store k ⟨i.val + 1, hi'⟩ 0 },
        { t with pc := t.pc + 1, sub := 0 }, by simp [next, d0, hel, hi'], .refl,
        ⟨by simp only [hat.1]; dsimp [cpc] at h1 h2 hpc0 ⊢; omega, by simp [Site.sub], hat.2.2.1,
         hat.2.2.2.1, hat.2.2.2.2⟩, inv_same hi⟩)
    · have h2 := (all_epiSlices_ok k).2.1; have := i.isLt
      exact .inl (.inr ⟨{ d0 with site := .barB k }, { t with pc := t.pc + 1, sub := 0 },
        by simp [next, d0, hel, hi'], .refl,
        ⟨by simp only [hat.1]; dsimp [cpc] at h1 h2 hpc0 ⊢; omega,
         by simp [Site.sub], hat.2.2.1, hat.2.2.2.1, hat.2.2.2.2⟩, inv_same hi⟩)
private theorem run_postTma (k : Fin 8) (htid : tidOf L g < 256) (hi : Inv d)
    (hst : t.pc = cpc (.tma k) + 1 ∧ t.sub = 0 ∧ t.acc = [] ∧ t.fault = none)
    (hbase : BaseRegs L g t) (hsetup : SetupRegs L g t) (hloop : LoopRegs d t)
    (hpack : PackedPrefix d.acc 16 t) (hab : d.afterBar = true) :
    ∃ t', Relation.ReflTransGen (Tau kernel Prod L g) t t' ∧
      AtD L g { d with site := .commit k } t' := by
  have hsl := all_epiSlices_ok k
  have hcode := code_epi8 (fun k => cpc (.tma k) + 1) (fun k => intI (.setp .ne none) (.int .b 32)
    (postTP k) (if k.val + 1 < 8 then [.reg 53, .imm 0] else [.reg 143, .imm (-1)]))
    (by kernel_rfl) k
  let v : Value := .pred (if k.val + 1 < 8 then
    decide (((tidOf L g / 32 % 4) ||| (tidOf L g % 32)) ≠ 0) else decide (d.x ≠ Loader.none32))
  let t' := st t (postTP k) v
  have hfr := notEpiLive_frame (s' := .commit k) (t' := t') hbase hsetup hloop hpack
    (ws := [postTP k]) (fun r hr => setReg_ne (v := v) (by simpa using hr))
    (by simpa using hsl.2.2.2.2.2.1) (fun _ => hab)
  refine ⟨t', tau1 (hst.1 ▸ hcode) (execInstr_unguarded hst.2.2.2 (by split_ifs <;> rfl) ?_),
    by sp [t', hst.1, hsl.2.2.2.1, cpc], by sp [t', hst.2.1, Site.sub], hst.2.2.1, hst.2.2.2,
    hfr.1, hfr.2.1, hfr.2.2.1, hfr.2.2.2, ?_⟩
  · rw [execLocalA_prod_int, execLocal_int rfl]; by_cases hk : k.val + 1 < 8
    · have h := hsetup.1; rw_rh rLead, 53, h
      simp only [hk, ↓reduceIte, execInt, compare, DType.width, DType.kind?, Option.getD_some,
        readBits, readReg, h, b32, bind, Except.bind, pure, Except.pure, t', st, v]
      exact congrArg (Except.ok ∘ st t (postTP k) ∘ Value.pred) (bv_tid_ne (tidOf L g) htid).1
    · have h := (hloop.2.2.2.2 hab).2.2; rw_rh rX, 143, h
      simp only [hk, ↓reduceIte, execInt, compare, DType.width, DType.kind?, Option.getD_some,
        readBits, readReg, h, b32, bind, Except.bind, pure, Except.pure, t', st, v]
      exact congrArg (Except.ok ∘ st t (postTP k) ∘ Value.pred) (bv_ne_none32 hi.x)
  · have hpeq := hsl.2.2.2.2.2.2; by_cases hk : k.val + 1 < 8 <;>
      simp only [hk, ↓reduceDIte] at hpeq ⊢
    · rw [(rTma_shard ⟨k.val + 1, hk⟩).2.2.2.2, ← hpeq.2]; sp [t', v, hk, Function.update_self]
    · rw_r rLoopPred, 19; rw [← hpeq]; sp [t', v, hk, Function.update_self]
theorem step_barB [CodeParams] (k : Fin 8) (hpre : Pre P L mem0) (htid : tidOf L g < 256)
    (hs : d.site = .barB k) (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.consPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ConsStep L g d e u := by
  rcases d with ⟨_, m, n, m', n', cp, ap, resp, x, acc, base⟩; simp only at *; subst hs
  rw [tmpl_barB k hpre htid rfl hat hc] at hf; rcases hf with ⟨rfl, ⟨⟩⟩
  let d0 : D := ⟨.barB k, m, n, m', n', cp, ap, resp, x, acc, base⟩
  have hp_reg := (rTma_shard k).2.2.2.2 ▸ hat.2.2.2.2.2.2.2.1
  have hcode := code_epi8 (fun k => cpc (.barB k) + 1)
    (fun k => ⟨some (epiLP k, false), .bra (cpc (.tma k) + 1) false⟩) (by kernel_rfl) k
  have hpc1 : (PTX.next t).pc = cpc (.barB k) + 1 := by simp [PTX.next, hat.1, cpc]
  by_cases hfirst : first L g = true
  · exact .inl (.inr ⟨{ d0 with site := .fence k }, skip (PTX.next t), by simp [next, hfirst, d0],
      tau1 (t := PTX.next t) (hpc1 ▸ hcode) (execInstr_guarded_skip hat.2.2.2.1 (by
        simp [PTX.next, hp_reg, show (tidOf L g / 32 % 4 ||| tidOf L g % 32) = 0 by
          simpa [first] using hfirst])),
      ⟨by simp [skip, PTX.next, hat.1, (all_epiSlices_ok k).2.2.1, cpc],
       by simp [skip, PTX.next, hat.2.1, Site.sub], by simp [skip, PTX.next, hat.2.2.1],
       by simp [skip, PTX.next, hat.2.2.2.1], hat.2.2.2.2.1, hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1,
       hat.2.2.2.2.2.2.2.2⟩, inv_same hi⟩)
  · have hrtg1 : Relation.ReflTransGen (Tau kernel Prod L g) (PTX.next t)
        { PTX.next t with pc := cpc (.tma k) + 1 } :=
      tau1 (t := PTX.next t) (hpc1 ▸ hcode) (execInstr_guarded_take hat.2.2.2.1
        (by simp [PTX.next, hp_reg, show (tidOf L g / 32 % 4 ||| tidOf L g % 32) ≠ 0 by
          simpa [first] using hfirst]) rfl (by rw [execLocalA_prod_bra, execLocal_bra]; rfl))
    obtain ⟨t2, hrtg2, hat2⟩ := run_postTma (d := d0)
      (t := { PTX.next t with pc := cpc (.tma k) + 1 }) k htid hi
      ⟨rfl, by simp [PTX.next, hat.2.1, Site.sub], hat.2.2.1, hat.2.2.2.1⟩
      hat.2.2.2.2.1 hat.2.2.2.2.2.1 hat.2.2.2.2.2.2.1 hat.2.2.2.2.2.2.2.2 rfl
    exact .inl (.inr ⟨{ d0 with site := .commit k }, t2, by simp [next, hfirst, d0],
      hrtg1.trans hrtg2, hat2, inv_same hi⟩)
private def fenceOff (k : Fin 8) := if k.val = 0 then 1 else 2
private def fenceHead (k : Fin 8) :=
  if k.val = 0 then [tmaR k (tmaCoordReg 0)] else [epiTmp k 0, tmaR k (tmaCoordReg 0)]
private def fenceTailRegs (k : Fin 8) (off : Nat) :=
  [epiTmp k (off + 0), epiTmp k (off + 1), epiTmp k (off + 2), epiTmp k (off + 3),
   tmaR k (tmaCoordReg 1), tmaR k tmaMapReg, tmaR k tmaPolicyReg]
private theorem fence_meta (k : Fin 8) :
    let off := fenceOff k; let hd := fenceHead k; let tl := fenceTailRegs k off
    (hd ++ tl).Nodup ∧ (hd ++ tl).all notEpiLive = true ∧ tmaR k (tmaCoordReg 0) ∉ tl ∧
    (887 ∉ hd ∧ 54 ∉ hd ∧ 894 ∉ hd ∧
     54 ∉ [epiTmp k (off + 0), epiTmp k (off + 1), epiTmp k (off + 2)] ∧
     894 ∉ [epiTmp k (off + 0), epiTmp k (off + 1), epiTmp k (off + 2),
       epiTmp k (off + 3), tmaR k (tmaCoordReg 1)]) ∧
    cpc (.fence k) + 1 + off + 7 = cpc (.tma k) := by revert k; decide +kernel
theorem step_fence [CodeParams] (k : Fin 8) (hpre : Pre P L mem0) (htid : tidOf L g < 256)
    (hs : d.site = .fence k) (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.consPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ConsStep L g d e u := by
  rcases d with ⟨_, m, n, m', n', cp, ap, resp, x, acc, base⟩; simp only at *; subst hs
  rw [tmpl_fence k hc] at hf; rcases hf with ⟨rfl, ⟨⟩⟩
  let d0 : D := ⟨.fence k, m, n, m', n', cp, ap, resp, x, acc, base⟩
  have ⟨hb, hsr', hl, hp⟩ : BaseRegs L g t ∧ SetupRegs L g t ∧ LoopRegs d0 t ∧
      PackedPrefix acc 16 t :=
    ⟨hat.2.2.2.2.1, hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2⟩
  have hn := hl.2.1; rw_rh rN, 888, hn
  obtain ⟨t', hrun, hat'⟩ := unroll_runPath_sound (A := Prod) (L := L) (g := g) fenceSpec_ok
    (init := fun _ => PTX.next t) (Q := fun k' t' => AtD L g { d0 with site := .tma k' } t')
    (fun k' _ hk' => by
      subst k'; have hc1 := bv_coord1 n hi.n k
      have ⟨hnd, hall, hc1nt, hno, hpc_end⟩ := fence_meta k
      let rk := (g / L.block) % 2; let wg := tidOf L g / 32 / 4
      let t0 := st (PTX.next t) (epiTmp k 0) (b32 (256 * n))
      let t1 := if k.val = 0 then st (PTX.next t) (tmaR k (tmaCoordReg 0)) (b32 (256 * n))
        else st t0 (tmaR k (tmaCoordReg 0)) (b32 (256 * n + 32 * k.val))
      have ⟨h1pc, h1sub, h1acc, h1fl⟩ : t1.pc = cpc (.fence k) + 1 + fenceOff k ∧ t1.sub = 0 ∧
          t1.acc = [] ∧ t1.fault = none := by
        by_cases hk0 : k.val = 0 <;> simp [t1, t0, st, PTX.next, setReg, hat.1, hat.2.1, hat.2.2.1,
          hat.2.2.2.1, Site.sub, fenceOff, hk0, cpc]
      have h1not : ∀ r, r ∉ fenceHead k → t1.regs r = t.regs r := fun r hr => by
        by_cases hk0 : k.val = 0 <;> simp only [t1, t0, fenceHead, hk0, ↓reduceIte, List.mem_cons,
          List.not_mem_nil, or_false, not_or] at hr ⊢
        · exact setReg_ne hr
        · exact (setReg_ne hr.2).trans (setReg_ne hr.1)
      have hm : t1.regs 887 = some (b32 m) := by
        rw [h1not 887 hno.1]; have h := hl.1; rw_rh rM, 887, h; exact h
      have h54 : t1.regs 54 = some (b32 (128 * wg)) := by
        rw [h1not 54 hno.2.1]; have h := hsr'.2.2.2.2.2.1; rw_rh rRowOff, 54, h; exact h
      have h894 : t1.regs 894 = some (.ptr 64 false (.param "gemm_kernel_param_2") 0) := by
        rw [h1not 894 hno.2.2.1]; have h := hb.2.2; rw_rh rParam2, 894, h; exact h
      have hndT := (List.nodup_append.mp hnd).2.1; have ⟨h54t, h894t⟩ := hno.2.2.2
      simp only [fenceTailRegs, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        Nat.add_zero] at hndT h54t h894t
      have hsr : sregValue L g { name := .clusterCtaid, dim := some .x } = some rk := by
        simp [sregValue, Launch.oneDim_clusterCtaidOf hpre.oneDimLaunch.1,
          Launch.oneDim_rankOfCta hpre.oneDimLaunch.1, hpre.cluster, Dim3.get, rk]
      have hc2 := bv_c2 m hi.m wg (by omega) rk (by omega)
      have h98 : (truncBits 32 9#64).toNat = 9 ∧ (truncBits 32 8#64).toNat = 8 ∧
          truncBits 64 1364590687093260288#64 = BitVec.ofNat 64 1364590687093260288 := by decide
      set s1 := st t1 (epiTmp k (fenceOff k + 0)) (b32 (512 * m))
      set s2 := st s1 (epiTmp k (fenceOff k + 1)) (.bits 32 (truncBits 32 (BitVec.ofNat 64 rk)))
      set s3 := st s2 (epiTmp k (fenceOff k + 2)) (b32 (256 * rk))
      set s4 := st s3 (epiTmp k (fenceOff k + 3)) (b32 (512 * m + 128 * wg))
      set s5 := st s4 (tmaR k (tmaCoordReg 1)) (b32 (512 * m + 128 * wg + 256 * rk))
      set s6 := st s5 (tmaR k tmaMapReg) (.ptr 64 true (.param "gemm_kernel_param_2") 0)
      set s7 := st s6 (tmaR k tmaPolicyReg) (.bits 64 (truncBits 64 1364590687093260288#64))
      have u := @Function.update_of_ne Nat (fun _ => Option Value) _
      have hnot2 : ∀ r, r ∉ fenceTailRegs k (fenceOff k) → s7.regs r = t1.regs r := fun r hr => by
        simp only [fenceTailRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        sp [s7, s6, s5, s4, s3, s2, s1, u hr.1, u hr.2.1, u hr.2.2.1, u hr.2.2.2.1, u hr.2.2.2.2.1,
          u hr.2.2.2.2.2.1, u hr.2.2.2.2.2.2]
      have hfr := notEpiLive_frame (s' := .tma k) (t' := s7) hb hsr' hl hp
        (ws := fenceHead k ++ fenceTailRegs k (fenceOff k)) (fun r hr => by
          rw [List.mem_append, not_or] at hr; rw [hnot2 r hr.2, h1not r hr.1])
        (List.all_eq_true.mp hall) (fun _ => rfl)
      have htail : execPath Prod L g (fenceTail k (cpc (.fence k) + 1) (fenceOff k)) t1 = some s7 :=
        step_u (t1 := s1) (by omega) h1fl (by l_int [hm, h98.1, hc2.1, s1, st])
        (step_u (t1 := s2) (by sp [s1, h1pc]) h1fl (by l_mov [hsr, s2, st])
        (step_u (t1 := s3) (by sp [s2, s1, h1pc]) h1fl
          (by l_int [s2, st, truncBits_idem, h98.2.1, hc2.2.1, s3])
        (step_u (t1 := s4) (by sp [s3, s2, s1, h1pc]) h1fl
          (by l_int [s3, s2, s1, st, u hndT.1.1, u hndT.1.2.1, u h54t.1, u h54t.2.1, u h54t.2.2,
                h54, hc2.2.2.1, s4])
        (step_u (t1 := s5) (by sp [s4, s3, s2, s1, h1pc]) h1fl
          (by l_int [s4, s3, st, u hndT.2.2.1.1, hc2.2.2.2, s5])
        (step_u (t1 := s6) (by sp [s5, s4, s3, s2, s1, h1pc]) h1fl
          (by rw [execLocalA_prod_addr, execLocal_cvta rfl]
              m_simp [execCvta, readValue, readReg, s5, s4, s3, s2, s1, st, PTX.next, setReg,
                u h894t.1, u h894t.2.1, u h894t.2.2.1, u h894t.2.2.2.1, u h894t.2.2.2.2, h894, s6])
        (step_u (t1 := s7) (by sp [s6, s5, s4, s3, s2, s1, h1pc]) h1fl (by l_mov [s7, st]) rfl))))))
      refine ⟨s7, ?_, by sp [s7, s6, s5, s4, s3, s2, s1, h1pc, cpc]; omega,
        h1sub, h1acc, h1fl, hfr.1, hfr.2.1, hfr.2.2.1, hfr.2.2.2,
        by rw [(rTma_shard k).1]; sp [s7, s6, u hndT.2.2.2.2.2.1, Function.update_self],
        by rw [(rTma_shard k).2.1, hnot2 _ hc1nt]
           by_cases hk0 : k.val = 0 <;> simp [t1, st, PTX.next, setReg, hk0, d0],
        by rw [(rTma_shard k).2.2.1]
           sp [s7, s6, s5, u hndT.2.2.2.2.1.1, u hndT.2.2.2.2.1.2, Function.update_self]; rfl,
        by rw [(rTma_shard k).2.2.2.1]; sp [s7, Function.update_self, h98.2.2, b64]⟩
      by_cases hk0 : k.val = 0 <;> simp only [fenceSpec, hk0, ↓reduceIte]
      · exact step_u (t1 := t1) (by simp [PTX.next, hat.1, cpc]) hat.2.2.2.1
          (by l_int [hn, h98.2.1, hc1.1, t1, hk0, st, d0]) (by simpa [fenceOff, hk0] using htail)
      · exact step_u (t1 := t0) (by simp [PTX.next, hat.1, cpc]) hat.2.2.2.1
          (by l_int [hn, h98.2.1, hc1.1, t0, st, d0])
          (step_u (t1 := t1) (by sp [t0, hat.1, cpc]) hat.2.2.2.1
            (by l_int [t0, hc1.2, t1, hk0, st]) (by simpa [fenceOff, hk0] using htail)))
    (List.mem_finRange k) rfl
  exact .inl (.inr ⟨{ d0 with site := .tma k }, t', by simp [next, d0], run_rtg hrun, hat',
    inv_same hi⟩)
theorem step_tma [CodeParams] (k : Fin 8) (hpre : Pre P L mem0) (htid : tidOf L g < 256)
    (hs : d.site = .tma k) (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.consPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ConsStep L g d e u := by
  rcases d with ⟨_, m, n, m', n', cp, ap, resp, x, acc, base⟩; simp only at *; subst hs
  rw [tmpl_tma k hpre hi htid rfl hat hc] at hf; rcases hf with ⟨rfl, ⟨⟩⟩
  let d0 : D := ⟨.tma k, m, n, m', n', cp, ap, resp, x, acc, base⟩
  obtain ⟨t', hrtg, hat'⟩ := run_postTma (d := d0) (t := PTX.next t) k htid hi
    ⟨by simp [PTX.next, hat.1, cpc], by simp [PTX.next, hat.2.1, Site.sub], hat.2.2.1, hat.2.2.2.1⟩
    hat.2.2.2.2.1 hat.2.2.2.2.2.1 hat.2.2.2.2.2.2.1 hat.2.2.2.2.2.2.2.1 rfl
  exact .inl (.inr ⟨{ d0 with site := .commit k }, t', by simp [next, d0], hrtg, hat', inv_same hi⟩)
theorem step_commit [CodeParams] (k : Fin 8) (hpre : Pre P L mem0) (htid : tidOf L g < 256)
    (hs : d.site = .commit k) (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.consPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ConsStep L g d e u := by
  rcases d with ⟨_, m, n, m', n', cp, ap, resp, x, acc, base⟩; simp only at *; subst hs
  rw [tmpl_commit k hc] at hf; rcases hf with ⟨rfl, ⟨⟩⟩
  by_cases hk : k.val + 1 < 8
  · have hpc := (all_epiSlices_ok k).2.2.2.2.2.2; have hpr := hat.2.2.2.2.2.2.2.2
    simp only [hk, ↓reduceDIte] at hpc hpr
    exact cons_next (s' := .drain ⟨k.val + 1, hk⟩) (by simp [next, hk]) hi
      (by simp [hat.1, hpc.1, cpc]) (by simp [hat.2.1, Site.sub]) hat
      ⟨hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1, hpr, hat.2.2.2.2.2.2.2.1⟩
  · obtain rfl : k = ⟨7, by decide⟩ := Fin.ext (by have := k.isLt; dsimp; omega)
    let d0 : D := ⟨.commit ⟨7, by decide⟩, m, n, m', n', cp, ap, resp, x, acc, base⟩
    have hbase := hpre.sharedRange; unfold sharedBytes at hbase
    have hts := next_regsOver (d := d0) (pc := 1081) hat rfl
    have hcp := hat.2.2.2.2.2.2.1.2.2.1; have hap := hat.2.2.2.2.2.2.1.2.2.2.1
    have ⟨hm', hn', _⟩ := hat.2.2.2.2.2.2.1.2.2.2.2 rfl; have hp19 := hat.2.2.2.2.2.2.2.2
    simp only [show ¬(7 + 1 < 8) by decide, ↓reduceDIte] at hp19
    rw_rh rCp, 889, hcp; rw_rh rAp, 890, hap; rw_rh rM', 892, hm'; rw_rh rN', 891, hn'
    rw_rh rLoopPred, 19, hp19
    have hxor : ∀ p < 2, truncBits 32 (BitVec.ofNat 64 p) ^^^ truncBits 32 (BitVec.ofInt 64 1) =
        BitVec.ofNat 64 (1 - p) := by decide +kernel
    by_cases hxn : x = Loader.none32
    · land { d0 with site := .finalDrain }, (by simp [next, hxn, d0]),
        Cert.Paths4.path_entry_246_ok, (inv_same hi)
      · rw [hts]; dsimp only [Cert.Paths4.path_entry_246]; prod_run [PTX.next, hap, hcp, hm', hn',
          hp19, show decide (x ≠ Loader.none32) = false by simp [hxn], hxor ap hi.ap, hxor cp hi.cp]
      · exact ⟨rfl, rfl, rfl, rfl, baseRegs_frame hat.2.2.2.2.1 (by fdec), trivial⟩
    · have hlead := hat.2.2.2.2.2.1.1; rw_rh rLead, 53, hlead
      let d' : D := { d0 with site := .clcWait, m := m', n := n', cp := 1 - cp, ap := 1 - ap }
      land d', (by simp [next, hxn, d', d0]),
        (checkCodeTable_append Cert.Paths4.path_entry_246_ok Cert.Paths4.path_entry_192_ok),
        ⟨hi.m', hi.n', hi.m', hi.n', by dsimp [d']; have := hi.cp; omega,
          by dsimp [d']; have := hi.ap; omega, hi.x⟩
      · rw [hts]; dsimp only [Cert.Paths4.path_entry_246, Cert.Paths4.path_entry_192,
          List.cons_append, List.nil_append]; prod_run [PTX.next, hap, hcp, hm', hn', hp19,
          show decide (x ≠ Loader.none32) = true by simp [hxn], hlead, hxor ap hi.ap, hxor cp hi.cp,
          Nat.add_zero]
      · exact ⟨rfl, rfl, rfl, rfl, baseRegs_frame hat.2.2.2.2.1 (by fdec),
          setupRegs_frame hat.2.2.2.2.2.1 (by fdec),
          ⟨by rw_r rM, 887; rtob; rfl, by rw_r rN, 888; rtob; rfl, by rw_r rCp, 889; rtob; rfl,
           by rw_r rAp, 890; rtob; rfl, fun h => by simp [d', D.afterBar] at h⟩,
          by rw_r rClcWaitAddr, 140; rtob; rw [show truncBits 32 (BitVec.ofInt 64 104) =
               BitVec.ofNat 64 104 by decide, trunc32_ofNat_lt (n := L.sharedBase) (by omega),
               add_b32_lt (by omega)],
          by rw_r rSharedBase, 146; rtob; rw [trunc32_ofNat_lt (n := L.sharedBase) (by omega)],
          by rw_r rLeadPred0, 8; rto
             exact congrArg (some ∘ Value.pred) (bv_tid_ne (tidOf L g) htid).1⟩
theorem step_finalDrain [CodeParams] (htid : tidOf L g < 256) (hs : d.site = .finalDrain)
    (hi : Inv d) (hat : AtD L g d t) (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.consPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ConsStep L g d e u := by
  rcases d with ⟨_, m, n, m', n', cp, ap, resp, x, acc, base⟩; simp only at *; subst hs
  rw [tmpl_finalDrain hc] at hf; rcases hf with ⟨rfl, ⟨⟩⟩
  have hw := hat.2.2.2.2.1.2.1; rw_rh rWarp, 48, hw
  land ⟨.exitArrive, m, n, m', n', cp, ap, resp, x, acc, base⟩, (by simp [next]),
    Cert.Paths4.path_entry_247_ok, (inv_same hi)
  · rw [next_regsOver (pc := 1087) hat rfl]; dsimp only [Cert.Paths4.path_entry_247]
    prod_run [PTX.next, hw]
  · exact ⟨rfl, rfl, rfl, rfl, baseRegs_frame hat.2.2.2.2.1 (by fdec),
      by dsimp only [SiteRegs]; rw_r rWarpNz, 42; rto
         exact congrArg (some ∘ Value.pred) (bv_tid_ne (tidOf L g) htid).2⟩
theorem step_exitArrive [CodeParams] (hs : d.site = .exitArrive) (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.consPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ConsStep L g d e u := by
  cases d; simp only at hs hat hc hf ⊢; subst hs
  rw [tmpl_exitArrive hc] at hf; rcases hf with ⟨rfl, ⟨⟩⟩
  exact cons_next (s' := .exitWait) (by simp [next]) hi (by simp [hat.1, Ref.refPcs, cpc])
    (by simp [hat.2.1, Site.sub]) hat hat.2.2.2.2.2
theorem step_exitWait [CodeParams] (hs : d.site = .exitWait) (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.consPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ConsStep L g d e u := by
  rcases d with ⟨_, m, n, m', n', cp, ap, resp, x, acc, base⟩; simp only at *; subst hs
  rw [tmpl_exitWait hc] at hf; rcases hf with ⟨rfl, ⟨⟩⟩
  have h42 := hat.2.2.2.2.2; dsimp only [SiteRegs] at h42; rw_rh rWarpNz, 42, h42
  by_cases hw0 : tidOf L g / 32 = 0 <;>
    (first | (have hbr : decide (tidOf L g / 32 ≠ 0) = false := by simp [hw0])
           | (have hbr : decide (tidOf L g / 32 ≠ 0) = true := by simp [hw0])
     land ⟨if tidOf L g / 32 = 0 then .relinquish else .exit, m, n, m', n', cp, ap, resp, x, acc,
       base⟩, (by simp [next, hw0]), Cert.Paths4.path_entry_248_ok, (inv_same hi)
     · rw [next_regsOver (pc := 1090) hat rfl]; dsimp only [Cert.Paths4.path_entry_248]
       pcc_run [execLocalA_prod_bra, PTX.next, h42, hbr]
     · simp only [hw0, ↓reduceIte]
       exact ⟨rfl, rfl, rfl, rfl, baseRegs_frame hat.2.2.2.2.1 (by decide), trivial⟩)
theorem step_relinquish [CodeParams] (hpre : Pre P L mem0) (hs : d.site = .relinquish)
    (hi : Inv d) (hat : AtD L g d t) (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.consPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ConsStep L g d e u := by
  rcases d with ⟨_, m, n, m', n', cp, ap, resp, x, acc, base⟩; simp only at *; subst hs
  rw [tmpl_relinquish hpre hc] at hf; rcases hf with ⟨rfl, ⟨⟩⟩
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase
  land ⟨.ldBase, m, n, m', n', cp, ap, resp, x, acc, base⟩, (by simp [next]),
    Cert.Paths4.path_entry_249_ok, (inv_same hi)
  · rw [next_regsOver (pc := 1092) hat rfl]; dsimp only [Cert.Paths4.path_entry_249]
    prod_run [Nat.add_zero]
  · exact ⟨rfl, rfl, rfl, rfl, baseRegs_frame hat.2.2.2.2.1 (by fdec),
      by dsimp only [SiteRegs]; rw_r rBaseAddr, Cert.Regs.reg_load_4_addr; rtob
         rw [trunc32_ofNat_lt (n := L.sharedBase) (by omega)]⟩
theorem step_ldBase [CodeParams] (hpre : Pre P L mem0) (hs : d.site = .ldBase) (hi : Inv d)
    (hat : AtD L g d t) (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.consPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ConsStep L g d e u := by
  rcases d with ⟨_, m, n, m', n', cp, ap, resp, x, acc, base⟩; simp only at *; subst hs
  rw [tmpl_ldBase_exact hpre rfl hat hc] at hf; obtain ⟨bs, _, rfl, hu⟩ := hf; cases hu
  cases hreb : rebuild 3 bs with
  | error f => exact .inr ⟨by simp [next, hreb],
      Machine.dead_of_ub (f := f) (by simp [out, afterLoad, hat.2.1, hreb])⟩
  | ok v =>
    set t1 := st t Cert.Regs.reg_load_4_dst v with ht1
    rw [show afterLoad t [Cert.Regs.reg_load_4_dst] bs = t1 by
      simp [afterLoad, hat.2.1, Site.sub, hat.2.2.1, hreb, ht1, st, PTX.next, setRegs, setReg]]
    land ⟨.dealloc, m, n, m', n', cp, ap, resp, x, acc, v⟩, (by simp [next, hreb]),
      Cert.Paths4.path_entry_250_ok, (inv_same hi)
    · rw [state_toRegsOver (t := t1) (pc := 1094) (by simp [ht1, st, PTX.next, setReg, hat.1,
        Ref.refPcs]) (by simp [ht1, st, PTX.next, setReg, hat.2.1, Site.sub]) hat.2.2.1 hat.2.2.2.1]
      dsimp only [Cert.Paths4.path_entry_250]; prod_run []
    · exact ⟨rfl, rfl, rfl, rfl,
        baseRegs_frame (baseRegs_next (baseRegs_setReg hat.2.2.2.2.1 (by decide))) (by fdec),
        by rw_r rBaseVal, Cert.Regs.reg_load_4_dst; simp [ht1, st, PTX.next, setReg],
        by rw_r rDeallocCols, Cert.Regs.reg_tc_39_src1; rtob
           exact congrArg some (congrArg (Value.bits 32) (by decide))⟩
theorem step_dealloc [CodeParams] (hpre : Pre P L mem0) (hs : d.site = .dealloc) (hi : Inv d)
    (hat : AtD L g d t) (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.consPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ConsStep L g d e u := by
  rcases d with ⟨_, m, n, m', n', cp, ap, resp, x, acc, base⟩; simp only at *; subst hs
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_tc_39)
  have hnc := hat.2.2.2.2.2.2; rw_rh rDeallocCols, Cert.Regs.reg_tc_39_src1, hnc
  cases hr : readBits L g t 32 (.reg Cert.Regs.reg_tc_39_val) with
  | error f => simp [eventTmpl, tcTmpl, Cert.Shard4.instr_tc_39,
      show L.block % 32 = 0 by rw [hpre.block], hr, bind, Except.bind, ofExec, Fires] at hf
  | ok bv =>
    have h512 : (BitVec.ofNat 64 512).toNat = 512 := by decide
    rw [tmpl_tc_dealloc (A := Prod) (n := BitVec.ofNat 64 512) hc Cert.Shard4.code_tc_39
      (by rw [hpre.block]) hr
      (by m_simp [readBits, readReg, hnc, b32, trunc32_ofNat_lt (n := 512) (by decide)])
      (by rw [h512]; decide)] at hf; rcases hf with ⟨rfl, ⟨⟩⟩
    exact cons_next (s' := .exit) (by simp [next]) hi (by simp [hat.1, Ref.refPcs, cpc])
      (by simp [hat.2.1, Site.sub]) hat trivial
theorem step_exit [CodeParams] (hs : d.site = .exit)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.consPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ConsStep L g d e u := by
  cases d; simp only at hs hc hf ⊢; subst hs
  exact (site_ret_succ hc Cert.Shard4.code_exit_0 hf).elim
theorem step_cons [cp : CodeParams] (hchunk : cp.chunkOk = Consumer.chunkOk) (hpre : Pre P L mem0)
    (hg : g < L.threads) (htid : tidOf L g < 256) (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.consPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ConsStep L g d e u := by cases hs : d.site with
  | setMaxReg => exact step_setMaxReg hpre hg htid hs hi hat hc hf
  | clcWait => exact step_clcWait hpre hs hi hat hc hf
  | clcLoad => exact step_clcLoad hpre hs hi hat hc hf
  | clcStatus => exact step_clcStatus hs hi hat hc hf
  | clcFirst => exact step_clcFirst hs hi hat hc hf
  | clcFence => exact step_clcFence hs hi hat hc hf
  | clcBar => exact step_clcBar hpre hg htid hs hi hat hc hf
  | ack => exact step_ack hpre hg htid hs hi hat hc hf
  | accWait => exact step_accWait hpre htid hs hi hat hc hf
  | load j => exact step_load j hpre htid hs hi hat hc hf
  | loadWait j => exact step_loadWait hchunk j hpre hg htid hs hi hat hc hf
  | accArrive => exact step_accArrive hpre hg htid hs hi hat hc hf
  | drain k => exact step_drain k hs hi hat hc hf
  | barA k => exact step_barA k hpre htid hs hi hat hc hf
  | store k i el => exact step_store k i el hpre htid hs hi hat hc hf
  | barB k => exact step_barB k hpre htid hs hi hat hc hf
  | fence k => exact step_fence k hpre htid hs hi hat hc hf
  | tma k => exact step_tma k hpre htid hs hi hat hc hf
  | commit k => exact step_commit k hpre htid hs hi hat hc hf
  | finalDrain => exact step_finalDrain htid hs hi hat hc hf
  | exitArrive => exact step_exitArrive hs hi hat hc hf
  | exitWait => exact step_exitWait hs hi hat hc hf
  | relinquish => exact step_relinquish hpre hs hi hat hc hf
  | ldBase => exact step_ldBase hpre hs hi hat hc hf
  | dealloc => exact step_dealloc hpre hs hi hat hc hf
  | exit => exact step_exit hs hc hf
end
end PTX.Kernels.Fp16Gemm8192.Proof.Consumer
