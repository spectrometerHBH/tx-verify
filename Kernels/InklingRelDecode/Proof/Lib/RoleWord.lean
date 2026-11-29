-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.Flow.SharedSym
public import Lemmas.Flow.MemTmpl
public import Kernels.InklingRelDecode.Assumptions
public import Kernels.InklingRelDecode.Spec
public import Lemmas.Flow.Regs
public import Lemmas.Protocol.NamedBarEarlyMember
public import Lemmas.Protocol.NamedBarExitCycle
public import Lemmas.Protocol.NamedBarLedger
public import Lemmas.Protocol.NamedBarPhaseKeys
public import Lemmas.Protocol.NamedBarReleased
public import Lemmas.Kernel.Safety.HandoffExits
public import Lemmas.Kernel.Safety.HandoffPhased
public import Lemmas.Kernel.Safety.TmemAlloc
public import Lemmas.Order.ReadSame
public import Lemmas.Protocol.FirstPublished
public import Lemmas.Protocol.PairTmaRing.Hyp
public import Lemmas.Protocol.BarTable
import Lemmas.Flow.NotBulk
import Lemmas.Flow.Final
import Kernels.InklingRelDecode.Proof.Cert.Code1
import Kernels.InklingRelDecode.Proof.Cert.Code5

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Flow

variable {L : Launch} {g pc : Nat} {A : List Assumption} {t : TState} {e : Event}

/-- The 32-bit wrap of `x + n` as the address of a shared symbol plus an offset is its residue. -/
theorem wrapAddr32_ofNat (x n : Nat) :
    wrapAddr 32 (BitVec.ofNat 64 x) (n : Int) = (x + n) % 2 ^ 32 := by
  simp only [wrapAddr, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt]
  have h : ((n : Int) % ((2 ^ 64 : Nat) : Int)).toNat = n % 2 ^ 64 := by
    omega
  rw [h]
  omega

/-- The footprint of a plain four-byte access at `l`, element `elem` of its vector access. -/
@[expose] def wordAcc (l : Loc) (elem : Nat := 0) : Acc := { loc := l, size := 4, elem := elem }

/-- `st.shared.v<vec>.b32 [global_smem + off], {srcs}`, as the decoder gives it. -/
@[expose] def symStore (vec : Nat) (off : Int) (srcs : List Opnd) : MemAccess :=
  { kind := .store, space := some (.shared .cta), sem := .weak, elem := .int .b 32, vec := vec,
    addr := { base := .sharedSym 0, off := off }, srcs := srcs }

theorem symStore_rule {vec : Nat} {off : Int} {srcs : List Opnd} (hl : srcs.length = vec)
    (hv : vec = 1 ∨ vec = 2 ∨ vec = 4) : (symStore vec off srcs).rule = some .threadAccess := by
  unfold symStore
  rcases hv with rfl | rfl | rfl <;> simp [MemAccess.rule, memTypeOk, DType.width, hl]

theorem symStore_loc (vec : Nat) (off : Int) (srcs : List Opnd) :
    (symStore vec off srcs).locSpace? = none := rfl

/-- **A store to a shared symbol plus an offset** writes element `j` (the thread's sub-step) of its
vector access: four bytes `storeValue 32` of the element's source, at `sharedBase + off + 4 j`
(modulo `2 ^ 32`) of the thread's CTA. -/
theorem fires_st_sym {vec j : Nat} {off : Int} {srcs : List Opnd} {o : Opnd} {v : Value}
    {u : TState} {op : Op} (hop : op = .mem (symStore vec off srcs)) (hoff : 0 ≤ off)
    (hsub : t.sub = j) (ho : srcs[j]? = some o)
    (hv : readValue L g t 32 o = .ok v)
    (hl : srcs.length = vec) (hvec : vec = 1 ∨ vec = 2 ∨ vec = 4)
    (hf : Fires pc (eventTmpl A L g t op) e (some u)) :
    ∃ v', storeValue 32 v = .ok v' ∧
      e = ⟨pc, .wr (wordAcc ⟨.shared, g / L.block, (L.sharedBase + off.toNat) % 2 ^ 32 + 4 * j⟩ j)
        v'.toBytes⟩ := by
  subst hop
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hoff
  simp only [Int.toNat_natCast]
  have hm : memTmpl A L g t (symStore vec (n : Int) srcs) =
      accessTmpl A L g t (symStore vec (n : Int) srcs) := by
    simp [memTmpl, symStore_rule hl hvec, symStore_loc]
  simp only [eventTmpl] at hf
  change Fires pc (memTmpl A L g t (symStore vec (n : Int) srcs)) e (some u) at hf
  rw [hm] at hf
  simp only [accessTmpl, symStore] at hf
  rw [accessAcc_of_weak rfl] at hf
  have hw : wrapAddr 32 (BitVec.ofNat 64 (L.sharedBase + 0)) (n : Int) =
      (L.sharedBase + 0 + n) % 2 ^ 32 := wrapAddr32_ofNat (L.sharedBase + 0) n
  simp only [accessLoc, pure, Except.pure, bind, Except.bind, hsub, elemAcc, hw] at hf
  simp [DType.width, ho, hv, CacheHints.globalOnly] at hf
  have hv8 : vec ≠ 8 := by rcases hvec with rfl | rfl | rfl <;> decide
  simp only [hv8, ↓reduceIte] at hf
  by_cases hal : (L.sharedBase + n) % 4294967296 % (4 * vec) = 0
  · simp only [hal, ↓reduceIte] at hf
    rcases hsv : storeValue 32 v with f | v'
    · simp only [hsv, Fires] at hf
      exact absurd hf.2 (by simp)
    · simp only [hsv, Fires, Loc.at] at hf
      exact ⟨v', rfl, by rw [hf.1]; rfl⟩
  · simp only [hal, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, Fires] at hf
    exact absurd hf.2 (by simp)

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Flow PTX.Proof

private theorem scalar_sub {A L g t e u pc x off} (hf : Fires pc (eventTmpl A L g t
    (.mem (symStore 1 off [.imm x]))) e (some u)) : t.sub = 0 := by
  by_contra h
  have miss : ([Opnd.imm x] : List Opnd)[t.sub]? = none := List.getElem?_eq_none (by simp; omega)
  have hr : (symStore 1 off [.imm x]).rule = some .threadAccess :=
    symStore_rule rfl (Or.inl rfl)
  simp only [eventTmpl,memTmpl,hr] at hf
  change Fires pc (accessTmpl A L g t (symStore 1 off [.imm x])) e (some u) at hf
  simp only [accessTmpl,symStore,miss] at hf
  split at hf <;> cases hf.2

/-- The two scalar publications to the dispatch table write immediate words. -/
theorem role_word {Q L m X g k pc a bs x} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k) = some ⟨pc,.wr a bs⟩)
    (site : (pc=570 ∧ x=16777730) ∨ (pc=2848 ∧ x=50529027)) :
    a = wordAcc ⟨.shared,g/L.block,L.sharedBase+213336⟩ ∧ bs = (b32 x).toBytes := by
  have code : kernel.code[pc]? = some ⟨none,.mem (symStore 1 213336 [.imm x])⟩ := by
    rcases site with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Flow.code_570
    · exact Flow.code_2848
  obtain ⟨_,bad⟩ | ⟨t,ins,o,_,hc,fire⟩ := get_source hX he
  · cases bad
  obtain rfl := Option.some.inj (hc.symm.trans code)
  cases o with
  | none =>
    rcases fires_none_ends fire with ⟨_,bad⟩|bad <;> cases bad
  | some u =>
    change Fires pc (eventTmpl Assumptions.all L g t (.mem (symStore 1 213336 [.imm x])))
      ⟨pc,.wr a bs⟩ (some u) at fire
    generalize Assumptions.all = A at fire
    have sub := scalar_sub (off := 213336) (A := A) (L := L) (g := g) (t := t)
      (pc := pc) (x := (x : Int))
      (u := u) (e := ⟨pc,.wr a bs⟩)
    have src : readValue L g t 32 (.imm x) = .ok (b32 x) := by
      rcases site with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
    have get := fires_st_sym (A := A) (L := L) (g := g) (pc := pc) (t := t)
      (e := ⟨pc,.wr a bs⟩) (u := u) (op := .mem (symStore 1 213336 [.imm x]))
      (vec := 1) (off := 213336) (srcs := [.imm x]) (j := 0) (o := .imm x) (v := b32 x)
      rfl (by decide)
    generalize eventTmpl A L g t (.mem (symStore 1 213336 [.imm x])) = tpl at fire get sub
    obtain ⟨v,hv,eq⟩ := get (sub (by exact fire)) rfl src rfl (Or.inl rfl) (by exact fire)
    rw [storeValue_of_bytes (by rfl)] at hv
    cases hv
    obtain ⟨addr,rfl⟩ := Kind.wr.inj (congrArg Event.kind eq)
    have bound := hp.sharedRange
    change L.sharedBase+213340≤2^18 at bound
    change a = wordAcc ⟨.shared,g/L.block,(L.sharedBase+213336)%2^32 + 4*0⟩ 0 at addr
    rw [Nat.mod_eq_of_lt (show L.sharedBase+213336<2^32 by omega)] at addr
    exact ⟨addr,rfl⟩

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Proof

/-- A word of the block table of request `z` that a block-table load reads: the page of one of
its slabs. -/
@[expose] def PageWord (Q : Params) (z : Nat) (v : Value) : Prop :=
  ∃ s < 2 * Q.blocks z, v = b32 (Q.page z s)

/-- The block-table word the loop of counter `c` reads at CTA coordinate `x`: the page of slab
`2 (splits j + x) + δ` of request `z`, for the loop index `j` that `c` holds. -/
@[expose] def PageAt (Q : Params) (z x δ : Nat) (c v : Value) : Prop :=
  ∃ j, c = b32 j ∧ j < 2 ^ 31 ∧ 2 * (Q.splits * j + x) + δ < 2 * Q.blocks z ∧
    v = b32 (Q.page z (2 * (Q.splits * j + x) + δ))

theorem PageAt.word {Q : Params} {z x δ : Nat} {c v : Value} (h : PageAt Q z x δ c v) :
    PageWord Q z v :=
  let ⟨_, _, _, hs, e⟩ := h
  ⟨_, hs, e⟩

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

section
end

public section

/-! Unique, published initialization of an mbarrier and its subsequent lifetime. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Proof PTX.Flow AsyncCopy MBarrier

noncomputable section

variable {L : Launch} {K : Kernel} {A : List Assumption} {mem0 : Mem0} {X : Execution}

variable (hX : Consistent L K A mem0 X) {m : Loc} {e : EvId} {c : Nat} (hinit : X.MbInit e m c)
    (hcount : validCount c) (hsite : ∀ i pc n, X.get i = some ⟨pc, .mbInit m n⟩ → i = e ∧ n = c)
include hX hinit hcount hsite

/-- **An object initialized once, published to its other records, is initialized first.** -/
theorem initFirst_of_published
    (hpub : ∀ s ∈ X.objects m, (∀ n, s.action ≠ .init n) → InitPublished L X e s.id.issuer m) :
    PairTmaRing.InitFirst X m c := by
  intro _ _
  obtain ⟨r0, h0, hid, ha, hf, -⟩ := init_record_success_of_unique_init hX hinit hcount
    (fun _ s _ hs ha => (BarTable.init_source_of_site hX hsite (List.mem_of_getElem? hs) ha).1)
    (fun _ s hs hnon => object_not_before_of_published hX ⟨c, hinit⟩
      (hpub s (List.mem_of_getElem? hs) hnon))
  refine ⟨r0, h0, ha, hf, fun q hq ⟨n, hqa⟩ => ?_⟩
  exact hX.record_eq hq (List.mem_of_getElem? h0)
    ((BarTable.init_source_of_site hX hsite hq hqa).1.trans hid.symm)

/-- **Every record of an object initialized once and published lies in an initialized lifetime
published to its issue**, in an execution with no invalidation. -/
theorem objectPublished_of_init (hinval : ∀ v m', ¬ X.MbInval v m')
    (hpub : ∀ s ∈ X.objects m, (∀ n, s.action ≠ .init n) → InitPublished L X e s.id.issuer m) :
    ∀ r ∈ X.objects m, ObjectPublished L X m r := by
  intro r hr
  obtain ⟨r0, h0, hid, ha, hf, -⟩ := init_record_success_of_unique_init hX hinit hcount
    (fun _ s _ hs ha => (BarTable.init_source_of_site hX hsite (List.mem_of_getElem? hs) ha).1)
    (fun _ s hs hnon => object_not_before_of_published hX ⟨c, hinit⟩
      (hpub s (List.mem_of_getElem? hs) hnon))
  exact objectPublished_of_first hX h0 hid ha hf hinit hinval hpub hr

end
end PTX.Kernels.InklingRelDecode.Proof.Lib
end
