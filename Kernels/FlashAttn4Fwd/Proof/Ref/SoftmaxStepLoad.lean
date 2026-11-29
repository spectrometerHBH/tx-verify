-- SPDX-License-Identifier: Apache-2.0
module

import Tactics.KernelRfl
import Kernels.FlashAttn4Fwd.Proof.Cert.Code0
import Kernels.FlashAttn4Fwd.Proof.Cert.Code1
import Kernels.FlashAttn4Fwd.Proof.Cert.Code3
import Kernels.FlashAttn4Fwd.Proof.Cert.Code4
import Kernels.FlashAttn4Fwd.Proof.Cert.Code6
import Kernels.FlashAttn4Fwd.Proof.Cert.Code7
import Kernels.FlashAttn4Fwd.Proof.Cert.Code8
import Kernels.FlashAttn4Fwd.Proof.Cert.Code9
public import Kernels.FlashAttn4Fwd.Proof.Ref.Sites
public import Kernels.FlashAttn4Fwd.Proof.Ref.Live
import Kernels.FlashAttn4Fwd.Proof.Cert.Code2
import Kernels.FlashAttn4Fwd.Proof.Cert.Code5
public import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxStepArithBase
public import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxStepWaitLd

public section

/-! # Softmax TMEM load and load-wait steps -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.Flow

noncomputable section

set_option maxRecDepth 100000
/-- The waits of the first tile's loads `0 … 2`. -/
private theorem step_ldW0_0 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
    {d : D} {t u : TState} {e : Event} {ins : Instr} (_hpre : Pre P L mem0) (hs : d.site = .ldW
    false 0) (hi : Inv L g d) (h : AtS L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u)) : Step L g d e u := by
  obtain ⟨-, hu⟩ := ldW_at hs h hc hf
  obtain ⟨site, i, tt, s, m, l⟩ := d
  simp only at hs hu hi ⊢
  subst hs
  have hw8 := hi.warp
  have hin : ∀ c', Inv L g ⟨.ld false c', i, tt, s, m, l⟩ := fun c' =>
    inv_move hi rfl rfl rfl rfl (fun h0 => by simp_all [Site.tile0])
      (fun h0 => by simp_all [Site.inTrip]) (by simp)
  let d0 : D := ⟨.ldW false 0, i, tt, s, m, l⟩
  have hu' : At u 1267 (factsFrom (Ref.Live.live 1266 ++ ldRegs false 0)
      (valueEx (valueOf L g d0) [])) := hu
  have hpk : (packVals (valueEx (valueOf L g d0) []) (ldPacks false 0) ++ []).map
      (fun p : Nat × Value => valueOf L g d0 p.1) =
      (packVals (valueEx (valueOf L g d0) []) (ldPacks false 0) ++ []).map Prod.snd := by
    kernel_rfl
  refine step_of_segD (d' := ⟨.ld false 1, i, tt, s, m, l⟩)
    (C := packsOk (valueEx (valueOf L g d0) []) (ldPacks false 0) = true)
    (fun hC => by
      have h' : WaitOk L g false 0 d0 := (waitOk_lt (by decide)).mpr hC
      simp only [next, d0, h', ite_true]; rfl)
    (fun hC => by
      have h' : ¬ WaitOk L g false 0 d0 := mt (waitOk_lt (by decide)).mp hC
      simp only [next, d0, h', ite_false]) (hin _) rfl rfl
    ((SegD.packs (pc := 1267) (liveT := Ref.Live.live 1283) noPack_asms (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (segFree_asms (by decide +kernel)) (by decide +kernel)).weaken_end
        fun R h => holds_agree hpk h) hu'

private theorem step_ldW0_1 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
    {d : D} {t u : TState} {e : Event} {ins : Instr} (_hpre : Pre P L mem0) (hs : d.site = .ldW
    false 1) (hi : Inv L g d) (h : AtS L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u)) : Step L g d e u := by
  obtain ⟨-, hu⟩ := ldW_at hs h hc hf
  obtain ⟨site, i, tt, s, m, l⟩ := d
  simp only at hs hu hi ⊢
  subst hs
  have hw8 := hi.warp
  have hin : ∀ c', Inv L g ⟨.ld false c', i, tt, s, m, l⟩ := fun c' =>
    inv_move hi rfl rfl rfl rfl (fun h0 => by simp_all [Site.tile0])
      (fun h0 => by simp_all [Site.inTrip]) (by simp)
  let d0 : D := ⟨.ldW false 1, i, tt, s, m, l⟩
  have hu' : At u 1284 (factsFrom (Ref.Live.live 1283 ++ ldRegs false 1)
      (valueEx (valueOf L g d0) [])) := hu
  have hpk : (packVals (valueEx (valueOf L g d0) []) (ldPacks false 1) ++ []).map
      (fun p : Nat × Value => valueOf L g d0 p.1) =
      (packVals (valueEx (valueOf L g d0) []) (ldPacks false 1) ++ []).map Prod.snd := by
    kernel_rfl
  refine step_of_segD (d' := ⟨.ld false 2, i, tt, s, m, l⟩)
    (C := packsOk (valueEx (valueOf L g d0) []) (ldPacks false 1) = true)
    (fun hC => by
      have h' : WaitOk L g false 1 d0 := (waitOk_lt (by decide)).mpr hC
      simp only [next, d0, h', ite_true]; rfl)
    (fun hC => by
      have h' : ¬ WaitOk L g false 1 d0 := mt (waitOk_lt (by decide)).mp hC
      simp only [next, d0, h', ite_false]) (hin _) rfl rfl
    ((SegD.packs (pc := 1284) (liveT := Ref.Live.live 1300) noPack_asms (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (segFree_asms (by decide +kernel)) (by decide +kernel)).weaken_end
        fun R h => holds_agree hpk h) hu'

private theorem step_ldW0_2 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
    {d : D} {t u : TState} {e : Event} {ins : Instr} (_hpre : Pre P L mem0) (hs : d.site = .ldW
    false 2) (hi : Inv L g d) (h : AtS L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u)) : Step L g d e u := by
  obtain ⟨-, hu⟩ := ldW_at hs h hc hf
  obtain ⟨site, i, tt, s, m, l⟩ := d
  simp only at hs hu hi ⊢
  subst hs
  have hw8 := hi.warp
  have hin : ∀ c', Inv L g ⟨.ld false c', i, tt, s, m, l⟩ := fun c' =>
    inv_move hi rfl rfl rfl rfl (fun h0 => by simp_all [Site.tile0])
      (fun h0 => by simp_all [Site.inTrip]) (by simp)
  let d0 : D := ⟨.ldW false 2, i, tt, s, m, l⟩
  have hu' : At u 1301 (factsFrom (Ref.Live.live 1300 ++ ldRegs false 2)
      (valueEx (valueOf L g d0) [])) := hu
  have hpk : (packVals (valueEx (valueOf L g d0) []) (ldPacks false 2) ++ []).map
      (fun p : Nat × Value => valueOf L g d0 p.1) =
      (packVals (valueEx (valueOf L g d0) []) (ldPacks false 2) ++ []).map Prod.snd := by
    kernel_rfl
  refine step_of_segD (d' := ⟨.ld false 3, i, tt, s, m, l⟩)
    (C := packsOk (valueEx (valueOf L g d0) []) (ldPacks false 2) = true)
    (fun hC => by
      have h' : WaitOk L g false 2 d0 := (waitOk_lt (by decide)).mpr hC
      simp only [next, d0, h', ite_true]; rfl)
    (fun hC => by
      have h' : ¬ WaitOk L g false 2 d0 := mt (waitOk_lt (by decide)).mp hC
      simp only [next, d0, h', ite_false]) (hin _) rfl rfl
    ((SegD.packs (pc := 1301) (liveT := Ref.Live.live 1317) noPack_asms (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (segFree_asms (by decide +kernel)) (by decide +kernel)).weaken_end
        fun R h => holds_agree hpk h) hu'

theorem step_ldW0 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
    {d : D} {t u : TState} {e : Event} {ins : Instr} (_hpre : Pre P L mem0) (c : Fin 4)
    (hc3 : c.val < 3) (hs : d.site = .ldW false c) (hi : Inv L g d) (h : AtS L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u)) : Step L g d e u := by
  rcases fin4_cases c with rfl | rfl | rfl | rfl <;> simp at hc3
  · exact step_ldW0_0 _hpre hs hi h hc hf
  · exact step_ldW0_1 _hpre hs hi h hc hf
  · exact step_ldW0_2 _hpre hs hi h hc hf

/-- The waits of a loop tile's loads `0 … 2`. -/
private theorem step_ldW1_0 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
    {d : D} {t u : TState} {e : Event} {ins : Instr} (_hpre : Pre P L mem0) (hs : d.site = .ldW
    true 0) (hi : Inv L g d) (h : AtS L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u)) : Step L g d e u := by
  obtain ⟨-, hu⟩ := ldW_at hs h hc hf
  obtain ⟨site, i, tt, s, m, l⟩ := d
  simp only at hs hu hi ⊢
  subst hs
  have hw8 := hi.warp
  have hin : ∀ c', Inv L g ⟨.ld true c', i, tt, s, m, l⟩ := fun c' =>
    inv_move hi rfl rfl rfl rfl (fun h0 => by simp_all [Site.tile0])
      (fun h0 => by simp_all [Site.inTrip]) (by simp)
  let d0 : D := ⟨.ldW true 0, i, tt, s, m, l⟩
  have hu' : At u 2729 (factsFrom (Ref.Live.live 2728 ++ ldRegs true 0)
      (valueEx (valueOf L g d0) [])) := hu
  have hpk : (packVals (valueEx (valueOf L g d0) []) (ldPacks true 0) ++ []).map
      (fun p : Nat × Value => valueOf L g d0 p.1) =
      (packVals (valueEx (valueOf L g d0) []) (ldPacks true 0) ++ []).map Prod.snd := by
    kernel_rfl
  refine step_of_segD (d' := ⟨.ld true 1, i, tt, s, m, l⟩)
    (C := packsOk (valueEx (valueOf L g d0) []) (ldPacks true 0) = true)
    (fun hC => by
      have h' : WaitOk L g true 0 d0 := (waitOk_lt (by decide)).mpr hC
      simp only [next, d0, h', ite_true]; rfl)
    (fun hC => by
      have h' : ¬ WaitOk L g true 0 d0 := mt (waitOk_lt (by decide)).mp hC
      simp only [next, d0, h', ite_false]) (hin _) rfl rfl
    ((SegD.packs (pc := 2729) (liveT := Ref.Live.live 2745) noPack_asms (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (segFree_asms (by decide +kernel)) (by decide +kernel)).weaken_end
        fun R h => holds_agree hpk h) hu'

private theorem step_ldW1_1 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
    {d : D} {t u : TState} {e : Event} {ins : Instr} (_hpre : Pre P L mem0) (hs : d.site = .ldW
    true 1) (hi : Inv L g d) (h : AtS L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u)) : Step L g d e u := by
  obtain ⟨-, hu⟩ := ldW_at hs h hc hf
  obtain ⟨site, i, tt, s, m, l⟩ := d
  simp only at hs hu hi ⊢
  subst hs
  have hw8 := hi.warp
  have hin : ∀ c', Inv L g ⟨.ld true c', i, tt, s, m, l⟩ := fun c' =>
    inv_move hi rfl rfl rfl rfl (fun h0 => by simp_all [Site.tile0])
      (fun h0 => by simp_all [Site.inTrip]) (by simp)
  let d0 : D := ⟨.ldW true 1, i, tt, s, m, l⟩
  have hu' : At u 2746 (factsFrom (Ref.Live.live 2745 ++ ldRegs true 1)
      (valueEx (valueOf L g d0) [])) := hu
  have hpk : (packVals (valueEx (valueOf L g d0) []) (ldPacks true 1) ++ []).map
      (fun p : Nat × Value => valueOf L g d0 p.1) =
      (packVals (valueEx (valueOf L g d0) []) (ldPacks true 1) ++ []).map Prod.snd := by
    kernel_rfl
  refine step_of_segD (d' := ⟨.ld true 2, i, tt, s, m, l⟩)
    (C := packsOk (valueEx (valueOf L g d0) []) (ldPacks true 1) = true)
    (fun hC => by
      have h' : WaitOk L g true 1 d0 := (waitOk_lt (by decide)).mpr hC
      simp only [next, d0, h', ite_true]; rfl)
    (fun hC => by
      have h' : ¬ WaitOk L g true 1 d0 := mt (waitOk_lt (by decide)).mp hC
      simp only [next, d0, h', ite_false]) (hin _) rfl rfl
    ((SegD.packs (pc := 2746) (liveT := Ref.Live.live 2762) noPack_asms (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (segFree_asms (by decide +kernel)) (by decide +kernel)).weaken_end
        fun R h => holds_agree hpk h) hu'

private theorem step_ldW1_2 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
    {d : D} {t u : TState} {e : Event} {ins : Instr} (_hpre : Pre P L mem0) (hs : d.site = .ldW
    true 2) (hi : Inv L g d) (h : AtS L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u)) : Step L g d e u := by
  obtain ⟨-, hu⟩ := ldW_at hs h hc hf
  obtain ⟨site, i, tt, s, m, l⟩ := d
  simp only at hs hu hi ⊢
  subst hs
  have hw8 := hi.warp
  have hin : ∀ c', Inv L g ⟨.ld true c', i, tt, s, m, l⟩ := fun c' =>
    inv_move hi rfl rfl rfl rfl (fun h0 => by simp_all [Site.tile0])
      (fun h0 => by simp_all [Site.inTrip]) (by simp)
  let d0 : D := ⟨.ldW true 2, i, tt, s, m, l⟩
  have hu' : At u 2763 (factsFrom (Ref.Live.live 2762 ++ ldRegs true 2)
      (valueEx (valueOf L g d0) [])) := hu
  have hpk : (packVals (valueEx (valueOf L g d0) []) (ldPacks true 2) ++ []).map
      (fun p : Nat × Value => valueOf L g d0 p.1) =
      (packVals (valueEx (valueOf L g d0) []) (ldPacks true 2) ++ []).map Prod.snd := by
    kernel_rfl
  refine step_of_segD (d' := ⟨.ld true 3, i, tt, s, m, l⟩)
    (C := packsOk (valueEx (valueOf L g d0) []) (ldPacks true 2) = true)
    (fun hC => by
      have h' : WaitOk L g true 2 d0 := (waitOk_lt (by decide)).mpr hC
      simp only [next, d0, h', ite_true]; rfl)
    (fun hC => by
      have h' : ¬ WaitOk L g true 2 d0 := mt (waitOk_lt (by decide)).mp hC
      simp only [next, d0, h', ite_false]) (hin _) rfl rfl
    ((SegD.packs (pc := 2763) (liveT := Ref.Live.live 2779) noPack_asms (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (segFree_asms (by decide +kernel)) (by decide +kernel)).weaken_end
        fun R h => holds_agree hpk h) hu'

theorem step_ldW1 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
    {d : D} {t u : TState} {e : Event} {ins : Instr} (_hpre : Pre P L mem0) (c : Fin 4)
    (hc3 : c.val < 3) (hs : d.site = .ldW true c) (hi : Inv L g d) (h : AtS L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u)) : Step L g d e u := by
  rcases fin4_cases c with rfl | rfl | rfl | rfl <;> simp at hc3
  · exact step_ldW1_0 _hpre hs hi h hc hf
  · exact step_ldW1_1 _hpre hs hi h hc hf
  · exact step_ldW1_2 _hpre hs hi h hc hf

private theorem ld_reg_0_0_lo (L : Launch) (g i tt : Nat) (s : Nat → Value)
    (m l : Value) (xs : List Value) (p : Nat) (hp : p < 16) :
    valueOf L g (atWait ⟨.ld false 0, i, tt, s, m, l⟩ false 0 xs)
      ((ldRegs false 0).getD p 0) = xs.getD p (b32 0) := by
  interval_cases p <;>
    simp only [valueOf, ctrlValues, floatValues, PTX.Flow.lookupLit, Option.getD_some, ldRegs,
      loadW] <;> rfl

private theorem ld_reg_0_0_hi (L : Launch) (g i tt : Nat) (s : Nat → Value)
    (m l : Value) (xs : List Value) (p : Nat) (hp1 : 16 ≤ p) (hp2 : p < 32) :
    valueOf L g (atWait ⟨.ld false 0, i, tt, s, m, l⟩ false 0 xs)
      ((ldRegs false 0).getD p 0) = xs.getD p (b32 0) := by
  interval_cases p <;>
    simp only [valueOf, ctrlValues, floatValues, PTX.Flow.lookupLit, Option.getD_some, ldRegs,
      loadW] <;> rfl

private theorem ld_reg_0_0 (L : Launch) (g i tt : Nat) (s : Nat → Value)
    (m l : Value) (xs : List Value) (p : Nat) (hp : p < (ldRegs false 0).length) :
    valueOf L g (atWait ⟨.ld false 0, i, tt, s, m, l⟩ false 0 xs)
      ((ldRegs false 0).getD p 0) = xs.getD p (b32 0) := by
  have hp' : p < 32 := by simpa [ldRegs] using hp
  by_cases h16 : p < 16
  · exact ld_reg_0_0_lo L g i tt s m l xs p h16
  · exact ld_reg_0_0_hi L g i tt s m l xs p (by omega) hp'

private theorem ld_reg_0_1_lo (L : Launch) (g i tt : Nat) (s : Nat → Value)
    (m l : Value) (xs : List Value) (p : Nat) (hp : p < 16) :
    valueOf L g (atWait ⟨.ld false 1, i, tt, s, m, l⟩ false 1 xs)
      ((ldRegs false 1).getD p 0) = xs.getD p (b32 0) := by
  interval_cases p <;>
    simp only [valueOf, ctrlValues, floatValues, PTX.Flow.lookupLit, Option.getD_some, ldRegs,
      loadW] <;> rfl

private theorem ld_reg_0_1_hi (L : Launch) (g i tt : Nat) (s : Nat → Value)
    (m l : Value) (xs : List Value) (p : Nat) (hp1 : 16 ≤ p) (hp2 : p < 32) :
    valueOf L g (atWait ⟨.ld false 1, i, tt, s, m, l⟩ false 1 xs)
      ((ldRegs false 1).getD p 0) = xs.getD p (b32 0) := by
  interval_cases p <;>
    simp only [valueOf, ctrlValues, floatValues, PTX.Flow.lookupLit, Option.getD_some, ldRegs,
      loadW] <;> rfl

private theorem ld_reg_0_1 (L : Launch) (g i tt : Nat) (s : Nat → Value)
    (m l : Value) (xs : List Value) (p : Nat) (hp : p < (ldRegs false 1).length) :
    valueOf L g (atWait ⟨.ld false 1, i, tt, s, m, l⟩ false 1 xs)
      ((ldRegs false 1).getD p 0) = xs.getD p (b32 0) := by
  have hp' : p < 32 := by simpa [ldRegs] using hp
  by_cases h16 : p < 16
  · exact ld_reg_0_1_lo L g i tt s m l xs p h16
  · exact ld_reg_0_1_hi L g i tt s m l xs p (by omega) hp'

private theorem ld_reg_0_2_lo (L : Launch) (g i tt : Nat) (s : Nat → Value)
    (m l : Value) (xs : List Value) (p : Nat) (hp : p < 16) :
    valueOf L g (atWait ⟨.ld false 2, i, tt, s, m, l⟩ false 2 xs)
      ((ldRegs false 2).getD p 0) = xs.getD p (b32 0) := by
  interval_cases p <;>
    simp only [valueOf, ctrlValues, floatValues, PTX.Flow.lookupLit, Option.getD_some, ldRegs,
      loadW] <;> rfl

private theorem ld_reg_0_2_hi (L : Launch) (g i tt : Nat) (s : Nat → Value)
    (m l : Value) (xs : List Value) (p : Nat) (hp1 : 16 ≤ p) (hp2 : p < 32) :
    valueOf L g (atWait ⟨.ld false 2, i, tt, s, m, l⟩ false 2 xs)
      ((ldRegs false 2).getD p 0) = xs.getD p (b32 0) := by
  interval_cases p <;>
    simp only [valueOf, ctrlValues, floatValues, PTX.Flow.lookupLit, Option.getD_some, ldRegs,
      loadW] <;> rfl

private theorem ld_reg_0_2 (L : Launch) (g i tt : Nat) (s : Nat → Value)
    (m l : Value) (xs : List Value) (p : Nat) (hp : p < (ldRegs false 2).length) :
    valueOf L g (atWait ⟨.ld false 2, i, tt, s, m, l⟩ false 2 xs)
      ((ldRegs false 2).getD p 0) = xs.getD p (b32 0) := by
  have hp' : p < 32 := by simpa [ldRegs] using hp
  by_cases h16 : p < 16
  · exact ld_reg_0_2_lo L g i tt s m l xs p h16
  · exact ld_reg_0_2_hi L g i tt s m l xs p (by omega) hp'

private theorem ld_reg_0_3_lo (L : Launch) (g i tt : Nat) (s : Nat → Value)
    (m l : Value) (xs : List Value) (p : Nat) (hp : p < 16) :
    valueOf L g (atWait ⟨.ld false 3, i, tt, s, m, l⟩ false 3 xs)
      ((ldRegs false 3).getD p 0) = xs.getD p (b32 0) := by
  interval_cases p <;>
    simp only [valueOf, ctrlValues, floatValues, PTX.Flow.lookupLit, Option.getD_some, ldRegs,
      loadW] <;> rfl

private theorem ld_reg_0_3_hi (L : Launch) (g i tt : Nat) (s : Nat → Value)
    (m l : Value) (xs : List Value) (p : Nat) (hp1 : 16 ≤ p) (hp2 : p < 32) :
    valueOf L g (atWait ⟨.ld false 3, i, tt, s, m, l⟩ false 3 xs)
      ((ldRegs false 3).getD p 0) = xs.getD p (b32 0) := by
  interval_cases p <;>
    simp only [valueOf, ctrlValues, floatValues, PTX.Flow.lookupLit, Option.getD_some, ldRegs,
      loadW] <;> rfl

private theorem ld_reg_0_3 (L : Launch) (g i tt : Nat) (s : Nat → Value)
    (m l : Value) (xs : List Value) (p : Nat) (hp : p < (ldRegs false 3).length) :
    valueOf L g (atWait ⟨.ld false 3, i, tt, s, m, l⟩ false 3 xs)
      ((ldRegs false 3).getD p 0) = xs.getD p (b32 0) := by
  have hp' : p < 32 := by simpa [ldRegs] using hp
  by_cases h16 : p < 16
  · exact ld_reg_0_3_lo L g i tt s m l xs p h16
  · exact ld_reg_0_3_hi L g i tt s m l xs p (by omega) hp'

private theorem ld_reg_1_0_lo (L : Launch) (g i tt : Nat) (s : Nat → Value)
    (m l : Value) (xs : List Value) (p : Nat) (hp : p < 16) :
    valueOf L g (atWait ⟨.ld true 0, i, tt, s, m, l⟩ true 0 xs)
      ((ldRegs true 0).getD p 0) = xs.getD p (b32 0) := by
  interval_cases p <;>
    simp only [valueOf, ctrlValues, floatValues, PTX.Flow.lookupLit, Option.getD_some, ldRegs,
      loadW] <;> rfl

private theorem ld_reg_1_0_hi (L : Launch) (g i tt : Nat) (s : Nat → Value)
    (m l : Value) (xs : List Value) (p : Nat) (hp1 : 16 ≤ p) (hp2 : p < 32) :
    valueOf L g (atWait ⟨.ld true 0, i, tt, s, m, l⟩ true 0 xs)
      ((ldRegs true 0).getD p 0) = xs.getD p (b32 0) := by
  interval_cases p <;>
    simp only [valueOf, ctrlValues, floatValues, PTX.Flow.lookupLit, Option.getD_some, ldRegs,
      loadW] <;> rfl

private theorem ld_reg_1_0 (L : Launch) (g i tt : Nat) (s : Nat → Value)
    (m l : Value) (xs : List Value) (p : Nat) (hp : p < (ldRegs true 0).length) :
    valueOf L g (atWait ⟨.ld true 0, i, tt, s, m, l⟩ true 0 xs)
      ((ldRegs true 0).getD p 0) = xs.getD p (b32 0) := by
  have hp' : p < 32 := by simpa [ldRegs] using hp
  by_cases h16 : p < 16
  · exact ld_reg_1_0_lo L g i tt s m l xs p h16
  · exact ld_reg_1_0_hi L g i tt s m l xs p (by omega) hp'

private theorem ld_reg_1_1_lo (L : Launch) (g i tt : Nat) (s : Nat → Value)
    (m l : Value) (xs : List Value) (p : Nat) (hp : p < 16) :
    valueOf L g (atWait ⟨.ld true 1, i, tt, s, m, l⟩ true 1 xs)
      ((ldRegs true 1).getD p 0) = xs.getD p (b32 0) := by
  interval_cases p <;>
    simp only [valueOf, ctrlValues, floatValues, PTX.Flow.lookupLit, Option.getD_some, ldRegs,
      loadW] <;> rfl

private theorem ld_reg_1_1_hi (L : Launch) (g i tt : Nat) (s : Nat → Value)
    (m l : Value) (xs : List Value) (p : Nat) (hp1 : 16 ≤ p) (hp2 : p < 32) :
    valueOf L g (atWait ⟨.ld true 1, i, tt, s, m, l⟩ true 1 xs)
      ((ldRegs true 1).getD p 0) = xs.getD p (b32 0) := by
  interval_cases p <;>
    simp only [valueOf, ctrlValues, floatValues, PTX.Flow.lookupLit, Option.getD_some, ldRegs,
      loadW] <;> rfl

private theorem ld_reg_1_1 (L : Launch) (g i tt : Nat) (s : Nat → Value)
    (m l : Value) (xs : List Value) (p : Nat) (hp : p < (ldRegs true 1).length) :
    valueOf L g (atWait ⟨.ld true 1, i, tt, s, m, l⟩ true 1 xs)
      ((ldRegs true 1).getD p 0) = xs.getD p (b32 0) := by
  have hp' : p < 32 := by simpa [ldRegs] using hp
  by_cases h16 : p < 16
  · exact ld_reg_1_1_lo L g i tt s m l xs p h16
  · exact ld_reg_1_1_hi L g i tt s m l xs p (by omega) hp'

private theorem ld_reg_1_2_lo (L : Launch) (g i tt : Nat) (s : Nat → Value)
    (m l : Value) (xs : List Value) (p : Nat) (hp : p < 16) :
    valueOf L g (atWait ⟨.ld true 2, i, tt, s, m, l⟩ true 2 xs)
      ((ldRegs true 2).getD p 0) = xs.getD p (b32 0) := by
  interval_cases p <;>
    simp only [valueOf, ctrlValues, floatValues, PTX.Flow.lookupLit, Option.getD_some, ldRegs,
      loadW] <;> rfl

private theorem ld_reg_1_2_hi (L : Launch) (g i tt : Nat) (s : Nat → Value)
    (m l : Value) (xs : List Value) (p : Nat) (hp1 : 16 ≤ p) (hp2 : p < 32) :
    valueOf L g (atWait ⟨.ld true 2, i, tt, s, m, l⟩ true 2 xs)
      ((ldRegs true 2).getD p 0) = xs.getD p (b32 0) := by
  interval_cases p <;>
    simp only [valueOf, ctrlValues, floatValues, PTX.Flow.lookupLit, Option.getD_some, ldRegs,
      loadW] <;> rfl

private theorem ld_reg_1_2 (L : Launch) (g i tt : Nat) (s : Nat → Value)
    (m l : Value) (xs : List Value) (p : Nat) (hp : p < (ldRegs true 2).length) :
    valueOf L g (atWait ⟨.ld true 2, i, tt, s, m, l⟩ true 2 xs)
      ((ldRegs true 2).getD p 0) = xs.getD p (b32 0) := by
  have hp' : p < 32 := by simpa [ldRegs] using hp
  by_cases h16 : p < 16
  · exact ld_reg_1_2_lo L g i tt s m l xs p h16
  · exact ld_reg_1_2_hi L g i tt s m l xs p (by omega) hp'

private theorem ld_reg_1_3_lo (L : Launch) (g i tt : Nat) (s : Nat → Value)
    (m l : Value) (xs : List Value) (p : Nat) (hp : p < 16) :
    valueOf L g (atWait ⟨.ld true 3, i, tt, s, m, l⟩ true 3 xs)
      ((ldRegs true 3).getD p 0) = xs.getD p (b32 0) := by
  interval_cases p <;>
    simp only [valueOf, ctrlValues, floatValues, PTX.Flow.lookupLit, Option.getD_some, ldRegs,
      loadW] <;> rfl

private theorem ld_reg_1_3_hi (L : Launch) (g i tt : Nat) (s : Nat → Value)
    (m l : Value) (xs : List Value) (p : Nat) (hp1 : 16 ≤ p) (hp2 : p < 32) :
    valueOf L g (atWait ⟨.ld true 3, i, tt, s, m, l⟩ true 3 xs)
      ((ldRegs true 3).getD p 0) = xs.getD p (b32 0) := by
  interval_cases p <;>
    simp only [valueOf, ctrlValues, floatValues, PTX.Flow.lookupLit, Option.getD_some, ldRegs,
      loadW] <;> rfl

private theorem ld_reg_1_3 (L : Launch) (g i tt : Nat) (s : Nat → Value)
    (m l : Value) (xs : List Value) (p : Nat) (hp : p < (ldRegs true 3).length) :
    valueOf L g (atWait ⟨.ld true 3, i, tt, s, m, l⟩ true 3 xs)
      ((ldRegs true 3).getD p 0) = xs.getD p (b32 0) := by
  have hp' : p < 32 := by simpa [ldRegs] using hp
  by_cases h16 : p < 16
  · exact ld_reg_1_3_lo L g i tt s m l xs p h16
  · exact ld_reg_1_3_hi L g i tt s m l xs p (by omega) hp'

/-- The loads `0`, `1` of the first tile. -/
theorem step_ldFirst01 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
    {d : D} {t u : TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (c : Fin 4)
    (hc2 : c.val < 2) (hs : d.site = .ld false c) (hi : Inv L g d)
    (h : At t d.site.pc (facts L g d)) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u)) : Step L g d e u := by
  obtain ⟨site, i, tt, s, m, l⟩ := d
  simp only at hs h hc hf hi ⊢
  subst hs
  have hw8 := hi.warp
  have hk : kOf L g < 4 := Nat.mod_lt _ (by decide)
  have hA : At t _ (factsAt L g _ ⟨.ld false c, i, tt, s, m, l⟩) :=
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by simpa [facts, factsAt, Site.extra] using h.2.2.2.2⟩
  have hframe : ∀ xs,
      Holds t.regs (factsAt L g (Site.ld false c).pc ⟨.ld false c, i, tt, s, m, l⟩) →
      Holds t.regs
        (factsAt L g (Site.ld false c).pc (atWait ⟨.ld false c, i, tt, s, m, l⟩ false c xs)) := by
    intro xs _
    obtain ⟨t', hr', ht'⟩ : ∃ t', run kernel asms L g 0 t = some t' ∧
        At t' (Site.ld false c).pc
          (factsAt L g (Site.ld false c).pc
            (atWait ⟨.ld false c, i, tt, s, m, l⟩ false c xs)) := by
      rcases fin4_cases c with rfl | rfl | rfl | rfl <;> simp at hc2 <;>
        sm_seg hA hpre
    cases hr'
    exact ht'.2.2.2.2
  rcases fin4_cases c with rfl | rfl | rfl | rfl <;> simp at hc2
  · obtain rfl := Option.some.inj (hc.symm.trans Flow.code_tmemLoad_0)
    have hv : valueOf L g ⟨.ld false 0, i, tt, s, m, l⟩ 1094 = b32 (tmem L g 0) := by
      simp only [valueOf, ctrlValues, PTX.Flow.lookupLit, Option.getD_some]
    refine ld_step rfl hi h
      (tcLdWait_ld false 0)
      (hv ▸ holds_mem hA.2.2.2.2 (List.mem_map.mpr ⟨1094, by table_decide, rfl⟩))
      (by simp only [tmem, stOf, kOf] at hk ⊢; omega) rfl (by decide)
      (show ∀ r ∈ Ref.Live.live Ref.Sites.tmemLoad_0, r ∉ ldRegs false 0 by decide +kernel)
      hframe (fun xs _ p hp => ld_reg_0_0 L g i tt s m l xs p hp) hf
  · obtain rfl := Option.some.inj (hc.symm.trans Flow.code_tmemLoad_1)
    have hv : valueOf L g ⟨.ld false 1, i, tt, s, m, l⟩ 1096 = b32 (tmem L g 32) := by
      simp only [valueOf, ctrlValues, PTX.Flow.lookupLit, Option.getD_some]
    refine ld_step rfl hi h
      (tcLdWait_ld false 1)
      (hv ▸ holds_mem hA.2.2.2.2 (List.mem_map.mpr ⟨1096, by table_decide, rfl⟩))
      (by simp only [tmem, stOf, kOf] at hk ⊢; omega) rfl (by decide)
      (show ∀ r ∈ Ref.Live.live Ref.Sites.tmemLoad_1, r ∉ ldRegs false 1 by decide +kernel)
      hframe (fun xs _ p hp => ld_reg_0_1 L g i tt s m l xs p hp) hf

/-- The loads `2`, `3` of the first tile. -/
theorem step_ldFirst23 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
    {d : D} {t u : TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (c : Fin 4)
    (hc2 : 2 ≤ c.val) (hs : d.site = .ld false c) (hi : Inv L g d)
    (h : At t d.site.pc (facts L g d)) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u)) : Step L g d e u := by
  obtain ⟨site, i, tt, s, m, l⟩ := d
  simp only at hs h hc hf hi ⊢
  subst hs
  have hw8 := hi.warp
  have hk : kOf L g < 4 := Nat.mod_lt _ (by decide)
  have hA : At t _ (factsAt L g _ ⟨.ld false c, i, tt, s, m, l⟩) :=
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by simpa [facts, factsAt, Site.extra] using h.2.2.2.2⟩
  have hframe : ∀ xs,
      Holds t.regs (factsAt L g (Site.ld false c).pc ⟨.ld false c, i, tt, s, m, l⟩) →
      Holds t.regs
        (factsAt L g (Site.ld false c).pc (atWait ⟨.ld false c, i, tt, s, m, l⟩ false c xs)) := by
    intro xs _
    obtain ⟨t', hr', ht'⟩ : ∃ t', run kernel asms L g 0 t = some t' ∧
        At t' (Site.ld false c).pc
          (factsAt L g (Site.ld false c).pc
            (atWait ⟨.ld false c, i, tt, s, m, l⟩ false c xs)) := by
      rcases fin4_cases c with rfl | rfl | rfl | rfl <;> simp at hc2 <;>
        sm_seg hA hpre
    cases hr'
    exact ht'.2.2.2.2
  rcases fin4_cases c with rfl | rfl | rfl | rfl <;> simp at hc2
  · obtain rfl := Option.some.inj (hc.symm.trans Flow.code_tmemLoad_2)
    have hv : valueOf L g ⟨.ld false 2, i, tt, s, m, l⟩ 1097 = b32 (tmem L g 64) := by
      simp only [valueOf, ctrlValues, PTX.Flow.lookupLit, Option.getD_some]
    refine ld_step rfl hi h
      (tcLdWait_ld false 2)
      (hv ▸ holds_mem hA.2.2.2.2 (List.mem_map.mpr ⟨1097, by table_decide, rfl⟩))
      (by simp only [tmem, stOf, kOf] at hk ⊢; omega) rfl (by decide)
      (show ∀ r ∈ Ref.Live.live Ref.Sites.tmemLoad_2, r ∉ ldRegs false 2 by decide +kernel)
      hframe (fun xs _ p hp => ld_reg_0_2 L g i tt s m l xs p hp) hf
  · obtain rfl := Option.some.inj (hc.symm.trans Flow.code_tmemLoad_3)
    have hv : valueOf L g ⟨.ld false 3, i, tt, s, m, l⟩ 1095 = b32 (tmem L g 96) := by
      simp only [valueOf, ctrlValues, PTX.Flow.lookupLit, Option.getD_some]
    refine ld_step rfl hi h
      (tcLdWait_ld false 3)
      (hv ▸ holds_mem hA.2.2.2.2 (List.mem_map.mpr ⟨1095, by table_decide, rfl⟩))
      (by simp only [tmem, stOf, kOf] at hk ⊢; omega) rfl (by decide)
      (show ∀ r ∈ Ref.Live.live Ref.Sites.tmemLoad_3, r ∉ ldRegs false 3 by decide +kernel)
      hframe (fun xs _ p hp => ld_reg_0_3 L g i tt s m l xs p hp) hf

/-- The loads `0`, `1` of a loop tile. -/
theorem step_ldLoop01 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
    {d : D} {t u : TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (c : Fin 4)
    (hc2 : c.val < 2) (hs : d.site = .ld true c) (hi : Inv L g d)
    (h : At t d.site.pc (facts L g d)) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u)) : Step L g d e u := by
  obtain ⟨site, i, tt, s, m, l⟩ := d
  simp only at hs h hc hf hi ⊢
  subst hs
  have hw8 := hi.warp
  have hk : kOf L g < 4 := Nat.mod_lt _ (by decide)
  have hA : At t _ (factsAt L g _ ⟨.ld true c, i, tt, s, m, l⟩) :=
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by simpa [facts, factsAt, Site.extra] using h.2.2.2.2⟩
  have hframe : ∀ xs,
      Holds t.regs (factsAt L g (Site.ld true c).pc ⟨.ld true c, i, tt, s, m, l⟩) →
      Holds t.regs
        (factsAt L g (Site.ld true c).pc (atWait ⟨.ld true c, i, tt, s, m, l⟩ true c xs)) := by
    intro xs _
    obtain ⟨t', hr', ht'⟩ : ∃ t', run kernel asms L g 0 t = some t' ∧
        At t' (Site.ld true c).pc
          (factsAt L g (Site.ld true c).pc
            (atWait ⟨.ld true c, i, tt, s, m, l⟩ true c xs)) := by
      rcases fin4_cases c with rfl | rfl | rfl | rfl <;> simp at hc2 <;>
        sm_seg hA hpre
    cases hr'
    exact ht'.2.2.2.2
  rcases fin4_cases c with rfl | rfl | rfl | rfl <;> simp at hc2
  · obtain rfl := Option.some.inj (hc.symm.trans Flow.code_tmemLoad_4)
    have hv : valueOf L g ⟨.ld true 0, i, tt, s, m, l⟩ 2057 = b32 (tmem L g 0) := by
      simp only [valueOf, ctrlValues, PTX.Flow.lookupLit, Option.getD_some]
    refine ld_step rfl hi h
      (tcLdWait_ld true 0)
      (hv ▸ holds_mem hA.2.2.2.2 (List.mem_map.mpr ⟨2057, by table_decide, rfl⟩))
      (by simp only [tmem, stOf, kOf] at hk ⊢; omega) rfl (by decide)
      (show ∀ r ∈ Ref.Live.live Ref.Sites.tmemLoad_4, r ∉ ldRegs true 0 by decide +kernel)
      hframe (fun xs _ p hp => ld_reg_1_0 L g i tt s m l xs p hp) hf
  · obtain rfl := Option.some.inj (hc.symm.trans Flow.code_tmemLoad_5)
    have hv : valueOf L g ⟨.ld true 1, i, tt, s, m, l⟩ 2059 = b32 (tmem L g 32) := by
      simp only [valueOf, ctrlValues, PTX.Flow.lookupLit, Option.getD_some]
    refine ld_step rfl hi h
      (tcLdWait_ld true 1)
      (hv ▸ holds_mem hA.2.2.2.2 (List.mem_map.mpr ⟨2059, by table_decide, rfl⟩))
      (by simp only [tmem, stOf, kOf] at hk ⊢; omega) rfl (by decide)
      (show ∀ r ∈ Ref.Live.live Ref.Sites.tmemLoad_5, r ∉ ldRegs true 1 by decide +kernel)
      hframe (fun xs _ p hp => ld_reg_1_1 L g i tt s m l xs p hp) hf

/-- The loads `2`, `3` of a loop tile. -/
theorem step_ldLoop23 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
    {d : D} {t u : TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (c : Fin 4)
    (hc2 : 2 ≤ c.val) (hs : d.site = .ld true c) (hi : Inv L g d)
    (h : At t d.site.pc (facts L g d)) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u)) : Step L g d e u := by
  obtain ⟨site, i, tt, s, m, l⟩ := d
  simp only at hs h hc hf hi ⊢
  subst hs
  have hw8 := hi.warp
  have hk : kOf L g < 4 := Nat.mod_lt _ (by decide)
  have hA : At t _ (factsAt L g _ ⟨.ld true c, i, tt, s, m, l⟩) :=
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by simpa [facts, factsAt, Site.extra] using h.2.2.2.2⟩
  have hframe : ∀ xs,
      Holds t.regs (factsAt L g (Site.ld true c).pc ⟨.ld true c, i, tt, s, m, l⟩) →
      Holds t.regs
        (factsAt L g (Site.ld true c).pc (atWait ⟨.ld true c, i, tt, s, m, l⟩ true c xs)) := by
    intro xs _
    obtain ⟨t', hr', ht'⟩ : ∃ t', run kernel asms L g 0 t = some t' ∧
        At t' (Site.ld true c).pc
          (factsAt L g (Site.ld true c).pc
            (atWait ⟨.ld true c, i, tt, s, m, l⟩ true c xs)) := by
      rcases fin4_cases c with rfl | rfl | rfl | rfl <;> simp at hc2 <;>
        sm_seg hA hpre
    cases hr'
    exact ht'.2.2.2.2
  rcases fin4_cases c with rfl | rfl | rfl | rfl <;> simp at hc2
  · obtain rfl := Option.some.inj (hc.symm.trans Flow.code_tmemLoad_6)
    have hv : valueOf L g ⟨.ld true 2, i, tt, s, m, l⟩ 2060 = b32 (tmem L g 64) := by
      simp only [valueOf, ctrlValues, PTX.Flow.lookupLit, Option.getD_some]
    refine ld_step rfl hi h
      (tcLdWait_ld true 2)
      (hv ▸ holds_mem hA.2.2.2.2 (List.mem_map.mpr ⟨2060, by table_decide, rfl⟩))
      (by simp only [tmem, stOf, kOf] at hk ⊢; omega) rfl (by decide)
      (show ∀ r ∈ Ref.Live.live Ref.Sites.tmemLoad_6, r ∉ ldRegs true 2 by decide +kernel)
      hframe (fun xs _ p hp => ld_reg_1_2 L g i tt s m l xs p hp) hf
  · obtain rfl := Option.some.inj (hc.symm.trans Flow.code_tmemLoad_7)
    have hv : valueOf L g ⟨.ld true 3, i, tt, s, m, l⟩ 2058 = b32 (tmem L g 96) := by
      simp only [valueOf, ctrlValues, PTX.Flow.lookupLit, Option.getD_some]
    refine ld_step rfl hi h
      (tcLdWait_ld true 3)
      (hv ▸ holds_mem hA.2.2.2.2 (List.mem_map.mpr ⟨2058, by table_decide, rfl⟩))
      (by simp only [tmem, stOf, kOf] at hk ⊢; omega) rfl (by decide)
      (show ∀ r ∈ Ref.Live.live Ref.Sites.tmemLoad_7, r ∉ ldRegs true 3 by decide +kernel)
      hframe (fun xs _ p hp => ld_reg_1_3 L g i tt s m l xs p hp) hf

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
