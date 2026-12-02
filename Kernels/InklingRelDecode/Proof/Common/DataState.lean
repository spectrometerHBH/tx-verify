-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Common.DataCollective
public import Kernels.InklingRelDecode.Proof.Common.DataScriptSoft
public import Kernels.InklingRelDecode.Proof.Common.FinalBarrier
public import Kernels.InklingRelDecode.Proof.Common.LaunchRounds
public import Kernels.InklingRelDecode.Proof.Common.ShuffleOrdinal
public import Kernels.InklingRelDecode.Proof.Common.TcCount

/-! ## Common.DataState -/

section

public section

/-! # The states of a data warp against its script

`DataCnt p lim σ c`: the number `c` of collectives a data lane has made at the state `σ`, as far as
the state fixes it (exactly for the startup, the prologue and the Softmax, from below for the
epilogue). `data_state` then gives the three facts of the classification: a state is at a
collective exactly when the script has its pc at `c`, its time is the slot of `c`, and a state at no
collective is earlier than every later slot. -/

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX

variable {Q : Params} {L : Launch} {g : Nat}

/-- What a state says about the collectives its lane has made (`p` preloaded blocks, `lim`
loop rounds). -/
@[expose] def DataCnt (p lim : Nat) : (thread Q L g).D → Nat → Prop
  | (.inl s, _), c => c = startCount s.site
  | (.inr ⟨.inl (.prologue _), .inl d⟩, _), c =>
    c = proCount p d.site ∧ ∀ b : Fin 3, d.site.block = some b → b.val < p
  | (.inr ⟨.inl (.prologue _), .inr ⟨_, .inl d⟩⟩, _), c =>
    c = softCount p d.i d.site ∧ d.site ≠ .epilogue ∧
      (d.site.isShuffle = true → d.i < lim) ∧ (d.i < lim ∨ lim = 0) ∧
      (Softmax.needsPrevious d.site = true → 0 < d.i)
  | (.inr ⟨.inl (.prologue _), .inr ⟨_, .inr ⟨_, e⟩⟩⟩, _), c =>
    epiBase p lim ≤ c ∧ (e.site = .shfl → c = epiBase p lim ∧ lim ≠ 0) ∧
      (e.site ≠ .wait → e.site ≠ .shfl → lim ≠ 0 → epiBase p lim + 1 ≤ c)
  | _, _ => False

/-- The clock of a data lane's state: the time table's, by role. -/
@[expose] def stateClock : (thread Q L g).D → Nat
  | (.inl s, _) => startClock s.site
  | (.inr ⟨.inl (.prologue _), .inl d⟩, _) => proClock d.site
  | (.inr ⟨.inl (.prologue _), .inr ⟨_, .inl d⟩⟩, _) => softClock d.site d.i
  | (.inr ⟨.inl (.prologue _), .inr ⟨_, .inr ⟨_, e⟩⟩⟩, _) => epiClock e.site
  | _ => 0

/-- With no loop rounds the script ends before the Softmax. -/
private theorem cn_none_zero {p n : Nat} (h : 13 + 5 * p ≤ n) : dataCn p 0 n = none := by
  have h0 : ¬ n = 0 := by omega
  have h1 : ¬ n ≤ 12 + 5 * p := by omega
  have e : Lib.shflBase 0 = 0 := by simp [Lib.shflBase]
  simp [dataCn, h0, h1, e]

/-- The three facts of a state with pc `pc` and clock `clk` at script position `c`. -/
@[expose] def DataFacts (p lim c pc clk : Nat) : Prop :=
  (isWarpAt pc = true ↔ dataCn p lim c = some pc) ∧
  (isWarpAt pc = true → clk = dataSlot p lim c) ∧
  (isWarpAt pc = false → ∀ n, (dataCn p lim n).isSome = true → c ≤ n → clk < dataSlot p lim n)

/-- **The three facts of a data state** at a script position. -/
theorem data_state {p lim : Nat} (hp : p ≤ 3) (hl : lim < 2 ^ 31) {σ : (thread Q L g).D} {c : Nat}
    (h : DataCnt p lim σ c) : DataFacts p lim c ((thread Q L g).pc σ) (stateClock σ) := by
  obtain ⟨s, n⟩ := σ
  rcases s with st | ⟨r, d⟩
  · change c = startCount st.site at h
    subst h
    change DataFacts p lim _ st.site.pc (startClock st.site)
    exact ⟨start_at_iff p lim st.site, fun w => (start_slot_at p lim _ w).symm,
      fun w m _ le => start_slot_lt (p := p) (lim := lim) st.site w le⟩
  rcases r with r | r
  · cases r with
    | dispatch => exact h.elim
    | prologue w =>
      rcases d with d | ⟨ent, d | ⟨u, d⟩⟩
      · obtain ⟨rfl, gate⟩ := h
        change DataFacts p lim _ d.site.pc (proClock d.site)
        exact ⟨pro_at_iff hp gate, fun w => (pro_slot_at hp gate w).symm, fun w m hn le =>
          pro_slot_lt hp hl gate w hn le⟩
      · obtain ⟨rfl, noE, sh, early, pv⟩ := h
        change DataFacts p lim _ d.site.pc (softClock d.site d.i)
        refine ⟨soft_at_iff d.site sh pv, fun w => ?_, fun w m hn le => ?_⟩
        · have w' : d.site.isShuffle = true := by rwa [← soft_warp_iff]
          exact (soft_slot_at (p := p) (lim := lim) d.site (sh w') pv w).symm
        · rcases early with lt | rfl
          · exact soft_slot_lt (p := p) (lim := lim) hp hl d.site (.inl ⟨noE, lt⟩)
              (by rwa [← soft_warp_iff]) pv hn le
          · exfalso
            have := cn_none_zero (p := p) (n := m) (by unfold softCount at le; omega)
            rw [this] at hn
            cases hn
      · obtain ⟨hc, hs, past⟩ := h
        change DataFacts p lim _ d.site.pc (epiClock d.site)
        refine ⟨epi_at_iff d.site hc hs, fun w => ?_, fun w m hn le => ?_⟩
        · have sh : d.site = .shfl := by
            have := epi_warp_iff d.site
            rw [w] at this
            exact of_decide_eq_true this.symm
          obtain ⟨rfl, -⟩ := hs sh
          rw [epi_slot_at (p := p) (lim := lim), sh]
        · have sh : d.site ≠ .shfl := fun e => by
            have := epi_warp_iff d.site
            rw [w] at this
            simp [e] at this
          exact epi_slot_lt d.site hc sh (fun a b => past a sh b) hn le
  · exact h.elim

private theorem cn_le {p lim n : Nat} (h : (dataCn p lim n).isSome = true) :
    n < epiBase p lim ∨ (lim ≠ 0 ∧ n = epiBase p lim) := by
  have e : epiBase p lim = 13 + 5 * p + Lib.shflBase lim := rfl
  unfold dataCn at h
  split_ifs at h with a b c d
  · omega
  · omega
  · omega
  · omega
  · simp at h

/-- **A state at the exit** has made more collectives than the script has. -/
theorem data_exit {p lim : Nat} {σ : (thread Q L g).D} {c : Nat} (h : DataCnt p lim σ c)
    (hpc : (thread Q L g).pc σ = 2855) :
    ∀ n, (dataCn p lim n).isSome = true → n < c := by
  intro n hn
  obtain ⟨s, k⟩ := σ
  rcases s with st | ⟨r, d⟩
  · change st.site.pc = 2855 at hpc
    exfalso
    revert hpc
    cases st.site <;> first | decide | (rename_i r; cases r <;> decide)
  rcases r with r | r
  · cases r with
    | dispatch => exact h.elim
    | prologue w =>
      rcases d with d | ⟨ent, d | ⟨u, d⟩⟩
      · have := d.site.pc_range
        change d.site.pc = 2855 at hpc
        omega
      · change d.site.pc = 2855 at hpc
        rcases d.site.pc_range with a | a
        · omega
        · exfalso
          obtain ⟨-, noE, -⟩ := h
          exact noE a
      · obtain ⟨hc, hs, past⟩ := h
        change d.site.pc = 2855 at hpc
        have nw : d.site ≠ .wait := fun e => by rw [e] at hpc; exact absurd hpc (by decide)
        have ns : d.site ≠ .shfl := fun e => by rw [e] at hpc; exact absurd hpc (by decide)
        rcases cn_le hn with a | ⟨nz, rfl⟩
        · omega
        · have := past nw ns nz
          omega
  · exact h.elim

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.DataCls -/

section

public section

/-! # The collectives a data lane has made, against its script

`data_cnt`: at every state a data lane reaches, the number of warp collectives it has made is what
`DataCnt` says of its state, from the ordinals of its shuffles and elections. -/

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat}

private theorem pro_block_pc (s : Prologue.Site) (b : Fin 3) (h : s.block = some b) :
    41 < s.pc := by
  have ck : Prologue.allSites.all (fun s => s.block.isNone || decide (41 < s.pc)) = true := by
    decide +kernel
  have := List.all_eq_true.mp ck s (ds_mem_all s)
  simp only [h, Option.isNone_some, Bool.false_or, decide_eq_true_eq] at this
  exact this

private theorem shuf_loop (s : Softmax.Site) (h : s.isShuffle = true) :
    s ≠ .setMaxReg ∧ s ≠ .bar0 ∧ (∀ j, s ≠ .pre j) ∧ s ≠ .epilogue := by
  cases s <;> simp_all [Softmax.Site.isShuffle]

/-- A prologue site of a block is one of the preloaded blocks. -/
private theorem gate_of {w d n} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hg : g < L.threads) (hk : k ≤ (X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some (proState w d n))) (nu : NoUbBefore X g
        k) :
    ∀ b : Fin 3, d.site.block = some b → b.val < Iface.preloadCount Q L (g / L.block) := by
  intro b hb
  have hist := (data_reference hp hX hk hs (prefix_ub_zero hs nu)).1
  have c41 := pro_block_pc _ b hb
  have cap := Prologue.preload_count hp hg (hist.known.first (by omega))
    (hist.known.last (by omega)) (hist.known.seq (by omega))
  have := hist.block b hb
  have := b.isLt
  omega

private theorem data_n {σ : (thread Q L g).D} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (lane : g % L.block < 128)
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some σ)) (nu : NoUbBefore X g k) :
    collCount X g k = σ.2 .shfl + σ.2 .elect := by
  rw [data_collCount hp hX lane nu, fcount hs, fcount hs]
  rfl

/-- **A data lane's state** says how many collectives the lane has made. -/
theorem data_cnt {σ : (thread Q L g).D} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hg : g < L.threads)
    (lane : g % L.block < 128) (hk : k ≤ (X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some σ)) (nu : NoUbBefore X g k) :
    DataCnt (Iface.preloadCount Q L (g / L.block)) (Lib.blocksOf Q L (g / L.block)) σ
      (collCount X g k) := by
  rw [data_n hp hX lane hs nu]
  obtain ⟨s, n⟩ := σ
  rcases s with st | ⟨r, d⟩
  · have a := shfl_startup_exact hp hX hk hs nu
    have b := elect_startup hp hX hk hs nu
    change n .shfl + n .elect = startCount st.site
    rw [a, b]
    cases st.site <;> rfl
  rcases r with r | r
  · cases r with
    | dispatch w x => exact absurd (worker_warp hp hX hk hs).1 (by omega)
    | prologue w =>
      rcases d with d | ⟨ent, d | ⟨u, d⟩⟩
      · have a := shfl_prologue hp hX hk hs nu
        have b := elect_prologue hp hX hk hs nu
        refine ⟨?_, gate_of hp hX hg hk hs nu⟩
        show n .shfl + n .elect = proCount _ d.site
        unfold proCount
        omega
      · have a := shfl_ordinal hp hX hk hs nu
        have b := elect_late hp hX hk hs nu
        have tbl := reached_table hf hg nu hs
        have inv : Softmax.Control.Inv ent (g % L.block) d := tbl.1.1
        have lim := reached_limit hp hX hg hk hs
        have pv := shfl_previous hp hX hk hs nu
        have noEpi : d.site ≠ .epilogue := fun e => by have := tbl.1.2; simp [epiExit5, e] at this
        have early : d.i < ent.limit ∨ ent.limit = 0 := by
          by_cases e0 : d.i = 0
          · by_cases l0 : ent.limit = 0
            · exact .inr l0
            · exact .inl (by omega)
          · exact .inl (inv.loop noEpi (fun e => e0 (inv.init (.inl e)))
              (fun e => e0 (inv.init (.inr e))) fun j e => e0 (inv.pre j e).1)
        refine ⟨?_, noEpi, fun sh => ?_, ?_, pv⟩
        · show n .shfl + n .elect = softCount _ d.i d.site
          unfold softCount
          rw [a, b]
          simp only [Softmax.shflCount]
          omega
        · obtain ⟨h1, h2, h3, h4⟩ := shuf_loop _ sh
          rw [← lim]
          exact inv.loop h4 h1 h2 h3
        · rw [← lim]
          exact early
      · have a1 := shfl_epilogue hp hX hk hs nu
        have a2 := (shfl_epi hp hX hk hs nu).1
        have a3 := (shfl_epi hp hX hk hs nu).2.2
        have b := elect_epi hp hX hk hs nu
        have lim := reached_both hp hX hg hk hs
        have live := (tc_inv hp hX hf hg hk hs nu).2
        have sk : (epiEntry ent (g % L.block)).skip = decide (ent.limit = 0) := lim.1.2
        refine ⟨?_, fun sh => ?_, fun nw nh nz => ?_⟩
        · show _ ≤ n .shfl + n .elect
          unfold epiBase
          rw [← lim.1.1]
          omega
        · have lv : (epiEntry ent (g % L.block)).skip = false := live (.inl sh)
          rw [sk] at lv
          have nz : ent.limit ≠ 0 := by simpa using lv
          refine ⟨?_, by rw [← lim.1.1]; exact nz⟩
          show n .shfl + n .elect = epiBase _ _
          unfold epiBase
          rw [← lim.1.1]
          have := a2 (.inr sh)
          omega
        · have past : Epilogue.pastShfl d.site = true := by
            cases h : d.site <;> simp_all [Epilogue.pastShfl]
          have lv : (epiEntry ent (g % L.block)).skip = false := by
            rw [sk]; simpa using fun h => nz (by rw [← lim.1.1]; exact h)
          have := a3 past lv
          show epiBase _ _ + 1 ≤ n .shfl + n .elect
          unfold epiBase
          rw [← lim.1.1]
          omega
  · exact no_stub hp hX hk hs

end PTX.Kernels.InklingRelDecode.Proof

end
end
