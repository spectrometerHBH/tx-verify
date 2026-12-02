-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.Loader
import Kernels.TmlFa4Fwd.Assumptions.Transparency
import Kernels.TmlFa4Fwd.Proof.Cert.Shard0
import Kernels.TmlFa4Fwd.Proof.Cert.Shard1
import Kernels.TmlFa4Fwd.Proof.Cert.Shard6
import Kernels.TmlFa4Fwd.Proof.Cert.Regs
import Lemmas.V5.Cert.ShardLookup
import Lemmas.V5.Domain.LocalMem
import Lemmas.V5.SiteStep.Sync
import Lemmas.V5.SiteStep.Tma
import Lemmas.V5.SiteStep.Mem
import Lemmas.V5.Step.Combinators
import Tactics.PccClose
import Mathlib.Tactic.FinCases
import Kernels.TmlFa4Fwd.Proof.Ref.LoaderV5Base
import Kernels.TmlFa4Fwd.Proof.Ref.LoaderV50
import Kernels.TmlFa4Fwd.Proof.Ref.LoaderV51
import Kernels.TmlFa4Fwd.Proof.Ref.LoaderV52
import Kernels.TmlFa4Fwd.Proof.Ref.LoaderV53

public section

namespace PTX.Kernels.TmlFa4Fwd.Proof.Loader
open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain PTX.V5.Cert PTX.V5.Arith PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.Epilogue (Scan)
open Cert
noncomputable section
set_option maxRecDepth 4096
/-- The events of the refinement have their prescribed shapes. -/
public theorem shape {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m) :
    ∀ {d : D} {t : TState} {ins : Instr} {e : Event} {o : Option TState},
      (code p L g w).inv d → AtD p L g w d t →
      kernel.code[d.site.pc]? = some ins →
      Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o →
      Ev p L g w d e :=
  shapeProof hp

/-! #### Site-family dispatchers -/

private theorem stepAt_te {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {tg : Fin 7} {e : Fin 3} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.te tg e, v, k⟩ := by
  fin_cases tg <;> fin_cases e
  · exact sT_te00
  · exact sT_te01
  · exact sT_te02
  · exact sT_te10
  · exact sT_te11
  · exact sT_te12
  · exact sT_te20
  · exact sT_te21
  · exact sT_te22
  · exact sT_te30
  · exact sT_te31
  · exact sT_te32
  · exact sT_te40
  · exact sT_te41
  · exact sT_te42
  · exact sT_te50
  · exact sT_te51
  · exact sT_te52
  · exact sT_te60
  · exact sT_te61
  · exact sT_te62 hp

private theorem stepAt_ta {p : Params} {L : Launch} {g w : Nat} {tg : Fin 7} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.ta tg, v, k⟩ := by
  fin_cases tg
  · exact sT_ta0
  · exact sT_ta1
  · exact sT_ta2
  · exact sT_ta3
  · exact sT_ta4
  · exact sT_ta5
  · exact sT_ta6

private theorem stepAt_tc {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {tg : Fin 7} {c : Fin 2} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.tc tg c, v, k⟩ := by
  fin_cases tg <;> fin_cases c
  · exact sT_tc00
  · exact sT_tc01
  · exact sT_tc10
  · exact sT_tc11
  · exact sT_tc20
  · exact sT_tc21
  · exact sT_tc30
  · exact sT_tc31
  · exact sT_tc40
  · exact sT_tc41
  · exact sT_tc50
  · exact sT_tc51
  · exact sT_tc60
  · exact sT_tc61 hp

private theorem stepAt_dw {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {kk : Fin 3} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.dw kk, v, k⟩ := by
  fin_cases kk
  · exact sT_dw0 hp
  · exact sT_dw1 hp
  · exact sT_dw2 hp

private theorem stepAt_dq {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m) {v : V}
    {k : Fin 2} : SAt (code p L g w) ⟨.dq, v, k⟩ := sT_dq hp

private theorem stepAt_de {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.de, v, k⟩ := sT_de

private theorem stepAt_da {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.da, v, k⟩ := sT_da

/-! ### 7.9 Top-level `stepAt` -/

/-- The strict step obligations of every site of `Ref/Loader.lean`. -/
private theorem stepAtS {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    (hg : g < L.threads) (d : D) : SAt (code p L g w) d := by
  rcases d with ⟨s, v, k⟩
  cases s with
  | setmax => exact stepAt_setmax
  | word sc => exact stepAt_word
  | down sc => exact stepAt_down hp
  | up sc j => exact stepAt_up hp
  | total sc => exact stepAt_total hp hg
  | vote l => exact stepAt_vote hp
  | pre l => exact stepAt_pre hp
  | tiles l => exact stepAt_tiles hp
  | q0 => exact stepAt_q0
  | q1 => exact stepAt_q1
  | uk => exact stepAt_uk
  | pgLd per it => exact stepAt_pgLd
  | pgSt per it => exact stepAt_pgSt
  | rwSt per it => exact stepAt_rwSt
  | slot per half => exact stepAt_slot hp
  | ptP per half it => exact stepAt_ptP hp
  | ptR per half it => exact stepAt_ptR hp
  | ptS per half it => exact stepAt_ptS
  | lw per half h => exact stepAt_lw hp
  | xl per half i => exact stepAt_xl hp
  | xh per half i => exact stepAt_xh hp
  | cp per half i c => exact stepAt_cp
  | commit per half => exact stepAt_commit
  | arrive per half => exact stepAt_arrive hp
  | tw tg => exact stepAt_tw hp
  | te tg e => exact stepAt_te hp
  | ta tg => exact stepAt_ta
  | tc tg c => exact stepAt_tc hp
  | dw kk => exact stepAt_dw hp
  | dq => exact stepAt_dq hp
  | de => exact stepAt_de
  | da => exact stepAt_da
  | exit => exact stepAt_exit_site

/-- **Per-site soundness of the loader machine** (every site of `Ref/Loader.lean`). -/
public theorem stepAt {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    (hg : g < L.threads) (d : D) : (code p L g w).StepAt d :=
  (stepAtS hp hg d).stepAt

/-- **The loader's steps are strict.** -/
public theorem stepFor {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    (hg : g < L.threads) (d : D) (e : Event) : (code p L g w).StepFor d e :=
  (stepAtS hp hg d).stepFor e

end
end PTX.Kernels.TmlFa4Fwd.Proof.Loader
