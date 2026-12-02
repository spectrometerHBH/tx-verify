-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.Correction
import Kernels.TmlFa4Fwd.Assumptions.Transparency
import Kernels.TmlFa4Fwd.Proof.Cert.Shard6
import Kernels.TmlFa4Fwd.Proof.Cert.Regs
import Lemmas.Hw.Register.RegisterFrame
import Lemmas.V5.Cert.ShardLookup
import Lemmas.V5.SiteStep.Sync
import Lemmas.V5.SiteStep.Mem
import Lemmas.V5.SiteStep.Tc
import Lemmas.V5.SiteStep.Tma
import Lemmas.V5.Step.Combinators
import Lemmas.V5.Step.OutRun
import Tactics.PccClose
import Mathlib.Tactic.FinCases
import Kernels.TmlFa4Fwd.Proof.Ref.CorrectionControlV5Base
import Kernels.TmlFa4Fwd.Proof.Ref.CorrectionControlV50
import Kernels.TmlFa4Fwd.Proof.Ref.CorrectionControlV51
import Kernels.TmlFa4Fwd.Proof.Ref.CorrectionControlV52

public section

namespace PTX.Kernels.TmlFa4Fwd.Proof.Correction.Control
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Arith PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.Correction
open Cert Cert.Shard6
noncomputable section
set_option maxRecDepth 4096
/-- The events of the refinement have their prescribed shapes. -/
theorem shape {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) {d : Control.D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : Control.AtD p L g d t)
    (hinv : (Control.code p L g).inv d)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hub : ∀ f, e.kind ≠ .ub f) :
    Control.Ev p L g d e :=
  shapeProof hp hat hinv hc hf hub

/-- **The shape of a fired event without the no-UB premise**, at every site but `.rvote`. -/
theorem shape_noUb {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) {d : Control.D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : Control.AtD p L g d t)
    (hinv : (Control.code p L g).inv d)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hs : ∀ st, d.site ≠ .rvote st) :
    Control.Ev p L g d e :=
  shape_noUbProof hp hat hinv hc hf hs

/-- **A rescale ballot fires no undefined behaviour** when its predicate register holds a
predicate. -/
theorem rvote_noUb {L : Launch} {g pc dst q : Nat} {t : TState} {e : Event} {o : Option TState}
    (hb32 : L.block % 32 = 0) {b : Bool} (hq : t.regs q = some (.pred b))
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.warp ⟨.vote .ballot false, some (.int .b 32), [some dst], [.reg q],
        some (.imm (-1))⟩)) e o) :
    ∀ f, e.kind ≠ .ub f :=
  rvote_noUbProof hb32 hq hf

/-! ## 6. Top-level `Control.stepAt` -/

public theorem stepAtL {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (hg : g < L.threads) (d : Control.D) :
    StepAtL (Control.code p L g) d := by
  rcases d with ⟨site, v, k⟩
  cases site with
  | setmax => exact stepAt_setmax hp v k
  | bar1 => exact stepAt_bar1 hp v k
  | arr j => exact stepAt_arr hp j v k
  | word sc => exact stepAt_word hp sc v k
  | down sc => exact stepAt_down hp sc v k
  | up sc j => exact stepAt_up hp sc j v k
  | total sc => exact stepAt_total hp hg sc v k
  | vote late => exact stepAt_vote hp late v k
  | pre late => exact stepAt_pre hp late v k
  | tiles late => exact stepAt_tiles hp late v k
  | q0 => exact stepAt_q0 hp v k
  | q1 => exact stepAt_q1 hp v k
  | uk => exact stepAt_uk hp v k
  | nb i => exact stepAt_nb hp i v k
  | free => exact stepAt_free hp v k
  | rbar st => exact stepAt_rbar hp st v k
  | rscale st => exact stepAt_rscale hp st v k
  | rvote st => exact stepAt_rvote hp st v k
  | rld st c => exact stepAt_rld hp st c v k
  | rldw st c => exact stepAt_rldw hp st c v k
  | rst st c => exact stepAt_rst hp st c v k
  | rwait st => exact stepAt_rwait hp st v k
  | rarr st w => exact stepAt_rarr hp st w v k
  | farr0 => exact stepAt_farr0 hp v k
  | fbar st => exact stepAt_fbar hp st v k
  | fsum st => exact stepAt_fsum hp st v k
  | fmax st => exact stepAt_fmax hp st v k
  | farr st => exact stepAt_farr hp st v k
  | fw st w => exact stepAt_fw hp st w v k
  | fld st j => exact stepAt_fld hp st j v k
  | fwl st j => exact stepAt_fwl hp st j v k
  | fst st j h => exact stepAt_fst hp st j h v k
  | fence st => exact stepAt_fence hp st v k
  | fdone st w => exact stepAt_fdone hp st w v k
  | lse i => exact stepAt_lse hp i v k
  | wend late => exact stepAt_wend hp late v k
  | barEnd late => exact stepAt_barEnd hp late v k
  | exit late => exact stepAt_exit late v k

/-- Every correction control site obeys its step obligation. -/
public theorem stepAt {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (hg : g < L.threads) (d : Control.D) :
    (Control.code p L g).StepAt d :=
  (stepAtL hp hg d).stepAt

end
end PTX.Kernels.TmlFa4Fwd.Proof.Correction.Control
