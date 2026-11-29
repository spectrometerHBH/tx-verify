-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Softmax.Open
import Kernels.TmlFa4Fwd.Proof.Cert.Code6
import Kernels.TmlFa4Fwd.Proof.Cert.Code10
import Kernels.TmlFa4Fwd.Proof.Softmax.Align
import Kernels.TmlFa4Fwd.Proof.Softmax.Safe
import Lemmas.Flow.UbFree

public section

/-! # The bias loads without undefined behaviour

Every element of every bias load (`ld.shared.v4.b32`) reads a 16-aligned shared address: the
table's `bAddr0` or `bAddr` word (`lo_bAddr0`, `lo_bAddr`) plus an offset of 0 or 16384. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.Flow

noncomputable section
set_option maxRecDepth 100000

variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}

private theorem safe_bld_f0 (hp : Pre p L m) (c : Fin 4) (k : Fin 4) (v : V) (acc : List Value) :
    (code p L g).ShapeAt NoUb ⟨.bld false ⟨c.val, by omega⟩, v, k, acc⟩ := by
  fin_cases c <;> safe_lds

private theorem safe_bld_f1 (hp : Pre p L m) (c : Fin 4) (k : Fin 4) (v : V) (acc : List Value) :
    (code p L g).ShapeAt NoUb ⟨.bld false ⟨4 + c.val, by omega⟩, v, k, acc⟩ := by
  fin_cases c <;> safe_lds

private theorem safe_bld_f2 (hp : Pre p L m) (c : Fin 4) (k : Fin 4) (v : V) (acc : List Value) :
    (code p L g).ShapeAt NoUb ⟨.bld false ⟨8 + c.val, by omega⟩, v, k, acc⟩ := by
  fin_cases c <;> safe_lds

private theorem safe_bld_f3 (hp : Pre p L m) (c : Fin 4) (k : Fin 4) (v : V) (acc : List Value) :
    (code p L g).ShapeAt NoUb ⟨.bld false ⟨12 + c.val, by omega⟩, v, k, acc⟩ := by
  fin_cases c <;> safe_lds

private theorem safe_bld_t0 (hp : Pre p L m) (c : Fin 4) (k : Fin 4) (v : V) (acc : List Value) :
    (code p L g).ShapeAt NoUb ⟨.bld true ⟨c.val, by omega⟩, v, k, acc⟩ := by
  fin_cases c <;> safe_lds

private theorem safe_bld_t1 (hp : Pre p L m) (c : Fin 4) (k : Fin 4) (v : V) (acc : List Value) :
    (code p L g).ShapeAt NoUb ⟨.bld true ⟨4 + c.val, by omega⟩, v, k, acc⟩ := by
  fin_cases c <;> safe_lds

private theorem safe_bld_t2 (hp : Pre p L m) (c : Fin 4) (k : Fin 4) (v : V) (acc : List Value) :
    (code p L g).ShapeAt NoUb ⟨.bld true ⟨8 + c.val, by omega⟩, v, k, acc⟩ := by
  fin_cases c <;> safe_lds

private theorem safe_bld_t3 (hp : Pre p L m) (c : Fin 4) (k : Fin 4) (v : V) (acc : List Value) :
    (code p L g).ShapeAt NoUb ⟨.bld true ⟨12 + c.val, by omega⟩, v, k, acc⟩ := by
  fin_cases c <;> safe_lds

theorem safe_bld (hp : Pre p L m) (b : Bool) (c : Fin 16) (k : Fin 4) (v : V) (acc : List Value) :
    (code p L g).ShapeAt NoUb ⟨.bld b c, v, k, acc⟩ := by
  cases b <;> fin_cases c
  · exact safe_bld_f0 hp 0 k v acc
  · exact safe_bld_f0 hp 1 k v acc
  · exact safe_bld_f0 hp 2 k v acc
  · exact safe_bld_f0 hp 3 k v acc
  · exact safe_bld_f1 hp 0 k v acc
  · exact safe_bld_f1 hp 1 k v acc
  · exact safe_bld_f1 hp 2 k v acc
  · exact safe_bld_f1 hp 3 k v acc
  · exact safe_bld_f2 hp 0 k v acc
  · exact safe_bld_f2 hp 1 k v acc
  · exact safe_bld_f2 hp 2 k v acc
  · exact safe_bld_f2 hp 3 k v acc
  · exact safe_bld_f3 hp 0 k v acc
  · exact safe_bld_f3 hp 1 k v acc
  · exact safe_bld_f3 hp 2 k v acc
  · exact safe_bld_f3 hp 3 k v acc
  · exact safe_bld_t0 hp 0 k v acc
  · exact safe_bld_t0 hp 1 k v acc
  · exact safe_bld_t0 hp 2 k v acc
  · exact safe_bld_t0 hp 3 k v acc
  · exact safe_bld_t1 hp 0 k v acc
  · exact safe_bld_t1 hp 1 k v acc
  · exact safe_bld_t1 hp 2 k v acc
  · exact safe_bld_t1 hp 3 k v acc
  · exact safe_bld_t2 hp 0 k v acc
  · exact safe_bld_t2 hp 1 k v acc
  · exact safe_bld_t2 hp 2 k v acc
  · exact safe_bld_t2 hp 3 k v acc
  · exact safe_bld_t3 hp 0 k v acc
  · exact safe_bld_t3 hp 1 k v acc
  · exact safe_bld_t3 hp 2 k v acc
  · exact safe_bld_t3 hp 3 k v acc

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax
