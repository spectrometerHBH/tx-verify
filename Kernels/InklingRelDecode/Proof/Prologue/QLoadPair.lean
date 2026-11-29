-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Spec
public import Kernels.InklingRelDecode.Assumptions
public import Lemmas.Flow.PcStep
import Kernels.InklingRelDecode.Proof.Cert.Code0
import Kernels.InklingRelDecode.Proof.Cert.Code1
import Kernels.InklingRelDecode.Proof.Lib.Segments
public import Mathlib.Tactic.FinCases

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Prologue
open PTX PTX.Flow

@[expose] def qDst (i : Fin 64) : Nat := if i.val = 0 then 198 else 199 + i.val

@[expose] def qMove (i : Fin 64) : Instr :=
  ⟨none, .move ⟨.scalar, .int .u 16, [some (qDst i)], [.reg 199]⟩⟩

@[expose] def qLoad (i : Fin 64) : Instr :=
  ⟨some (81 + i.val / 16, false), .mem
    { kind := .load, space := some .global, sem := .weak, elem := .int .b 16,
      addr := ⟨.reg (2077 + i.val) 64, 0⟩, dsts := [some (qDst i)] }⟩

/-- Each query load is preceded by a local move into its destination. -/
theorem qLoadPair {L : Launch} {g : Nat} (i : Fin 64) :
    PcLocal kernel Assumptions.all L g (387 + 2 * i.val) (qMove i) ∧
      kernel.code[388 + 2 * i.val]? = some (qLoad i) := by
  fin_cases i
  · exact ⟨PcLocal.of_code Flow.code_387 rfl (Proof.segFree (by decide)), Flow.code_388⟩
  · exact ⟨PcLocal.of_code Flow.code_389 rfl (Proof.segFree (by decide)), Flow.code_390⟩
  · exact ⟨PcLocal.of_code Flow.code_391 rfl (Proof.segFree (by decide)), Flow.code_392⟩
  · exact ⟨PcLocal.of_code Flow.code_393 rfl (Proof.segFree (by decide)), Flow.code_394⟩
  · exact ⟨PcLocal.of_code Flow.code_395 rfl (Proof.segFree (by decide)), Flow.code_396⟩
  · exact ⟨PcLocal.of_code Flow.code_397 rfl (Proof.segFree (by decide)), Flow.code_398⟩
  · exact ⟨PcLocal.of_code Flow.code_399 rfl (Proof.segFree (by decide)), Flow.code_400⟩
  · exact ⟨PcLocal.of_code Flow.code_401 rfl (Proof.segFree (by decide)), Flow.code_402⟩
  · exact ⟨PcLocal.of_code Flow.code_403 rfl (Proof.segFree (by decide)), Flow.code_404⟩
  · exact ⟨PcLocal.of_code Flow.code_405 rfl (Proof.segFree (by decide)), Flow.code_406⟩
  · exact ⟨PcLocal.of_code Flow.code_407 rfl (Proof.segFree (by decide)), Flow.code_408⟩
  · exact ⟨PcLocal.of_code Flow.code_409 rfl (Proof.segFree (by decide)), Flow.code_410⟩
  · exact ⟨PcLocal.of_code Flow.code_411 rfl (Proof.segFree (by decide)), Flow.code_412⟩
  · exact ⟨PcLocal.of_code Flow.code_413 rfl (Proof.segFree (by decide)), Flow.code_414⟩
  · exact ⟨PcLocal.of_code Flow.code_415 rfl (Proof.segFree (by decide)), Flow.code_416⟩
  · exact ⟨PcLocal.of_code Flow.code_417 rfl (Proof.segFree (by decide)), Flow.code_418⟩
  · exact ⟨PcLocal.of_code Flow.code_419 rfl (Proof.segFree (by decide)), Flow.code_420⟩
  · exact ⟨PcLocal.of_code Flow.code_421 rfl (Proof.segFree (by decide)), Flow.code_422⟩
  · exact ⟨PcLocal.of_code Flow.code_423 rfl (Proof.segFree (by decide)), Flow.code_424⟩
  · exact ⟨PcLocal.of_code Flow.code_425 rfl (Proof.segFree (by decide)), Flow.code_426⟩
  · exact ⟨PcLocal.of_code Flow.code_427 rfl (Proof.segFree (by decide)), Flow.code_428⟩
  · exact ⟨PcLocal.of_code Flow.code_429 rfl (Proof.segFree (by decide)), Flow.code_430⟩
  · exact ⟨PcLocal.of_code Flow.code_431 rfl (Proof.segFree (by decide)), Flow.code_432⟩
  · exact ⟨PcLocal.of_code Flow.code_433 rfl (Proof.segFree (by decide)), Flow.code_434⟩
  · exact ⟨PcLocal.of_code Flow.code_435 rfl (Proof.segFree (by decide)), Flow.code_436⟩
  · exact ⟨PcLocal.of_code Flow.code_437 rfl (Proof.segFree (by decide)), Flow.code_438⟩
  · exact ⟨PcLocal.of_code Flow.code_439 rfl (Proof.segFree (by decide)), Flow.code_440⟩
  · exact ⟨PcLocal.of_code Flow.code_441 rfl (Proof.segFree (by decide)), Flow.code_442⟩
  · exact ⟨PcLocal.of_code Flow.code_443 rfl (Proof.segFree (by decide)), Flow.code_444⟩
  · exact ⟨PcLocal.of_code Flow.code_445 rfl (Proof.segFree (by decide)), Flow.code_446⟩
  · exact ⟨PcLocal.of_code Flow.code_447 rfl (Proof.segFree (by decide)), Flow.code_448⟩
  · exact ⟨PcLocal.of_code Flow.code_449 rfl (Proof.segFree (by decide)), Flow.code_450⟩
  · exact ⟨PcLocal.of_code Flow.code_451 rfl (Proof.segFree (by decide)), Flow.code_452⟩
  · exact ⟨PcLocal.of_code Flow.code_453 rfl (Proof.segFree (by decide)), Flow.code_454⟩
  · exact ⟨PcLocal.of_code Flow.code_455 rfl (Proof.segFree (by decide)), Flow.code_456⟩
  · exact ⟨PcLocal.of_code Flow.code_457 rfl (Proof.segFree (by decide)), Flow.code_458⟩
  · exact ⟨PcLocal.of_code Flow.code_459 rfl (Proof.segFree (by decide)), Flow.code_460⟩
  · exact ⟨PcLocal.of_code Flow.code_461 rfl (Proof.segFree (by decide)), Flow.code_462⟩
  · exact ⟨PcLocal.of_code Flow.code_463 rfl (Proof.segFree (by decide)), Flow.code_464⟩
  · exact ⟨PcLocal.of_code Flow.code_465 rfl (Proof.segFree (by decide)), Flow.code_466⟩
  · exact ⟨PcLocal.of_code Flow.code_467 rfl (Proof.segFree (by decide)), Flow.code_468⟩
  · exact ⟨PcLocal.of_code Flow.code_469 rfl (Proof.segFree (by decide)), Flow.code_470⟩
  · exact ⟨PcLocal.of_code Flow.code_471 rfl (Proof.segFree (by decide)), Flow.code_472⟩
  · exact ⟨PcLocal.of_code Flow.code_473 rfl (Proof.segFree (by decide)), Flow.code_474⟩
  · exact ⟨PcLocal.of_code Flow.code_475 rfl (Proof.segFree (by decide)), Flow.code_476⟩
  · exact ⟨PcLocal.of_code Flow.code_477 rfl (Proof.segFree (by decide)), Flow.code_478⟩
  · exact ⟨PcLocal.of_code Flow.code_479 rfl (Proof.segFree (by decide)), Flow.code_480⟩
  · exact ⟨PcLocal.of_code Flow.code_481 rfl (Proof.segFree (by decide)), Flow.code_482⟩
  · exact ⟨PcLocal.of_code Flow.code_483 rfl (Proof.segFree (by decide)), Flow.code_484⟩
  · exact ⟨PcLocal.of_code Flow.code_485 rfl (Proof.segFree (by decide)), Flow.code_486⟩
  · exact ⟨PcLocal.of_code Flow.code_487 rfl (Proof.segFree (by decide)), Flow.code_488⟩
  · exact ⟨PcLocal.of_code Flow.code_489 rfl (Proof.segFree (by decide)), Flow.code_490⟩
  · exact ⟨PcLocal.of_code Flow.code_491 rfl (Proof.segFree (by decide)), Flow.code_492⟩
  · exact ⟨PcLocal.of_code Flow.code_493 rfl (Proof.segFree (by decide)), Flow.code_494⟩
  · exact ⟨PcLocal.of_code Flow.code_495 rfl (Proof.segFree (by decide)), Flow.code_496⟩
  · exact ⟨PcLocal.of_code Flow.code_497 rfl (Proof.segFree (by decide)), Flow.code_498⟩
  · exact ⟨PcLocal.of_code Flow.code_499 rfl (Proof.segFree (by decide)), Flow.code_500⟩
  · exact ⟨PcLocal.of_code Flow.code_501 rfl (Proof.segFree (by decide)), Flow.code_502⟩
  · exact ⟨PcLocal.of_code Flow.code_503 rfl (Proof.segFree (by decide)), Flow.code_504⟩
  · exact ⟨PcLocal.of_code Flow.code_505 rfl (Proof.segFree (by decide)), Flow.code_506⟩
  · exact ⟨PcLocal.of_code Flow.code_507 rfl (Proof.segFree (by decide)), Flow.code_508⟩
  · exact ⟨PcLocal.of_code Flow.code_509 rfl (Proof.segFree (by decide)), Flow.code_510⟩
  · exact ⟨PcLocal.of_code Flow.code_511 rfl (Proof.segFree (by decide)), Flow.code_512⟩
  · exact ⟨PcLocal.of_code Flow.code_513 rfl (Proof.segFree (by decide)), Flow.code_514⟩

end PTX.Kernels.InklingRelDecode.Proof.Prologue
