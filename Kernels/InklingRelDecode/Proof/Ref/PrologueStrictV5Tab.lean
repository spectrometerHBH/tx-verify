-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Cert.TypedRun
public import Lemmas.Hw.Register.EventRegFrame
import Lemmas.Hw.Cluster.Unit
public import Kernels.InklingRelDecode.Proof.Ref.PrologueKit

/-! ## Ref.PrologueStrictV5Tab -/

section

public section

/-! # The register tags of the prologue by program counter (pure V5)

`tab pc` lists the registers the local instructions of the prologue read from `pc` on, with the
type tags (`V5.Cert.VTag`) they hold there: the launch words the startup hands over, the words
the prologue computes and loads, the predicates of its guards and the query halves. The table is
given by intervals of program counters (`ivs`). `okAt pc` checks one instruction against the
table: a local instruction reads typed operands (`absStepOp`, `absStepOpExt`, or the pack of two
two-byte halves `packStep`) and its typed result entails the next position's tags; a branch and
a skipped guarded event keep them. The local instructions at the `partialPc` positions (the
signed divisions and the parameter loads, whose success depends on values) are checked only for
the type of their result (`exactStep`). `ok_all`: every position from 27 to 573 checks. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.PrologueStrict
open PTX PTX.V5.Cert PTX.EventFrame

/-- A tag of a register on positions `[lo, hi)`. -/
abbrev Ent := Nat × VTag × Nat × Nat

/-- A predicate. -/
@[expose] def p (r lo hi : Nat) : Ent := (r, .pred, lo, hi)
/-- A 16-bit word. -/
@[expose] def h (r lo hi : Nat) : Ent := (r, .bits 16, lo, hi)
/-- A 32-bit word. -/
@[expose] def w (r lo hi : Nat) : Ent := (r, .bits 32, lo, hi)
/-- A 64-bit word. -/
@[expose] def x (r lo hi : Nat) : Ent := (r, .bits 64, lo, hi)
/-- A two-byte datum (a query half). -/
@[expose] def q (r lo hi : Nat) : Ent := (r, .dat 2, lo, hi)

/-- The tagged registers of the prologue, by intervals of positions. -/
@[expose] def ivs : List Ent := [
  (x 2022 27 33), (x 2055 33 36), (w 611 38 39), (x 2021 27 40), (x 2058 32 40), (w 625 44 45),
  (w 626 45 46), (w 627 47 48), (w 482 43 49), (w 628 48 49), (w 629 49 50), (w 612 42 51),
  (w 631 52 53), (w 630 51 54), (w 632 53 54), (w 633 54 56), (w 635 57 58), (w 634 55 59),
  (w 637 59 60), (w 486 60 61), (w 640 65 66), (w 638 63 67), (w 639 64 71), (h 184 69 74),
  (h 183 68 76), (w 481 39 83), (p 38 70 84), (p 39 83 84), (w 644 79 85), (w 643 77 86),
  (w 642 75 87), (w 610 35 88), (w 641 73 88), (w 648 88 89), (w 647 87 90), (w 646 86 91),
  (w 526 27 92), (w 645 85 92), (x 2062 92 93), (x 2063 93 94), (x 2061 91 95), (x 2065 95 96),
  (x 2060 90 97), (x 2067 97 98), (x 2059 89 99), (x 2018 27 100), (x 2069 99 100),
  (h 186 72 102), (h 185 71 103), (h 190 102 103), (h 187 74 104), (h 192 104 105),
  (h 188 76 106), (h 194 106 107), (h 189 78 108), (h 182 67 109), (h 196 108 109),
  (h 197 109 110), (w 649 110 111), (h 195 107 112), (w 651 112 113), (h 193 105 114),
  (w 653 114 115), (h 191 103 116), (w 655 116 117), (w 650 111 118), (w 652 113 119),
  (w 654 115 120), (w 490 101 121), (w 656 117 121), (w 657 118 122), (w 658 119 123),
  (w 659 120 124), (w 660 121 125), (x 2064 94 126), (w 661 122 126), (x 2066 96 127),
  (w 662 123 127), (x 2068 98 128), (w 663 124 128), (x 2070 100 129), (w 664 125 129),
  (w 464 27 130), (p 41 131 132), (p 42 136 137), (p 43 140 141), (p 44 144 145), (p 45 148 149),
  (p 46 152 153), (p 47 156 157), (p 48 160 161), (p 49 164 165), (p 50 168 169), (p 51 172 173),
  (p 40 130 177), (p 52 176 177), (w 484 50 182), (w 636 58 182), (w 678 182 183),
  (w 679 183 184), (w 487 61 185), (w 680 184 185), (p 53 187 190), (w 528 27 191),
  (w 480 31 191), (x 2020 27 192), (w 691 191 192), (w 692 195 196), (w 530 27 199),
  (w 681 198 200), (w 531 27 201), (w 479 30 201), (w 488 62 205), (p 58 204 206),
  (w 693 203 207), (w 696 208 209), (w 695 207 210), (w 697 210 211), (p 60 214 215),
  (w 683 211 217), (x 2071 196 219), (w 687 221 222), (p 61 224 225), (p 62 229 230),
  (w 682 209 231), (p 63 233 234), (w 478 29 235), (w 711 235 236), (w 712 236 239),
  (w 713 239 240), (w 701 242 243), (p 68 246 247), (w 714 245 248), (w 717 249 250),
  (w 716 248 252), (w 719 252 253), (p 69 256 257), (w 703 253 259), (x 2073 240 261),
  (w 707 263 264), (p 70 266 267), (p 71 271 272), (w 718 250 273), (w 492 185 275),
  (p 72 275 276), (w 532 27 277), (w 1912 188 278), (w 733 277 278), (w 734 278 281),
  (x 1955 192 282), (w 735 281 282), (w 723 284 285), (p 77 288 289), (w 736 287 290),
  (w 739 291 292), (w 738 290 294), (w 495 201 295), (w 741 294 295), (p 78 298 299),
  (w 725 295 301), (x 2075 282 303), (w 529 27 306), (w 494 199 306), (w 729 305 306),
  (p 79 308 309), (p 59 205 314), (p 80 313 314), (w 740 292 315), (w 463 27 320),
  (w 489 66 322), (x 1951 126 323), (x 2077 323 338), (x 1952 127 339), (x 2093 339 354),
  (x 1953 128 355), (x 2109 355 370), (x 1954 129 371), (x 2205 322 371), (x 2125 371 386),
  (h 198 388 389), (h 200 390 391), (h 201 392 393), (h 202 394 395), (h 203 396 397),
  (h 204 398 399), (h 205 400 401), (h 206 402 403), (h 207 404 405), (h 208 406 407),
  (h 209 408 409), (h 210 410 411), (h 211 412 413), (h 212 414 415), (h 213 416 417),
  (h 214 418 419), (h 215 420 421), (h 216 422 423), (h 217 424 425), (h 218 426 427),
  (h 219 428 429), (h 220 430 431), (h 221 432 433), (h 222 434 435), (h 223 436 437),
  (h 224 438 439), (h 225 440 441), (h 226 442 443), (h 227 444 445), (h 228 446 447),
  (h 229 448 449), (h 230 450 451), (h 231 452 453), (h 232 454 455), (h 233 456 457),
  (h 234 458 459), (h 235 460 461), (h 236 462 463), (h 237 464 465), (h 238 466 467),
  (h 239 468 469), (h 240 470 471), (h 241 472 473), (h 242 474 475), (h 243 476 477),
  (h 244 478 479), (h 245 480 481), (h 246 482 483), (h 247 484 485), (h 248 486 487),
  (h 249 488 489), (h 250 490 491), (h 251 492 493), (h 252 494 495), (h 253 496 497),
  (h 254 498 499), (h 255 500 501), (h 256 502 503), (h 257 504 505), (h 258 506 507),
  (h 259 508 509), (h 260 510 511), (h 261 512 513), (h 199 387 514), (h 262 514 515),
  (w 786 516 517), (w 462 27 518), (w 788 518 519), (w 787 517 520), (w 789 519 520),
  (w 790 520 521), (q 198 389 523), (q 200 391 523), (q 201 393 524), (q 202 395 524),
  (q 203 397 525), (q 204 399 525), (q 205 401 526), (q 206 403 526), (q 207 405 529),
  (q 208 407 529), (q 209 409 530), (q 210 411 530), (q 211 413 531), (q 212 415 531),
  (q 213 417 532), (q 214 419 532), (q 215 421 535), (q 216 423 535), (q 217 425 536),
  (q 218 427 536), (q 219 429 537), (q 220 431 537), (q 221 433 538), (q 222 435 538),
  (q 223 437 541), (q 224 439 541), (q 225 441 542), (q 226 443 542), (q 227 445 543),
  (q 228 447 543), (q 229 449 544), (q 230 451 544), (q 231 453 547), (q 232 455 547),
  (q 233 457 548), (q 234 459 548), (q 235 461 549), (q 236 463 549), (q 237 465 550),
  (q 238 467 550), (q 239 469 553), (q 240 471 553), (q 241 473 554), (q 242 475 554),
  (q 243 477 555), (q 244 479 555), (q 245 481 556), (q 246 483 556), (q 247 485 559),
  (q 248 487 559), (q 249 489 560), (q 250 491 560), (q 251 493 561), (q 252 495 561),
  (q 253 497 562), (q 254 499 562), (w 791 521 564), (q 255 501 565), (q 256 503 565),
  (q 257 505 566), (q 258 507 566), (q 259 509 567), (q 260 511 567), (q 261 513 568),
  (q 262 515 568), (w 666 133 573)]

/-- **The tags of the registers at position `pc`.** -/
@[expose] def tab (pc : Nat) : List (Nat × VTag) :=
  ivs.filterMap fun e => if Nat.ble e.2.2.1 pc && Nat.blt pc e.2.2.2 then some (e.1, e.2.1)
    else none

/-- A register that holds a two-byte datum. -/
@[expose] def hasDat2 (env : List (Nat × VTag)) : Opnd → Bool
  | .reg r => (env.lookup r).any (·.sub (.dat 2))
  | _ => false

/-- The pack of two two-byte data into an untagged 32-bit register (its result stays untagged). -/
@[expose] def packStep (env : List (Nat × VTag)) : Op → Option (List (Nat × VTag) × List Nat)
  | .move m =>
    match m.kind, m.dsts, m.srcs with
    | .pack, [some d], [a, b] =>
      if m.rule == some .threadMove && m.ty.width == 32 && hasDat2 env a && hasDat2 env b &&
          (env.lookup d).isNone then some (env, [d])
      else none
    | _, _, _ => none
  | _ => none

/-- The typed transfer of a local instruction. -/
@[expose] def stepL (env : List (Nat × VTag)) (op : Op) : Option (List (Nat × VTag) × List Nat) :=
  match absStepOp env op with
  | some r => some r
  | none => match absStepOpExt env op with
    | some r => some r
    | none => packStep env op

/-- The positions whose local instruction is checked only for the type of its result: the
signed divisions (pcs 59 and 182) and the parameter loads (`exactPc`). -/
@[expose] def partialPc (pc : Nat) : Bool := pc == 59 || pc == 182 || Ref.Prologue.exactPc pc

/-- The result tag of the local instructions at the `partialPc` positions. -/
@[expose] def exactStep (env : List (Nat × VTag)) : Op → Option (List (Nat × VTag) × List Nat)
  | .int ⟨.div, .int .s 32, false, [some d], [_, _]⟩ => some ((d, .bits 32) :: env, [d])
  | .mem ⟨.load, some .param, .weak, none, .int .b w, 1, .same, false, false,
      ⟨none, none, none, none, none⟩, ⟨.param _ false, 0⟩, [some d], [], false⟩ =>
    if w == 32 || w == 64 then some ((d, .bits w) :: env, [d]) else none
  | _ => none

/-- The tags of the registers an event writes: a global load's word (a 16-bit load returns a bf16
query half), an election's leader and predicate, a shuffle's received word. -/
@[expose] def evTags : Op → List (Nat × VTag)
  | .mem a => match a.space, a.kind, a.dsts with
    | some .global, .load, [some d] =>
      [(d, if a.elem.width == 16 then .float .bf16 else .bits a.elem.width)]
    | _, _, _ => []
  | .warp wi => match wi.kind, wi.dsts with
    | .elect, [some d, some pr] => [(pr, .pred), (d, .bits 32)]
    | .shfl _, [some d] => [(d, .bits 32)]
    | _, _ => []
  | _ => []

/-- The tags after an event: its writes' tags, and the others' tags kept. -/
@[expose] def evAfter (env : List (Nat × VTag)) (op : Op) : List (Nat × VTag) :=
  evTags op ++ env.filter fun e => !(eventWrites op).contains e.1

/-- **One instruction checks against the table.** -/
@[expose] def okAt (pc : Nat) : Bool :=
  match kernel.code[pc]? with
  | none => false
  | some ins =>
    if ins.op.isLocal then
      Ref.Prologue.plainAt pc ins && checkGuard (tab pc) ins.guard &&
      match ins.op with
      | .bra tgt _ => Nat.ble 27 tgt && Nat.ble tgt 573 && envEntails (tab pc) (tab tgt) &&
          (ins.guard.isNone || (Nat.blt pc 573 && envEntails (tab pc) (tab (pc + 1))))
      | .brx .. => false
      | op => ins.guard.isNone && Nat.blt pc 573 &&
        match (if partialPc pc then exactStep (tab pc) op else stepL (tab pc) op) with
        | some (env', _) => envEntails env' (tab (pc + 1))
        | none => false
    else (ins.guard.isNone || (Nat.blt pc 573 && envEntails (tab pc) (tab (pc + 1)))) &&
      (pc == 573 || envEntails (evAfter (tab pc) ins.op) (tab (pc + 1)))

theorem ok_all : (List.range' 27 547).all okAt = true := by decide +kernel

end PTX.Kernels.InklingRelDecode.Proof.Ref.PrologueStrict

end
end
