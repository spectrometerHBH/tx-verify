-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Spec

@[expose] public section

/-! # Pure-PCC v5.3 state-free contracts for `TmlFa4Fwd`

State-free, PC-free, register-free, AST-free, Cert-free shared contract definitions and role
enumerations between the thread refinement layer and upper layers (`Protocol/`, `Progress/`,
`Top/`). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof
open PTX

namespace Startup

/-- The roles the dispatch reaches. `none`: the return, for a warp index outside `0 … 15`. -/
inductive Entry where
  | loader | mma | epilogue | softmax | correction | none
  deriving DecidableEq

/-- The startup event sites. -/
inductive Site where
  | sh (j : Fin 3)
  | elect (j : Fin 16)
  | init (n : Fin 34)
  | fence
  | bar
  | enter (r : Entry)
  deriving DecidableEq

end Startup

/-- The roles of the glue: the migrated ones, and the stub of every entry. -/
inductive Role where
  | epilogue
  | mma
  | correction
  /-- The loader warps: warp 15 for `true`, warp 14 for `false` (`Loader.wOf`). -/
  | loader (b : Bool)
  | stub (r : Startup.Entry)
  /-- The softmax warps (0 to 7), on the data machine (`SmWarp.codeT`). -/
  | softmax
  deriving DecidableEq

namespace Epilogue

/-- The four scans of the scheduler: the first round and the loop rounds of each pass. -/
inductive Scan where
  | first | loop | second | loop2
  deriving DecidableEq

inductive Site where
  | start
  | word (k : Scan)
  | down (k : Scan)
  | up (k : Scan) (j : Fin 5)
  | total (k : Scan)
  | vote (late : Bool)
  | pre (late : Bool)
  | tiles (late : Bool)
  | q0 | q1
  | ready (st : Fin 2)
  | store (st : Fin 2) (b : Fin 4)
  | commit (st : Fin 2)
  | drain (st : Fin 2)
  | free (st : Fin 2)
  /-- The return, after the first pass (no tile) or the second. -/
  | exit (late : Bool)
  deriving DecidableEq

end Epilogue

namespace Correction

inductive Site where
  | setmax | bar1
  /-- The two statistics-slot arrivals of the start. -/
  | arr (k : Fin 2)
  | word (k : Epilogue.Scan)
  | down (k : Epilogue.Scan)
  | up (k : Epilogue.Scan) (j : Fin 5)
  | total (k : Epilogue.Scan)
  | vote (late : Bool)
  | pre (late : Bool)
  | tiles (late : Bool)
  | q0 | q1 | uk
  /-- The two named barriers with the softmax warp before the rescale rounds, and the arrival
  between them. -/
  | nb (k : Fin 2)
  | free
  /-- A rescale round's stage `st`: the named barrier, the scale, the ballot. -/
  | rbar (st : Fin 2)
  | rscale (st : Fin 2)
  | rvote (st : Fin 2)
  /-- Chunk `c` of a stage: its load (sub-step 0), its implicit wait (sub-step 1), its store. -/
  | rld (st : Fin 2) (c : Fin 8)
  | rldw (st : Fin 2) (c : Fin 8)
  | rst (st : Fin 2) (c : Fin 8)
  /-- The stage's store wait and its two arrivals. -/
  | rwait (st : Fin 2)
  | rarr (st : Fin 2) (k : Fin 2)
  /-- The final stage: the first arrival, then per stage the named barrier, the row sum and
  maximum, the arrival, the two polls. -/
  | farr0
  | fbar (st : Fin 2)
  | fsum (st : Fin 2)
  | fmax (st : Fin 2)
  | farr (st : Fin 2)
  | fw (st : Fin 2) (k : Fin 2)
  /-- Chunk `j` of the final stage: its load, its wait, its two four-word stores. -/
  | fld (st : Fin 2) (j : Fin 16)
  | fwl (st : Fin 2) (j : Fin 16)
  | fst (st : Fin 2) (j : Fin 16) (h : Fin 2)
  | fence (st : Fin 2)
  | fdone (st : Fin 2) (k : Fin 2)
  /-- The two LSE stores. -/
  | lse (h : Fin 2)
  /-- The end, after the first pass (no tile, `late = false`) or the second. -/
  | wend (late : Bool) | barEnd (late : Bool) | exit (late : Bool)
  deriving DecidableEq

/-- The event classes of the correction ledger. -/
inductive Cnt where
  /-- mbarrier arrivals at the barrier at shared offset `o`. -/
  | arrive (o : Nat)
  /-- Successful polls of the barrier at shared offset `o`. -/
  | acquire (o : Nat)
  /-- Arrivals at CTA barrier 2 (`bar.sync`, `bar.arrive`). -/
  | bar2
  /-- Arrivals at the lane's named barrier `k` with its softmax warp (`%r565`, `%r566`). -/
  | nb (k : Fin 2)
  /-- Stores, one per element. -/
  | st
  deriving DecidableEq

end Correction

namespace Softmax

/-- The three kinds of rounds. -/
inductive Rd where
  | first | bias | plain
  deriving DecidableEq

inductive Site where
  | setmax | bar1
  | word (k : Epilogue.Scan)
  | down (k : Epilogue.Scan)
  | up (k : Epilogue.Scan) (j : Fin 5)
  | total (k : Epilogue.Scan)
  | vote (late : Bool)
  | pre (late : Bool)
  | tiles (late : Bool)
  | q0 | q1 | uk
  /-- The first round's extra poll. -/
  | wq
  /-- The poll for the scores of a round. -/
  | ws (r : Rd)
  /-- The score loads of a round, and the implicit waits of a plain round's loads. -/
  | sld (r : Rd) (c : Fin 4)
  | sldw (c : Fin 4)
  /-- The bias poll, the bias loads, the fence, the named barrier and the arrival of a round
  with bias (`b = false` the first round, `b = true` a later one). -/
  | wb (b : Bool)
  | bld (b : Bool) (c : Fin 16)
  | fence (b : Bool)
  | bsync (b : Bool)
  | barr (b : Bool)
  /-- The statistics store of a later round (`pl = false` with bias, `true` plain). -/
  | stat (pl : Bool)
  /-- The arrival at the correction warps' named barrier. -/
  | narr (r : Rd)
  /-- The P stores, the store waits, the arrival between them, the warp barrier, the
  election, the elected lane's arrival and the closing poll. -/
  | pst (r : Rd) (q : Fin 4)
  | pwst (r : Rd) (k : Fin 2)
  | parr (r : Rd)
  | pws (r : Rd)
  | pel (r : Rd)
  | parr2 (r : Rd)
  | pwend (r : Rd)
  /-- The row sum and maximum stores and the final named-barrier arrival. -/
  | fin (k : Fin 2)
  | finarr
  /-- The end, after the first pass (no tile, `late = false`) or the second. -/
  | wend (late : Bool) | barEnd (late : Bool) | exit (late : Bool)
  deriving DecidableEq

/-- The event classes of the softmax ledger. -/
inductive Cnt where
  /-- mbarrier arrivals at the stage's barrier at offset `o`. -/
  | arrive (o : Nat)
  /-- Successful polls of the stage's barrier at offset `o`. -/
  | acquire (o : Nat)
  /-- Arrivals at barrier 2, at the warp group's named barrier with the correction warps, and
  at the stage's named barrier. -/
  | bar2 | nb | sb
  /-- Tensor Memory loads and stores. -/
  | tcld | tcst
  /-- Stores (one per element; the role stores to shared memory only, and its shape table states
  the stores without their addresses). -/
  | sst
  /-- Shuffles and ballots. -/
  | shfl | vote
  /-- Elections at program counter `pc` that the lane wins. -/
  | won (pc : Nat)
  deriving DecidableEq

end Softmax

namespace Loader

/-- The period of a block: the first block, the warm rounds with Bias loads, the rest. -/
inductive Per where
  | prime | warm | steady
  deriving DecidableEq

inductive Site where
  | setmax
  | word (k : Epilogue.Scan)
  | down (k : Epilogue.Scan)
  | up (k : Epilogue.Scan) (j : Fin 5)
  | total (k : Epilogue.Scan)
  | vote (late : Bool)
  | pre (late : Bool)
  | tiles (late : Bool)
  | q0 | q1 | uk
  /-- Round `it` of a period's page-table loop: the page index, the page store, the row store. -/
  | pgLd (per : Per) (it : Fin 2)
  | pgSt (per : Per) (it : Fin 2)
  | rwSt (per : Per) (it : Fin 2)
  /-- The wait for an empty slot before half `v` of a period's block. -/
  | slot (per : Per) (v : Bool)
  /-- Round `it` of the pointer loop: the page and row loads, the address store. -/
  | ptP (per : Per) (v : Bool) (it : Fin 2)
  | ptR (per : Per) (v : Bool) (it : Fin 2)
  | ptS (per : Per) (v : Bool) (it : Fin 2)
  /-- The packet: the address load of half `h` of the rows, per row `i` the two shuffles and
  the two copies, the commit and the arrival. -/
  | lw (per : Per) (v : Bool) (h : Fin 2)
  | xl (per : Per) (v : Bool) (i : Fin 16)
  | xh (per : Per) (v : Bool) (i : Fin 16)
  | cp (per : Per) (v : Bool) (i : Fin 16) (c : Fin 2)
  | commit (per : Per) (v : Bool)
  | arrive (per : Per) (v : Bool)
  /-- TMA group `t` of warp 14: the wait, the three elections, the arrival, the two copies. -/
  | tw (t : Fin 7)
  | te (t : Fin 7) (e : Fin 3)
  | ta (t : Fin 7)
  | tc (t : Fin 7) (c : Fin 2)
  /-- The drain: the three slot waits, warp 14's Q wait, election and arrival, the return. -/
  | dw (k : Fin 3)
  | dq | de | da
  | exit
  deriving DecidableEq

/-- What an edge counts. -/
inductive Tag where
  | none
  /-- A local store at an offset. -/
  | lst (o : Nat)
  /-- A successful poll of the empty barrier of the ring slot of the packet after `c + δ`
  commits. -/
  | acqRing (δ : Nat)
  /-- A successful poll of the barrier at an offset. -/
  | acq (o : Nat)
  | copy
  | commit
  /-- The copy arrival on the full barrier of the last committed packet's slot. -/
  | pub
  /-- A won election at a program counter. -/
  | won (pc : Nat)
  /-- An expect-tx arrival on the barrier at an offset. -/
  | arr (o : Nat)
  deriving DecidableEq

/-- The classes of loader sites. -/
inductive LC where
  | early | p1 | req | blk | p2 | drain
  deriving DecidableEq

/-- The ring classes of loader sites. -/
inductive RingCls where
  | first | primeK | primeV | tma0 (z : Bool) | warm (f : Bool) | later | drain
  deriving DecidableEq

end Loader

namespace Mma

/-- The sites of the MMA warp's machine. -/
inductive Site where
  | bar1 | ldAlloc | bcast
  | word (k : Epilogue.Scan)
  | down (k : Epilogue.Scan)
  | up (k : Epilogue.Scan) (j : Fin 5)
  | total (k : Epilogue.Scan)
  | vote (late : Bool)
  | pre (late : Bool)
  | tiles (late : Bool)
  | q0 | q1 | uk
  /-- The polls outside the PV blocks. -/
  | wt (k : Fin 10)
  /-- The broadcasts of the pipeline. -/
  | sh (k : Fin 14)
  /-- The election before QK block `b`, and its MMAs. -/
  | eq (b : Fin 4)
  | qk (b : Fin 4) (j : Fin 8)
  /-- The election before PV block `b`, its MMAs, and its poll before MMA 6 on the elected
  (`ld`) or another lane. -/
  | ep (b : Fin 4)
  | pv (b : Fin 4) (j : Fin 8)
  | mw (b : Fin 4) (ld : Bool)
  /-- The election before commit `c`, and the commit. -/
  | ce (c : Fin 12)
  | cm (c : Fin 12)
  /-- The end, after the first pass (no tile, `late = false`) or the second. -/
  | relinq (late : Bool) | bar2 (late : Bool) | dealloc (late : Bool) | exit (late : Bool)
  deriving DecidableEq

end Mma

end PTX.Kernels.TmlFa4Fwd.Proof
