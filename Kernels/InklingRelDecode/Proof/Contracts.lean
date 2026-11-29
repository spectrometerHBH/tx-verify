-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Spec

@[expose] public section

/-! # Pure-PCC v5.3 state-free contracts for `InklingRelDecode`

State-free, PC-free, register-free, AST-free, Cert-free shared contract definitions and role
site enumerations between the thread refinement layer and upper layers (`Protocol/`, `Top/`). -/

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX

namespace Iface

/-- **The form of the tensor loads**: every tensor load of the kernel copies a 64 by 64 box of
the K or V columns of a slab of a block that exists (`kvh`, `isV` and the half `hh` name the 64
columns, the slab's page and head fix the row), into the issuer's CTA. -/
def KvCopyForm (Q : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ {g k pc a sp}, X.get (g, k) = some ⟨pc, .tensorIssue a sp⟩ →
    ∃ r sl kvh isV hh dst bar, r < Q.b ∧ sl < 2 * Q.blocks r ∧ kvh < kvHeads ∧ isV ≤ 1 ∧
      hh ≤ 1 ∧ dst % 1024 = 0 ∧ sp = ⟨⟨1, mapKv Q.kvBase Q.slotStride Q.rows Q.kvClass,
        ![(BitVec.ofNat 32 (kvh * Q.headCols + 128 * isV + 64 * hh)).toInt,
          (BitVec.ofNat 32 (Q.page r sl * Q.pageRows + kvh * Q.headRows)).toInt],
        ⟨.shared, g / L.block, dst⟩, none⟩, bar, false, .one⟩

/-- Visits to ring slot `s` among `n` consecutive iterations starting at iteration `a`. -/
def ringVisits (a n : Nat) (s : Fin 3) : Nat := (a+n+2-s.val)/3 - (a+2-s.val)/3

theorem ringVisits_succ (a n : Nat) (s : Fin 3) :
    ringVisits a (n+1) s = ringVisits a n s + if (a+n)%3 = s.val then 1 else 0 := by
  unfold ringVisits
  have hs := s.isLt
  split <;> omega

end Iface

/-- The classes of events the thread machine counts. -/
inductive Cls where
  | atPc (pc : Nat)
  | poll (pc : Nat)
  | shfl
  | elect
  | voteAt (pc lane : Nat)
  | arrivalTo (object : Loc)
  | issueTo (object : Loc)
  | winner (lane : Nat)
  | all
  | bar (id : Nat)
  | init
  | arrive
  | coll
  | skip
  | copy
  | ub
  | fence
  deriving DecidableEq

namespace Startup

inductive Entry where
  /-- The default partition (warps 0 to 3). -/
  | dp
  /-- The workers (warps 4 to 7). -/
  | worker
  deriving DecidableEq

inductive Site where
  | alloc
  | allocWr
  | bar0
  | ld0
  | bar1
  | relinq
  | shfl
  | enter (r : Entry)
  deriving DecidableEq

end Startup

namespace Dispatch

inductive Site where
  | head | sync | read
  | idleDec | idleSync | idleSyncAgain | idleInc
  | badSync | badSyncAgain
  | loaderEntry | mmaEntry
  | exitSync | exitDealloc | ret
  deriving DecidableEq

end Dispatch

namespace Loader

/-- Each election controls a pair of copies. Two pairs serve each page. -/
inductive Site where
  | dec | first | second | beginBar | poll | readyBar | arrive
  | page (upper : Bool)
  | warpBar (pair : Fin 4)
  | elect (pair : Fin 4)
  | copy (pair : Fin 4) (second : Bool)
  | endBar | inc | dispatch
  deriving DecidableEq

inductive Issue where
  | arrival
  | copy (pair : Fin 4) (second : Bool)
  deriving DecidableEq

end Loader

namespace Mma

inductive Site where
  | setMaxReg | ldNum | bar0
  | qkBar | kvWait | qkShfl | qkBar2 | qkSkip | qkElect | qk (j : Fin 8) | qkCommit
  | pvBar | pWait | pvShfl | pvBar2 | pvSkip | pvElect | pv (j : Fin 8) | pvCommit1 | pvCommit2
  | finBar | finElect | finCommit | bar1 | setMaxRegInc | dispatch
  deriving DecidableEq

end Mma

namespace Prologue

inductive Site where
  | sMax
  /-- The request words: `cu_seqlens_q[req]`, `cu_seqlens_q[req + 1]`, `seq_lens[req]`. -/
  | ld (k : Fin 3)
  | el (i : Fin 12)
  | init (i : Fin 12)
  | fnc0
  | bar2
  /-- The five barriers of preload block `b`. -/
  | pb (b : Fin 3) (j : Fin 5)
  | arr (b : Fin 3)
  /-- The two block-table loads of block `b`. -/
  | lb (b : Fin 3) (h : Fin 2)
  | psh (b : Fin 3)
  | pel (b : Fin 3) (j : Fin 4)
  | ptc (b : Fin 3) (j : Fin 4)
  | ldq (k : Fin 64)
  | stq (i : Fin 8) (j : Fin 4)
  | fnc1
  | st8
  | st9 (j : Fin 2)
  | bar18
  | exit
  deriving DecidableEq

namespace Data

inductive Tag where
  | scale | stride | rows | cols | oy | ox
  | row (b : Fin 3) (h : Fin 2)
  | col (b : Fin 3) (h : Fin 2)
  /-- The zero half, a loaded half, a packed word of a query store. -/
  | zero | qh (k : Fin 64) | qw (i : Fin 8) (k : Fin 4)
  deriving DecidableEq

end Data
end Prologue

namespace Softmax

inductive Site where
  /-- Region A: the register increase, the named barrier, the 64 preloads of the first block's
  bias, then the loop's own bias loads. -/
  | setMaxReg | bar0
  | pre (j : Fin 64)
  | nxt (j : Fin 64)
  /-- Region B: the `s_ready` poll, the broadcast of the warp index, the S tile's `tcgen05.ld`
  and its wait. -/
  | waitS | shfl4 | ldS | waitLd
  /-- Region C: the two row shuffles that bound the score, maximum, exponential and sum code. -/
  | shfl5 | shfl6
  /-- Region D: the remaining shuffle exchanges, the row sum's shared store, its reload, the
  `o_done` poll, the O rescale and the P store with its `p_ready` arrival. -/
  | bar22 | shfl7 | shfl8 | shfl9 | shfl10 | store10 | bar23 | ldL | shfl11 | shfl12
  | waitO | ldO | waitLdO | bar24 | stO | waitStO
  | bar20 | tmemSt | tmemWait | bar21 | arrive
  | epilogue
  deriving DecidableEq

/-- Successful S and O polls, and this thread's P notifications. -/
structure Cnt where
  s : Nat
  o : Nat
  p : Nat
  deriving DecidableEq

namespace Data

inductive WK where
  | a | p | b
  deriving DecidableEq

end Data

namespace Control

inductive Bias where
  | pre | nxt
  deriving DecidableEq

end Control
end Softmax

namespace Epilogue

inductive Site where
  | wait | shfl | load | waitLd | lse | store (k : Fin 64)
  | join | setMax | roleWord | sync1 | sync0 | dealloc | exit
  deriving DecidableEq

end Epilogue

namespace Protocol.KV

inductive Ring where | ready | empty deriving DecidableEq, Repr

end Protocol.KV

namespace Protocol.Scalar

inductive Object where
  | score (s : Fin 2) | prob (s : Fin 2) | done
  deriving DecidableEq

end Protocol.Scalar

end PTX.Kernels.InklingRelDecode.Proof
