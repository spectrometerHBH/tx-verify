-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashKdaFwd.Proof.Ref.Thread_DataLib

/-! # TileCarry scalar run conditions and values -/

section

public section

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread.Run
open PTX PTX.Flow

noncomputable section

/-! ## `r1246`: pcs 1246–1249 -/

@[expose]
def r1246_v1246 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 81952 [V 2250])
@[expose]
def r1246_v1247 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1246_v1246 V])
@[expose]
def r1246_v1248 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1246_v1247 V])
@[expose]
def r1246_v1249 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1246_v1248 V, r1246_v1246 V])

/-- The facts at pc 1246. -/
@[expose]
def r1246_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1250. -/
@[expose]
def r1246_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2750, r1246_v1249 V)
]

/-- The condition of `r1246`: each piece's outcomes are no fault. -/
@[expose]
def r1246_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 81952 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1246_v1246 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1246_v1247 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1246_v1248 V, r1246_v1246 V] = .ok w) ∧ True

/-! ## `r1251`: pcs 1251–1254 -/

@[expose]
def r1251_v1251 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 86016 [V 2250])
@[expose]
def r1251_v1252 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1251_v1251 V])
@[expose]
def r1251_v1253 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1251_v1252 V])
@[expose]
def r1251_v1254 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1251_v1253 V, r1251_v1251 V])

/-- The facts at pc 1251. -/
@[expose]
def r1251_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1255. -/
@[expose]
def r1251_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2754, r1251_v1254 V)
]

/-- The condition of `r1251`: each piece's outcomes are no fault. -/
@[expose]
def r1251_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 86016 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1251_v1251 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1251_v1252 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1251_v1253 V, r1251_v1251 V] = .ok w) ∧ True

/-! ## `r1256`: pcs 1256–1259 -/

@[expose]
def r1256_v1256 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 86048 [V 2250])
@[expose]
def r1256_v1257 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1256_v1256 V])
@[expose]
def r1256_v1258 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1256_v1257 V])
@[expose]
def r1256_v1259 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1256_v1258 V, r1256_v1256 V])

/-- The facts at pc 1256. -/
@[expose]
def r1256_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1260. -/
@[expose]
def r1256_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2758, r1256_v1259 V)
]

/-- The condition of `r1256`: each piece's outcomes are no fault. -/
@[expose]
def r1256_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 86048 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1256_v1256 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1256_v1257 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1256_v1258 V, r1256_v1256 V] = .ok w) ∧ True

/-! ## `r1261`: pcs 1261–1264 -/

@[expose]
def r1261_v1261 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 82176 [V 2250])
@[expose]
def r1261_v1262 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1261_v1261 V])
@[expose]
def r1261_v1263 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1261_v1262 V])
@[expose]
def r1261_v1264 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1261_v1263 V, r1261_v1261 V])

/-- The facts at pc 1261. -/
@[expose]
def r1261_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1265. -/
@[expose]
def r1261_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2762, r1261_v1264 V)
]

/-- The condition of `r1261`: each piece's outcomes are no fault. -/
@[expose]
def r1261_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 82176 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1261_v1261 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1261_v1262 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1261_v1263 V, r1261_v1261 V] = .ok w) ∧ True

/-! ## `r1266`: pcs 1266–1269 -/

@[expose]
def r1266_v1266 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 82208 [V 2250])
@[expose]
def r1266_v1267 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1266_v1266 V])
@[expose]
def r1266_v1268 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1266_v1267 V])
@[expose]
def r1266_v1269 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1266_v1268 V, r1266_v1266 V])

/-- The facts at pc 1266. -/
@[expose]
def r1266_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1270. -/
@[expose]
def r1266_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2766, r1266_v1269 V)
]

/-- The condition of `r1266`: each piece's outcomes are no fault. -/
@[expose]
def r1266_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 82208 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1266_v1266 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1266_v1267 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1266_v1268 V, r1266_v1266 V] = .ok w) ∧ True

/-! ## `r1271`: pcs 1271–1274 -/

@[expose]
def r1271_v1271 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 86272 [V 2250])
@[expose]
def r1271_v1272 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1271_v1271 V])
@[expose]
def r1271_v1273 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1271_v1272 V])
@[expose]
def r1271_v1274 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1271_v1273 V, r1271_v1271 V])

/-- The facts at pc 1271. -/
@[expose]
def r1271_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1275. -/
@[expose]
def r1271_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2770, r1271_v1274 V)
]

/-- The condition of `r1271`: each piece's outcomes are no fault. -/
@[expose]
def r1271_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 86272 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1271_v1271 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1271_v1272 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1271_v1273 V, r1271_v1271 V] = .ok w) ∧ True

/-! ## `r1276`: pcs 1276–1279 -/

@[expose]
def r1276_v1276 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 86304 [V 2250])
@[expose]
def r1276_v1277 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1276_v1276 V])
@[expose]
def r1276_v1278 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1276_v1277 V])
@[expose]
def r1276_v1279 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1276_v1278 V, r1276_v1276 V])

/-- The facts at pc 1276. -/
@[expose]
def r1276_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1280. -/
@[expose]
def r1276_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2774, r1276_v1279 V)
]

/-- The condition of `r1276`: each piece's outcomes are no fault. -/
@[expose]
def r1276_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 86304 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1276_v1276 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1276_v1277 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1276_v1278 V, r1276_v1276 V] = .ok w) ∧ True

/-! ## `r1281`: pcs 1281–1284 -/

@[expose]
def r1281_v1281 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 82432 [V 2250])
@[expose]
def r1281_v1282 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1281_v1281 V])
@[expose]
def r1281_v1283 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1281_v1282 V])
@[expose]
def r1281_v1284 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1281_v1283 V, r1281_v1281 V])

/-- The facts at pc 1281. -/
@[expose]
def r1281_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1285. -/
@[expose]
def r1281_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2778, r1281_v1284 V)
]

/-- The condition of `r1281`: each piece's outcomes are no fault. -/
@[expose]
def r1281_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 82432 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1281_v1281 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1281_v1282 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1281_v1283 V, r1281_v1281 V] = .ok w) ∧ True

/-! ## `r1286`: pcs 1286–1289 -/

@[expose]
def r1286_v1286 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 82464 [V 2250])
@[expose]
def r1286_v1287 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1286_v1286 V])
@[expose]
def r1286_v1288 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1286_v1287 V])
@[expose]
def r1286_v1289 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1286_v1288 V, r1286_v1286 V])

/-- The facts at pc 1286. -/
@[expose]
def r1286_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1290. -/
@[expose]
def r1286_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2782, r1286_v1289 V)
]

/-- The condition of `r1286`: each piece's outcomes are no fault. -/
@[expose]
def r1286_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 82464 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1286_v1286 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1286_v1287 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1286_v1288 V, r1286_v1286 V] = .ok w) ∧ True

/-! ## `r1291`: pcs 1291–1294 -/

@[expose]
def r1291_v1291 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 86528 [V 2250])
@[expose]
def r1291_v1292 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1291_v1291 V])
@[expose]
def r1291_v1293 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1291_v1292 V])
@[expose]
def r1291_v1294 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1291_v1293 V, r1291_v1291 V])

/-- The facts at pc 1291. -/
@[expose]
def r1291_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1295. -/
@[expose]
def r1291_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2786, r1291_v1294 V)
]

/-- The condition of `r1291`: each piece's outcomes are no fault. -/
@[expose]
def r1291_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 86528 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1291_v1291 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1291_v1292 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1291_v1293 V, r1291_v1291 V] = .ok w) ∧ True

/-! ## `r1296`: pcs 1296–1299 -/

@[expose]
def r1296_v1296 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 86560 [V 2250])
@[expose]
def r1296_v1297 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1296_v1296 V])
@[expose]
def r1296_v1298 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1296_v1297 V])
@[expose]
def r1296_v1299 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1296_v1298 V, r1296_v1296 V])

/-- The facts at pc 1296. -/
@[expose]
def r1296_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1300. -/
@[expose]
def r1296_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2790, r1296_v1299 V)
]

/-- The condition of `r1296`: each piece's outcomes are no fault. -/
@[expose]
def r1296_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 86560 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1296_v1296 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1296_v1297 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1296_v1298 V, r1296_v1296 V] = .ok w) ∧ True

/-! ## `r1301`: pcs 1301–1304 -/

@[expose]
def r1301_v1301 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 82688 [V 2250])
@[expose]
def r1301_v1302 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1301_v1301 V])
@[expose]
def r1301_v1303 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1301_v1302 V])
@[expose]
def r1301_v1304 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1301_v1303 V, r1301_v1301 V])

/-- The facts at pc 1301. -/
@[expose]
def r1301_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1305. -/
@[expose]
def r1301_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2794, r1301_v1304 V)
]

/-- The condition of `r1301`: each piece's outcomes are no fault. -/
@[expose]
def r1301_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 82688 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1301_v1301 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1301_v1302 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1301_v1303 V, r1301_v1301 V] = .ok w) ∧ True

/-! ## `r1306`: pcs 1306–1309 -/

@[expose]
def r1306_v1306 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 82720 [V 2250])
@[expose]
def r1306_v1307 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1306_v1306 V])
@[expose]
def r1306_v1308 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1306_v1307 V])
@[expose]
def r1306_v1309 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1306_v1308 V, r1306_v1306 V])

/-- The facts at pc 1306. -/
@[expose]
def r1306_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1310. -/
@[expose]
def r1306_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2798, r1306_v1309 V)
]

/-- The condition of `r1306`: each piece's outcomes are no fault. -/
@[expose]
def r1306_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 82720 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1306_v1306 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1306_v1307 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1306_v1308 V, r1306_v1306 V] = .ok w) ∧ True

/-! ## `r1311`: pcs 1311–1314 -/

@[expose]
def r1311_v1311 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 86784 [V 2250])
@[expose]
def r1311_v1312 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1311_v1311 V])
@[expose]
def r1311_v1313 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1311_v1312 V])
@[expose]
def r1311_v1314 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1311_v1313 V, r1311_v1311 V])

/-- The facts at pc 1311. -/
@[expose]
def r1311_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1315. -/
@[expose]
def r1311_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2802, r1311_v1314 V)
]

/-- The condition of `r1311`: each piece's outcomes are no fault. -/
@[expose]
def r1311_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 86784 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1311_v1311 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1311_v1312 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1311_v1313 V, r1311_v1311 V] = .ok w) ∧ True

/-! ## `r1316`: pcs 1316–1319 -/

@[expose]
def r1316_v1316 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 86816 [V 2250])
@[expose]
def r1316_v1317 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1316_v1316 V])
@[expose]
def r1316_v1318 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1316_v1317 V])
@[expose]
def r1316_v1319 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1316_v1318 V, r1316_v1316 V])

/-- The facts at pc 1316. -/
@[expose]
def r1316_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1320. -/
@[expose]
def r1316_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2806, r1316_v1319 V)
]

/-- The condition of `r1316`: each piece's outcomes are no fault. -/
@[expose]
def r1316_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 86816 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1316_v1316 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1316_v1317 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1316_v1318 V, r1316_v1316 V] = .ok w) ∧ True

/-! ## `r1321`: pcs 1321–1324 -/

@[expose]
def r1321_v1321 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 90112 [V 2250])
@[expose]
def r1321_v1322 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1321_v1321 V])
@[expose]
def r1321_v1323 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1321_v1322 V])
@[expose]
def r1321_v1324 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1321_v1323 V, r1321_v1321 V])

/-- The facts at pc 1321. -/
@[expose]
def r1321_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1325. -/
@[expose]
def r1321_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2810, r1321_v1324 V)
]

/-- The condition of `r1321`: each piece's outcomes are no fault. -/
@[expose]
def r1321_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 90112 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1321_v1321 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1321_v1322 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1321_v1323 V, r1321_v1321 V] = .ok w) ∧ True

/-! ## `r1326`: pcs 1326–1329 -/

@[expose]
def r1326_v1326 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 90144 [V 2250])
@[expose]
def r1326_v1327 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1326_v1326 V])
@[expose]
def r1326_v1328 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1326_v1327 V])
@[expose]
def r1326_v1329 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1326_v1328 V, r1326_v1326 V])

/-- The facts at pc 1326. -/
@[expose]
def r1326_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1330. -/
@[expose]
def r1326_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2814, r1326_v1329 V)
]

/-- The condition of `r1326`: each piece's outcomes are no fault. -/
@[expose]
def r1326_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 90144 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1326_v1326 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1326_v1327 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1326_v1328 V, r1326_v1326 V] = .ok w) ∧ True

/-! ## `r1331`: pcs 1331–1334 -/

@[expose]
def r1331_v1331 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 94208 [V 2250])
@[expose]
def r1331_v1332 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1331_v1331 V])
@[expose]
def r1331_v1333 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1331_v1332 V])
@[expose]
def r1331_v1334 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1331_v1333 V, r1331_v1331 V])

/-- The facts at pc 1331. -/
@[expose]
def r1331_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1335. -/
@[expose]
def r1331_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2818, r1331_v1334 V)
]

/-- The condition of `r1331`: each piece's outcomes are no fault. -/
@[expose]
def r1331_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 94208 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1331_v1331 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1331_v1332 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1331_v1333 V, r1331_v1331 V] = .ok w) ∧ True

/-! ## `r1336`: pcs 1336–1339 -/

@[expose]
def r1336_v1336 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 94240 [V 2250])
@[expose]
def r1336_v1337 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1336_v1336 V])
@[expose]
def r1336_v1338 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1336_v1337 V])
@[expose]
def r1336_v1339 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1336_v1338 V, r1336_v1336 V])

/-- The facts at pc 1336. -/
@[expose]
def r1336_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1340. -/
@[expose]
def r1336_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2822, r1336_v1339 V)
]

/-- The condition of `r1336`: each piece's outcomes are no fault. -/
@[expose]
def r1336_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 94240 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1336_v1336 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1336_v1337 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1336_v1338 V, r1336_v1336 V] = .ok w) ∧ True

/-! ## `r1341`: pcs 1341–1344 -/

@[expose]
def r1341_v1341 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 90368 [V 2250])
@[expose]
def r1341_v1342 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1341_v1341 V])
@[expose]
def r1341_v1343 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1341_v1342 V])
@[expose]
def r1341_v1344 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1341_v1343 V, r1341_v1341 V])

/-- The facts at pc 1341. -/
@[expose]
def r1341_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1345. -/
@[expose]
def r1341_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2826, r1341_v1344 V)
]

/-- The condition of `r1341`: each piece's outcomes are no fault. -/
@[expose]
def r1341_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 90368 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1341_v1341 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1341_v1342 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1341_v1343 V, r1341_v1341 V] = .ok w) ∧ True

/-! ## `r1346`: pcs 1346–1349 -/

@[expose]
def r1346_v1346 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 90400 [V 2250])
@[expose]
def r1346_v1347 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1346_v1346 V])
@[expose]
def r1346_v1348 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1346_v1347 V])
@[expose]
def r1346_v1349 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1346_v1348 V, r1346_v1346 V])

/-- The facts at pc 1346. -/
@[expose]
def r1346_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1350. -/
@[expose]
def r1346_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2830, r1346_v1349 V)
]

/-- The condition of `r1346`: each piece's outcomes are no fault. -/
@[expose]
def r1346_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 90400 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1346_v1346 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1346_v1347 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1346_v1348 V, r1346_v1346 V] = .ok w) ∧ True

/-! ## `r1351`: pcs 1351–1354 -/

@[expose]
def r1351_v1351 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 94464 [V 2250])
@[expose]
def r1351_v1352 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1351_v1351 V])
@[expose]
def r1351_v1353 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1351_v1352 V])
@[expose]
def r1351_v1354 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1351_v1353 V, r1351_v1351 V])

/-- The facts at pc 1351. -/
@[expose]
def r1351_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1355. -/
@[expose]
def r1351_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2834, r1351_v1354 V)
]

/-- The condition of `r1351`: each piece's outcomes are no fault. -/
@[expose]
def r1351_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 94464 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1351_v1351 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1351_v1352 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1351_v1353 V, r1351_v1351 V] = .ok w) ∧ True

/-! ## `r1356`: pcs 1356–1359 -/

@[expose]
def r1356_v1356 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 94496 [V 2250])
@[expose]
def r1356_v1357 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1356_v1356 V])
@[expose]
def r1356_v1358 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1356_v1357 V])
@[expose]
def r1356_v1359 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1356_v1358 V, r1356_v1356 V])

/-- The facts at pc 1356. -/
@[expose]
def r1356_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1360. -/
@[expose]
def r1356_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2838, r1356_v1359 V)
]

/-- The condition of `r1356`: each piece's outcomes are no fault. -/
@[expose]
def r1356_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 94496 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1356_v1356 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1356_v1357 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1356_v1358 V, r1356_v1356 V] = .ok w) ∧ True

/-! ## `r1361`: pcs 1361–1364 -/

@[expose]
def r1361_v1361 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 90624 [V 2250])
@[expose]
def r1361_v1362 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1361_v1361 V])
@[expose]
def r1361_v1363 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1361_v1362 V])
@[expose]
def r1361_v1364 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1361_v1363 V, r1361_v1361 V])

/-- The facts at pc 1361. -/
@[expose]
def r1361_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1365. -/
@[expose]
def r1361_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2842, r1361_v1364 V)
]

/-- The condition of `r1361`: each piece's outcomes are no fault. -/
@[expose]
def r1361_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 90624 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1361_v1361 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1361_v1362 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1361_v1363 V, r1361_v1361 V] = .ok w) ∧ True

/-! ## `r1366`: pcs 1366–1369 -/

@[expose]
def r1366_v1366 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 90656 [V 2250])
@[expose]
def r1366_v1367 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1366_v1366 V])
@[expose]
def r1366_v1368 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1366_v1367 V])
@[expose]
def r1366_v1369 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1366_v1368 V, r1366_v1366 V])

/-- The facts at pc 1366. -/
@[expose]
def r1366_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1370. -/
@[expose]
def r1366_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2846, r1366_v1369 V)
]

/-- The condition of `r1366`: each piece's outcomes are no fault. -/
@[expose]
def r1366_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 90656 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1366_v1366 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1366_v1367 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1366_v1368 V, r1366_v1366 V] = .ok w) ∧ True

/-! ## `r1371`: pcs 1371–1374 -/

@[expose]
def r1371_v1371 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 94720 [V 2250])
@[expose]
def r1371_v1372 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1371_v1371 V])
@[expose]
def r1371_v1373 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1371_v1372 V])
@[expose]
def r1371_v1374 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1371_v1373 V, r1371_v1371 V])

/-- The facts at pc 1371. -/
@[expose]
def r1371_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1375. -/
@[expose]
def r1371_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2850, r1371_v1374 V)
]

/-- The condition of `r1371`: each piece's outcomes are no fault. -/
@[expose]
def r1371_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 94720 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1371_v1371 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1371_v1372 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1371_v1373 V, r1371_v1371 V] = .ok w) ∧ True

/-! ## `r1376`: pcs 1376–1379 -/

@[expose]
def r1376_v1376 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 94752 [V 2250])
@[expose]
def r1376_v1377 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1376_v1376 V])
@[expose]
def r1376_v1378 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1376_v1377 V])
@[expose]
def r1376_v1379 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1376_v1378 V, r1376_v1376 V])

/-- The facts at pc 1376. -/
@[expose]
def r1376_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1380. -/
@[expose]
def r1376_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2854, r1376_v1379 V)
]

/-- The condition of `r1376`: each piece's outcomes are no fault. -/
@[expose]
def r1376_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 94752 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1376_v1376 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1376_v1377 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1376_v1378 V, r1376_v1376 V] = .ok w) ∧ True

/-! ## `r1381`: pcs 1381–1384 -/

@[expose]
def r1381_v1381 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 90880 [V 2250])
@[expose]
def r1381_v1382 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1381_v1381 V])
@[expose]
def r1381_v1383 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1381_v1382 V])
@[expose]
def r1381_v1384 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1381_v1383 V, r1381_v1381 V])

/-- The facts at pc 1381. -/
@[expose]
def r1381_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1385. -/
@[expose]
def r1381_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2858, r1381_v1384 V)
]

/-- The condition of `r1381`: each piece's outcomes are no fault. -/
@[expose]
def r1381_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 90880 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1381_v1381 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1381_v1382 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1381_v1383 V, r1381_v1381 V] = .ok w) ∧ True

/-! ## `r1386`: pcs 1386–1389 -/

@[expose]
def r1386_v1386 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 90912 [V 2250])
@[expose]
def r1386_v1387 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1386_v1386 V])
@[expose]
def r1386_v1388 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1386_v1387 V])
@[expose]
def r1386_v1389 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1386_v1388 V, r1386_v1386 V])

/-- The facts at pc 1386. -/
@[expose]
def r1386_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1390. -/
@[expose]
def r1386_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2862, r1386_v1389 V)
]

/-- The condition of `r1386`: each piece's outcomes are no fault. -/
@[expose]
def r1386_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 90912 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1386_v1386 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1386_v1387 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1386_v1388 V, r1386_v1386 V] = .ok w) ∧ True

/-! ## `r1391`: pcs 1391–1394 -/

@[expose]
def r1391_v1391 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 94976 [V 2250])
@[expose]
def r1391_v1392 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1391_v1391 V])
@[expose]
def r1391_v1393 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1391_v1392 V])
@[expose]
def r1391_v1394 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1391_v1393 V, r1391_v1391 V])

/-- The facts at pc 1391. -/
@[expose]
def r1391_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1395. -/
@[expose]
def r1391_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2866, r1391_v1394 V)
]

/-- The condition of `r1391`: each piece's outcomes are no fault. -/
@[expose]
def r1391_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 94976 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1391_v1391 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1391_v1392 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1391_v1393 V, r1391_v1391 V] = .ok w) ∧ True

/-! ## `r1396`: pcs 1396–1399 -/

@[expose]
def r1396_v1396 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 95008 [V 2250])
@[expose]
def r1396_v1397 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r1396_v1396 V])
@[expose]
def r1396_v1398 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r1396_v1397 V])
@[expose]
def r1396_v1399 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r1396_v1398 V, r1396_v1396 V])

/-- The facts at pc 1396. -/
@[expose]
def r1396_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2250, V 2250)
]

/-- The facts at pc 1400. -/
@[expose]
def r1396_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2870, r1396_v1399 V)
]

/-- The condition of `r1396`: each piece's outcomes are no fault. -/
@[expose]
def r1396_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 95008 [V 2250] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r1396_v1396 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r1396_v1397 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r1396_v1398 V, r1396_v1396 V] = .ok w) ∧ True

/-! ## `r3133`: pcs 3133–3136 -/

@[expose]
def r3133_v3133 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 32800 [V 2897])
@[expose]
def r3133_v3134 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3133_v3133 V])
@[expose]
def r3133_v3135 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3133_v3134 V])
@[expose]
def r3133_v3136 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3133_v3135 V, r3133_v3133 V])

/-- The facts at pc 3133. -/
@[expose]
def r3133_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3137. -/
@[expose]
def r3133_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2905, r3133_v3136 V)
]

/-- The condition of `r3133`: each piece's outcomes are no fault. -/
@[expose]
def r3133_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 32800 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3133_v3133 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3133_v3134 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3133_v3135 V, r3133_v3133 V] = .ok w) ∧ True


end

end PTX.Kernels.FlashKdaFwd.Proof.Thread.Run

end
end

section

public section

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread.Run
open PTX PTX.Flow

noncomputable section

/-! ## `r3138`: pcs 3138–3141 -/

@[expose]
def r3138_v3138 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 36864 [V 2897])
@[expose]
def r3138_v3139 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3138_v3138 V])
@[expose]
def r3138_v3140 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3138_v3139 V])
@[expose]
def r3138_v3141 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3138_v3140 V, r3138_v3138 V])

/-- The facts at pc 3138. -/
@[expose]
def r3138_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3142. -/
@[expose]
def r3138_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2909, r3138_v3141 V)
]

/-- The condition of `r3138`: each piece's outcomes are no fault. -/
@[expose]
def r3138_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 36864 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3138_v3138 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3138_v3139 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3138_v3140 V, r3138_v3138 V] = .ok w) ∧ True

/-! ## `r3143`: pcs 3143–3146 -/

@[expose]
def r3143_v3143 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 36896 [V 2897])
@[expose]
def r3143_v3144 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3143_v3143 V])
@[expose]
def r3143_v3145 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3143_v3144 V])
@[expose]
def r3143_v3146 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3143_v3145 V, r3143_v3143 V])

/-- The facts at pc 3143. -/
@[expose]
def r3143_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3147. -/
@[expose]
def r3143_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2913, r3143_v3146 V)
]

/-- The condition of `r3143`: each piece's outcomes are no fault. -/
@[expose]
def r3143_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 36896 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3143_v3143 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3143_v3144 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3143_v3145 V, r3143_v3143 V] = .ok w) ∧ True

/-! ## `r3148`: pcs 3148–3151 -/

@[expose]
def r3148_v3148 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 33024 [V 2897])
@[expose]
def r3148_v3149 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3148_v3148 V])
@[expose]
def r3148_v3150 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3148_v3149 V])
@[expose]
def r3148_v3151 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3148_v3150 V, r3148_v3148 V])

/-- The facts at pc 3148. -/
@[expose]
def r3148_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3152. -/
@[expose]
def r3148_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2917, r3148_v3151 V)
]

/-- The condition of `r3148`: each piece's outcomes are no fault. -/
@[expose]
def r3148_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 33024 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3148_v3148 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3148_v3149 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3148_v3150 V, r3148_v3148 V] = .ok w) ∧ True

/-! ## `r3153`: pcs 3153–3156 -/

@[expose]
def r3153_v3153 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 33056 [V 2897])
@[expose]
def r3153_v3154 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3153_v3153 V])
@[expose]
def r3153_v3155 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3153_v3154 V])
@[expose]
def r3153_v3156 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3153_v3155 V, r3153_v3153 V])

/-- The facts at pc 3153. -/
@[expose]
def r3153_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3157. -/
@[expose]
def r3153_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2921, r3153_v3156 V)
]

/-- The condition of `r3153`: each piece's outcomes are no fault. -/
@[expose]
def r3153_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 33056 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3153_v3153 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3153_v3154 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3153_v3155 V, r3153_v3153 V] = .ok w) ∧ True

/-! ## `r3158`: pcs 3158–3161 -/

@[expose]
def r3158_v3158 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 37120 [V 2897])
@[expose]
def r3158_v3159 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3158_v3158 V])
@[expose]
def r3158_v3160 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3158_v3159 V])
@[expose]
def r3158_v3161 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3158_v3160 V, r3158_v3158 V])

/-- The facts at pc 3158. -/
@[expose]
def r3158_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3162. -/
@[expose]
def r3158_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2925, r3158_v3161 V)
]

/-- The condition of `r3158`: each piece's outcomes are no fault. -/
@[expose]
def r3158_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 37120 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3158_v3158 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3158_v3159 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3158_v3160 V, r3158_v3158 V] = .ok w) ∧ True

/-! ## `r3163`: pcs 3163–3166 -/

@[expose]
def r3163_v3163 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 37152 [V 2897])
@[expose]
def r3163_v3164 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3163_v3163 V])
@[expose]
def r3163_v3165 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3163_v3164 V])
@[expose]
def r3163_v3166 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3163_v3165 V, r3163_v3163 V])

/-- The facts at pc 3163. -/
@[expose]
def r3163_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3167. -/
@[expose]
def r3163_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2929, r3163_v3166 V)
]

/-- The condition of `r3163`: each piece's outcomes are no fault. -/
@[expose]
def r3163_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 37152 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3163_v3163 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3163_v3164 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3163_v3165 V, r3163_v3163 V] = .ok w) ∧ True

/-! ## `r3168`: pcs 3168–3171 -/

@[expose]
def r3168_v3168 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 33280 [V 2897])
@[expose]
def r3168_v3169 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3168_v3168 V])
@[expose]
def r3168_v3170 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3168_v3169 V])
@[expose]
def r3168_v3171 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3168_v3170 V, r3168_v3168 V])

/-- The facts at pc 3168. -/
@[expose]
def r3168_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3172. -/
@[expose]
def r3168_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2933, r3168_v3171 V)
]

/-- The condition of `r3168`: each piece's outcomes are no fault. -/
@[expose]
def r3168_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 33280 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3168_v3168 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3168_v3169 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3168_v3170 V, r3168_v3168 V] = .ok w) ∧ True

/-! ## `r3173`: pcs 3173–3176 -/

@[expose]
def r3173_v3173 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 33312 [V 2897])
@[expose]
def r3173_v3174 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3173_v3173 V])
@[expose]
def r3173_v3175 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3173_v3174 V])
@[expose]
def r3173_v3176 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3173_v3175 V, r3173_v3173 V])

/-- The facts at pc 3173. -/
@[expose]
def r3173_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3177. -/
@[expose]
def r3173_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2937, r3173_v3176 V)
]

/-- The condition of `r3173`: each piece's outcomes are no fault. -/
@[expose]
def r3173_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 33312 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3173_v3173 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3173_v3174 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3173_v3175 V, r3173_v3173 V] = .ok w) ∧ True

/-! ## `r3178`: pcs 3178–3181 -/

@[expose]
def r3178_v3178 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 37376 [V 2897])
@[expose]
def r3178_v3179 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3178_v3178 V])
@[expose]
def r3178_v3180 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3178_v3179 V])
@[expose]
def r3178_v3181 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3178_v3180 V, r3178_v3178 V])

/-- The facts at pc 3178. -/
@[expose]
def r3178_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3182. -/
@[expose]
def r3178_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2941, r3178_v3181 V)
]

/-- The condition of `r3178`: each piece's outcomes are no fault. -/
@[expose]
def r3178_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 37376 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3178_v3178 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3178_v3179 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3178_v3180 V, r3178_v3178 V] = .ok w) ∧ True

/-! ## `r3183`: pcs 3183–3186 -/

@[expose]
def r3183_v3183 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 37408 [V 2897])
@[expose]
def r3183_v3184 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3183_v3183 V])
@[expose]
def r3183_v3185 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3183_v3184 V])
@[expose]
def r3183_v3186 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3183_v3185 V, r3183_v3183 V])

/-- The facts at pc 3183. -/
@[expose]
def r3183_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3187. -/
@[expose]
def r3183_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2945, r3183_v3186 V)
]

/-- The condition of `r3183`: each piece's outcomes are no fault. -/
@[expose]
def r3183_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 37408 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3183_v3183 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3183_v3184 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3183_v3185 V, r3183_v3183 V] = .ok w) ∧ True

/-! ## `r3188`: pcs 3188–3191 -/

@[expose]
def r3188_v3188 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 33536 [V 2897])
@[expose]
def r3188_v3189 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3188_v3188 V])
@[expose]
def r3188_v3190 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3188_v3189 V])
@[expose]
def r3188_v3191 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3188_v3190 V, r3188_v3188 V])

/-- The facts at pc 3188. -/
@[expose]
def r3188_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3192. -/
@[expose]
def r3188_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2949, r3188_v3191 V)
]

/-- The condition of `r3188`: each piece's outcomes are no fault. -/
@[expose]
def r3188_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 33536 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3188_v3188 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3188_v3189 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3188_v3190 V, r3188_v3188 V] = .ok w) ∧ True

/-! ## `r3193`: pcs 3193–3196 -/

@[expose]
def r3193_v3193 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 33568 [V 2897])
@[expose]
def r3193_v3194 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3193_v3193 V])
@[expose]
def r3193_v3195 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3193_v3194 V])
@[expose]
def r3193_v3196 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3193_v3195 V, r3193_v3193 V])

/-- The facts at pc 3193. -/
@[expose]
def r3193_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3197. -/
@[expose]
def r3193_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2953, r3193_v3196 V)
]

/-- The condition of `r3193`: each piece's outcomes are no fault. -/
@[expose]
def r3193_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 33568 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3193_v3193 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3193_v3194 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3193_v3195 V, r3193_v3193 V] = .ok w) ∧ True

/-! ## `r3198`: pcs 3198–3201 -/

@[expose]
def r3198_v3198 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 37632 [V 2897])
@[expose]
def r3198_v3199 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3198_v3198 V])
@[expose]
def r3198_v3200 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3198_v3199 V])
@[expose]
def r3198_v3201 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3198_v3200 V, r3198_v3198 V])

/-- The facts at pc 3198. -/
@[expose]
def r3198_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3202. -/
@[expose]
def r3198_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2957, r3198_v3201 V)
]

/-- The condition of `r3198`: each piece's outcomes are no fault. -/
@[expose]
def r3198_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 37632 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3198_v3198 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3198_v3199 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3198_v3200 V, r3198_v3198 V] = .ok w) ∧ True

/-! ## `r3203`: pcs 3203–3206 -/

@[expose]
def r3203_v3203 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 37664 [V 2897])
@[expose]
def r3203_v3204 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3203_v3203 V])
@[expose]
def r3203_v3205 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3203_v3204 V])
@[expose]
def r3203_v3206 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3203_v3205 V, r3203_v3203 V])

/-- The facts at pc 3203. -/
@[expose]
def r3203_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3207. -/
@[expose]
def r3203_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2961, r3203_v3206 V)
]

/-- The condition of `r3203`: each piece's outcomes are no fault. -/
@[expose]
def r3203_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 37664 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3203_v3203 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3203_v3204 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3203_v3205 V, r3203_v3203 V] = .ok w) ∧ True

/-! ## `r3208`: pcs 3208–3211 -/

@[expose]
def r3208_v3208 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 40960 [V 2897])
@[expose]
def r3208_v3209 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3208_v3208 V])
@[expose]
def r3208_v3210 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3208_v3209 V])
@[expose]
def r3208_v3211 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3208_v3210 V, r3208_v3208 V])

/-- The facts at pc 3208. -/
@[expose]
def r3208_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3212. -/
@[expose]
def r3208_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2965, r3208_v3211 V)
]

/-- The condition of `r3208`: each piece's outcomes are no fault. -/
@[expose]
def r3208_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 40960 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3208_v3208 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3208_v3209 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3208_v3210 V, r3208_v3208 V] = .ok w) ∧ True

/-! ## `r3213`: pcs 3213–3216 -/

@[expose]
def r3213_v3213 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 40992 [V 2897])
@[expose]
def r3213_v3214 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3213_v3213 V])
@[expose]
def r3213_v3215 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3213_v3214 V])
@[expose]
def r3213_v3216 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3213_v3215 V, r3213_v3213 V])

/-- The facts at pc 3213. -/
@[expose]
def r3213_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3217. -/
@[expose]
def r3213_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2969, r3213_v3216 V)
]

/-- The condition of `r3213`: each piece's outcomes are no fault. -/
@[expose]
def r3213_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 40992 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3213_v3213 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3213_v3214 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3213_v3215 V, r3213_v3213 V] = .ok w) ∧ True

/-! ## `r3218`: pcs 3218–3221 -/

@[expose]
def r3218_v3218 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 45056 [V 2897])
@[expose]
def r3218_v3219 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3218_v3218 V])
@[expose]
def r3218_v3220 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3218_v3219 V])
@[expose]
def r3218_v3221 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3218_v3220 V, r3218_v3218 V])

/-- The facts at pc 3218. -/
@[expose]
def r3218_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3222. -/
@[expose]
def r3218_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2973, r3218_v3221 V)
]

/-- The condition of `r3218`: each piece's outcomes are no fault. -/
@[expose]
def r3218_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 45056 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3218_v3218 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3218_v3219 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3218_v3220 V, r3218_v3218 V] = .ok w) ∧ True

/-! ## `r3223`: pcs 3223–3226 -/

@[expose]
def r3223_v3223 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 45088 [V 2897])
@[expose]
def r3223_v3224 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3223_v3223 V])
@[expose]
def r3223_v3225 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3223_v3224 V])
@[expose]
def r3223_v3226 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3223_v3225 V, r3223_v3223 V])

/-- The facts at pc 3223. -/
@[expose]
def r3223_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3227. -/
@[expose]
def r3223_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2977, r3223_v3226 V)
]

/-- The condition of `r3223`: each piece's outcomes are no fault. -/
@[expose]
def r3223_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 45088 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3223_v3223 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3223_v3224 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3223_v3225 V, r3223_v3223 V] = .ok w) ∧ True

/-! ## `r3228`: pcs 3228–3231 -/

@[expose]
def r3228_v3228 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 41216 [V 2897])
@[expose]
def r3228_v3229 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3228_v3228 V])
@[expose]
def r3228_v3230 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3228_v3229 V])
@[expose]
def r3228_v3231 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3228_v3230 V, r3228_v3228 V])

/-- The facts at pc 3228. -/
@[expose]
def r3228_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3232. -/
@[expose]
def r3228_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2981, r3228_v3231 V)
]

/-- The condition of `r3228`: each piece's outcomes are no fault. -/
@[expose]
def r3228_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 41216 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3228_v3228 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3228_v3229 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3228_v3230 V, r3228_v3228 V] = .ok w) ∧ True

/-! ## `r3233`: pcs 3233–3236 -/

@[expose]
def r3233_v3233 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 41248 [V 2897])
@[expose]
def r3233_v3234 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3233_v3233 V])
@[expose]
def r3233_v3235 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3233_v3234 V])
@[expose]
def r3233_v3236 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3233_v3235 V, r3233_v3233 V])

/-- The facts at pc 3233. -/
@[expose]
def r3233_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3237. -/
@[expose]
def r3233_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2985, r3233_v3236 V)
]

/-- The condition of `r3233`: each piece's outcomes are no fault. -/
@[expose]
def r3233_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 41248 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3233_v3233 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3233_v3234 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3233_v3235 V, r3233_v3233 V] = .ok w) ∧ True

/-! ## `r3238`: pcs 3238–3241 -/

@[expose]
def r3238_v3238 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 45312 [V 2897])
@[expose]
def r3238_v3239 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3238_v3238 V])
@[expose]
def r3238_v3240 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3238_v3239 V])
@[expose]
def r3238_v3241 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3238_v3240 V, r3238_v3238 V])

/-- The facts at pc 3238. -/
@[expose]
def r3238_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3242. -/
@[expose]
def r3238_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2989, r3238_v3241 V)
]

/-- The condition of `r3238`: each piece's outcomes are no fault. -/
@[expose]
def r3238_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 45312 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3238_v3238 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3238_v3239 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3238_v3240 V, r3238_v3238 V] = .ok w) ∧ True

/-! ## `r3243`: pcs 3243–3246 -/

@[expose]
def r3243_v3243 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 45344 [V 2897])
@[expose]
def r3243_v3244 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3243_v3243 V])
@[expose]
def r3243_v3245 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3243_v3244 V])
@[expose]
def r3243_v3246 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3243_v3245 V, r3243_v3243 V])

/-- The facts at pc 3243. -/
@[expose]
def r3243_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3247. -/
@[expose]
def r3243_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2993, r3243_v3246 V)
]

/-- The condition of `r3243`: each piece's outcomes are no fault. -/
@[expose]
def r3243_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 45344 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3243_v3243 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3243_v3244 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3243_v3245 V, r3243_v3243 V] = .ok w) ∧ True

/-! ## `r3248`: pcs 3248–3251 -/

@[expose]
def r3248_v3248 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 41472 [V 2897])
@[expose]
def r3248_v3249 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3248_v3248 V])
@[expose]
def r3248_v3250 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3248_v3249 V])
@[expose]
def r3248_v3251 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3248_v3250 V, r3248_v3248 V])

/-- The facts at pc 3248. -/
@[expose]
def r3248_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3252. -/
@[expose]
def r3248_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (2997, r3248_v3251 V)
]

/-- The condition of `r3248`: each piece's outcomes are no fault. -/
@[expose]
def r3248_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 41472 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3248_v3248 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3248_v3249 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3248_v3250 V, r3248_v3248 V] = .ok w) ∧ True

/-! ## `r3253`: pcs 3253–3256 -/

@[expose]
def r3253_v3253 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 41504 [V 2897])
@[expose]
def r3253_v3254 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3253_v3253 V])
@[expose]
def r3253_v3255 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3253_v3254 V])
@[expose]
def r3253_v3256 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3253_v3255 V, r3253_v3253 V])

/-- The facts at pc 3253. -/
@[expose]
def r3253_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3257. -/
@[expose]
def r3253_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (3001, r3253_v3256 V)
]

/-- The condition of `r3253`: each piece's outcomes are no fault. -/
@[expose]
def r3253_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 41504 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3253_v3253 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3253_v3254 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3253_v3255 V, r3253_v3253 V] = .ok w) ∧ True

/-! ## `r3258`: pcs 3258–3261 -/

@[expose]
def r3258_v3258 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 45568 [V 2897])
@[expose]
def r3258_v3259 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3258_v3258 V])
@[expose]
def r3258_v3260 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3258_v3259 V])
@[expose]
def r3258_v3261 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3258_v3260 V, r3258_v3258 V])

/-- The facts at pc 3258. -/
@[expose]
def r3258_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3262. -/
@[expose]
def r3258_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (3005, r3258_v3261 V)
]

/-- The condition of `r3258`: each piece's outcomes are no fault. -/
@[expose]
def r3258_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 45568 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3258_v3258 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3258_v3259 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3258_v3260 V, r3258_v3258 V] = .ok w) ∧ True

/-! ## `r3263`: pcs 3263–3266 -/

@[expose]
def r3263_v3263 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 45600 [V 2897])
@[expose]
def r3263_v3264 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3263_v3263 V])
@[expose]
def r3263_v3265 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3263_v3264 V])
@[expose]
def r3263_v3266 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3263_v3265 V, r3263_v3263 V])

/-- The facts at pc 3263. -/
@[expose]
def r3263_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3267. -/
@[expose]
def r3263_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (3009, r3263_v3266 V)
]

/-- The condition of `r3263`: each piece's outcomes are no fault. -/
@[expose]
def r3263_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 45600 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3263_v3263 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3263_v3264 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3263_v3265 V, r3263_v3263 V] = .ok w) ∧ True

/-! ## `r3268`: pcs 3268–3271 -/

@[expose]
def r3268_v3268 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 41728 [V 2897])
@[expose]
def r3268_v3269 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3268_v3268 V])
@[expose]
def r3268_v3270 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3268_v3269 V])
@[expose]
def r3268_v3271 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3268_v3270 V, r3268_v3268 V])

/-- The facts at pc 3268. -/
@[expose]
def r3268_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3272. -/
@[expose]
def r3268_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (3013, r3268_v3271 V)
]

/-- The condition of `r3268`: each piece's outcomes are no fault. -/
@[expose]
def r3268_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 41728 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3268_v3268 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3268_v3269 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3268_v3270 V, r3268_v3268 V] = .ok w) ∧ True

/-! ## `r3273`: pcs 3273–3276 -/

@[expose]
def r3273_v3273 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 41760 [V 2897])
@[expose]
def r3273_v3274 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3273_v3273 V])
@[expose]
def r3273_v3275 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3273_v3274 V])
@[expose]
def r3273_v3276 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3273_v3275 V, r3273_v3273 V])

/-- The facts at pc 3273. -/
@[expose]
def r3273_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3277. -/
@[expose]
def r3273_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (3017, r3273_v3276 V)
]

/-- The condition of `r3273`: each piece's outcomes are no fault. -/
@[expose]
def r3273_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 41760 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3273_v3273 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3273_v3274 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3273_v3275 V, r3273_v3273 V] = .ok w) ∧ True

/-! ## `r3278`: pcs 3278–3281 -/

@[expose]
def r3278_v3278 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 45824 [V 2897])
@[expose]
def r3278_v3279 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3278_v3278 V])
@[expose]
def r3278_v3280 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3278_v3279 V])
@[expose]
def r3278_v3281 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3278_v3280 V, r3278_v3278 V])

/-- The facts at pc 3278. -/
@[expose]
def r3278_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3282. -/
@[expose]
def r3278_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (3021, r3278_v3281 V)
]

/-- The condition of `r3278`: each piece's outcomes are no fault. -/
@[expose]
def r3278_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 45824 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3278_v3278 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3278_v3279 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3278_v3280 V, r3278_v3278 V] = .ok w) ∧ True

/-! ## `r3283`: pcs 3283–3286 -/

@[expose]
def r3283_v3283 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 45856 [V 2897])
@[expose]
def r3283_v3284 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3283_v3283 V])
@[expose]
def r3283_v3285 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3283_v3284 V])
@[expose]
def r3283_v3286 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3283_v3285 V, r3283_v3283 V])

/-- The facts at pc 3283. -/
@[expose]
def r3283_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3287. -/
@[expose]
def r3283_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (3025, r3283_v3286 V)
]

/-- The condition of `r3283`: each piece's outcomes are no fault. -/
@[expose]
def r3283_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 45856 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3283_v3283 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3283_v3284 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3283_v3285 V, r3283_v3283 V] = .ok w) ∧ True

/-! ## `r3288`: pcs 3288–3291 -/

@[expose]
def r3288_v3288 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 49152 [V 2897])
@[expose]
def r3288_v3289 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3288_v3288 V])
@[expose]
def r3288_v3290 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3288_v3289 V])
@[expose]
def r3288_v3291 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3288_v3290 V, r3288_v3288 V])

/-- The facts at pc 3288. -/
@[expose]
def r3288_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3292. -/
@[expose]
def r3288_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (3029, r3288_v3291 V)
]

/-- The condition of `r3288`: each piece's outcomes are no fault. -/
@[expose]
def r3288_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 49152 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3288_v3288 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3288_v3289 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3288_v3290 V, r3288_v3288 V] = .ok w) ∧ True

/-! ## `r3293`: pcs 3293–3296 -/

@[expose]
def r3293_v3293 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 49184 [V 2897])
@[expose]
def r3293_v3294 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3293_v3293 V])
@[expose]
def r3293_v3295 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3293_v3294 V])
@[expose]
def r3293_v3296 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3293_v3295 V, r3293_v3293 V])

/-- The facts at pc 3293. -/
@[expose]
def r3293_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3297. -/
@[expose]
def r3293_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (3033, r3293_v3296 V)
]

/-- The condition of `r3293`: each piece's outcomes are no fault. -/
@[expose]
def r3293_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 49184 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3293_v3293 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3293_v3294 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3293_v3295 V, r3293_v3293 V] = .ok w) ∧ True


end

end PTX.Kernels.FlashKdaFwd.Proof.Thread.Run

end
end

section

public section

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread.Run
open PTX PTX.Flow

noncomputable section

/-! ## `r3298`: pcs 3298–3301 -/

@[expose]
def r3298_v3298 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 53248 [V 2897])
@[expose]
def r3298_v3299 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3298_v3298 V])
@[expose]
def r3298_v3300 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3298_v3299 V])
@[expose]
def r3298_v3301 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3298_v3300 V, r3298_v3298 V])

/-- The facts at pc 3298. -/
@[expose]
def r3298_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3302. -/
@[expose]
def r3298_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (3037, r3298_v3301 V)
]

/-- The condition of `r3298`: each piece's outcomes are no fault. -/
@[expose]
def r3298_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 53248 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3298_v3298 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3298_v3299 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3298_v3300 V, r3298_v3298 V] = .ok w) ∧ True

/-! ## `r3303`: pcs 3303–3306 -/

@[expose]
def r3303_v3303 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 53280 [V 2897])
@[expose]
def r3303_v3304 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3303_v3303 V])
@[expose]
def r3303_v3305 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3303_v3304 V])
@[expose]
def r3303_v3306 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3303_v3305 V, r3303_v3303 V])

/-- The facts at pc 3303. -/
@[expose]
def r3303_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3307. -/
@[expose]
def r3303_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (3041, r3303_v3306 V)
]

/-- The condition of `r3303`: each piece's outcomes are no fault. -/
@[expose]
def r3303_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 53280 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3303_v3303 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3303_v3304 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3303_v3305 V, r3303_v3303 V] = .ok w) ∧ True

/-! ## `r3308`: pcs 3308–3311 -/

@[expose]
def r3308_v3308 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 49408 [V 2897])
@[expose]
def r3308_v3309 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3308_v3308 V])
@[expose]
def r3308_v3310 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3308_v3309 V])
@[expose]
def r3308_v3311 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3308_v3310 V, r3308_v3308 V])

/-- The facts at pc 3308. -/
@[expose]
def r3308_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3312. -/
@[expose]
def r3308_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (3045, r3308_v3311 V)
]

/-- The condition of `r3308`: each piece's outcomes are no fault. -/
@[expose]
def r3308_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 49408 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3308_v3308 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3308_v3309 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3308_v3310 V, r3308_v3308 V] = .ok w) ∧ True

/-! ## `r3313`: pcs 3313–3316 -/

@[expose]
def r3313_v3313 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 49440 [V 2897])
@[expose]
def r3313_v3314 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3313_v3313 V])
@[expose]
def r3313_v3315 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3313_v3314 V])
@[expose]
def r3313_v3316 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3313_v3315 V, r3313_v3313 V])

/-- The facts at pc 3313. -/
@[expose]
def r3313_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3317. -/
@[expose]
def r3313_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (3049, r3313_v3316 V)
]

/-- The condition of `r3313`: each piece's outcomes are no fault. -/
@[expose]
def r3313_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 49440 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3313_v3313 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3313_v3314 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3313_v3315 V, r3313_v3313 V] = .ok w) ∧ True

/-! ## `r3318`: pcs 3318–3321 -/

@[expose]
def r3318_v3318 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 53504 [V 2897])
@[expose]
def r3318_v3319 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3318_v3318 V])
@[expose]
def r3318_v3320 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3318_v3319 V])
@[expose]
def r3318_v3321 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3318_v3320 V, r3318_v3318 V])

/-- The facts at pc 3318. -/
@[expose]
def r3318_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3322. -/
@[expose]
def r3318_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (3053, r3318_v3321 V)
]

/-- The condition of `r3318`: each piece's outcomes are no fault. -/
@[expose]
def r3318_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 53504 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3318_v3318 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3318_v3319 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3318_v3320 V, r3318_v3318 V] = .ok w) ∧ True

/-! ## `r3323`: pcs 3323–3326 -/

@[expose]
def r3323_v3323 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 53536 [V 2897])
@[expose]
def r3323_v3324 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3323_v3323 V])
@[expose]
def r3323_v3325 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3323_v3324 V])
@[expose]
def r3323_v3326 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3323_v3325 V, r3323_v3323 V])

/-- The facts at pc 3323. -/
@[expose]
def r3323_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3327. -/
@[expose]
def r3323_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (3057, r3323_v3326 V)
]

/-- The condition of `r3323`: each piece's outcomes are no fault. -/
@[expose]
def r3323_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 53536 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3323_v3323 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3323_v3324 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3323_v3325 V, r3323_v3323 V] = .ok w) ∧ True

/-! ## `r3328`: pcs 3328–3331 -/

@[expose]
def r3328_v3328 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 49664 [V 2897])
@[expose]
def r3328_v3329 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3328_v3328 V])
@[expose]
def r3328_v3330 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3328_v3329 V])
@[expose]
def r3328_v3331 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3328_v3330 V, r3328_v3328 V])

/-- The facts at pc 3328. -/
@[expose]
def r3328_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3332. -/
@[expose]
def r3328_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (3061, r3328_v3331 V)
]

/-- The condition of `r3328`: each piece's outcomes are no fault. -/
@[expose]
def r3328_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 49664 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3328_v3328 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3328_v3329 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3328_v3330 V, r3328_v3328 V] = .ok w) ∧ True

/-! ## `r3333`: pcs 3333–3336 -/

@[expose]
def r3333_v3333 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 49696 [V 2897])
@[expose]
def r3333_v3334 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3333_v3333 V])
@[expose]
def r3333_v3335 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3333_v3334 V])
@[expose]
def r3333_v3336 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3333_v3335 V, r3333_v3333 V])

/-- The facts at pc 3333. -/
@[expose]
def r3333_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3337. -/
@[expose]
def r3333_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (3065, r3333_v3336 V)
]

/-- The condition of `r3333`: each piece's outcomes are no fault. -/
@[expose]
def r3333_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 49696 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3333_v3333 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3333_v3334 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3333_v3335 V, r3333_v3333 V] = .ok w) ∧ True

/-! ## `r3338`: pcs 3338–3341 -/

@[expose]
def r3338_v3338 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 53760 [V 2897])
@[expose]
def r3338_v3339 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3338_v3338 V])
@[expose]
def r3338_v3340 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3338_v3339 V])
@[expose]
def r3338_v3341 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3338_v3340 V, r3338_v3338 V])

/-- The facts at pc 3338. -/
@[expose]
def r3338_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3342. -/
@[expose]
def r3338_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (3069, r3338_v3341 V)
]

/-- The condition of `r3338`: each piece's outcomes are no fault. -/
@[expose]
def r3338_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 53760 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3338_v3338 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3338_v3339 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3338_v3340 V, r3338_v3338 V] = .ok w) ∧ True

/-! ## `r3343`: pcs 3343–3346 -/

@[expose]
def r3343_v3343 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 53792 [V 2897])
@[expose]
def r3343_v3344 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3343_v3343 V])
@[expose]
def r3343_v3345 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3343_v3344 V])
@[expose]
def r3343_v3346 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3343_v3345 V, r3343_v3343 V])

/-- The facts at pc 3343. -/
@[expose]
def r3343_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3347. -/
@[expose]
def r3343_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (3073, r3343_v3346 V)
]

/-- The condition of `r3343`: each piece's outcomes are no fault. -/
@[expose]
def r3343_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 53792 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3343_v3343 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3343_v3344 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3343_v3345 V, r3343_v3343 V] = .ok w) ∧ True

/-! ## `r3348`: pcs 3348–3351 -/

@[expose]
def r3348_v3348 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 49920 [V 2897])
@[expose]
def r3348_v3349 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3348_v3348 V])
@[expose]
def r3348_v3350 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3348_v3349 V])
@[expose]
def r3348_v3351 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3348_v3350 V, r3348_v3348 V])

/-- The facts at pc 3348. -/
@[expose]
def r3348_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3352. -/
@[expose]
def r3348_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (3077, r3348_v3351 V)
]

/-- The condition of `r3348`: each piece's outcomes are no fault. -/
@[expose]
def r3348_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 49920 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3348_v3348 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3348_v3349 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3348_v3350 V, r3348_v3348 V] = .ok w) ∧ True

/-! ## `r3353`: pcs 3353–3356 -/

@[expose]
def r3353_v3353 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 49952 [V 2897])
@[expose]
def r3353_v3354 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3353_v3353 V])
@[expose]
def r3353_v3355 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3353_v3354 V])
@[expose]
def r3353_v3356 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3353_v3355 V, r3353_v3353 V])

/-- The facts at pc 3353. -/
@[expose]
def r3353_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3357. -/
@[expose]
def r3353_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (3081, r3353_v3356 V)
]

/-- The condition of `r3353`: each piece's outcomes are no fault. -/
@[expose]
def r3353_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 49952 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3353_v3353 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3353_v3354 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3353_v3355 V, r3353_v3353 V] = .ok w) ∧ True

/-! ## `r3358`: pcs 3358–3361 -/

@[expose]
def r3358_v3358 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 54016 [V 2897])
@[expose]
def r3358_v3359 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3358_v3358 V])
@[expose]
def r3358_v3360 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3358_v3359 V])
@[expose]
def r3358_v3361 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3358_v3360 V, r3358_v3358 V])

/-- The facts at pc 3358. -/
@[expose]
def r3358_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3362. -/
@[expose]
def r3358_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (3085, r3358_v3361 V)
]

/-- The condition of `r3358`: each piece's outcomes are no fault. -/
@[expose]
def r3358_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 54016 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3358_v3358 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3358_v3359 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3358_v3360 V, r3358_v3358 V] = .ok w) ∧ True

/-! ## `r3363`: pcs 3363–3366 -/

@[expose]
def r3363_v3363 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 54048 [V 2897])
@[expose]
def r3363_v3364 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3363_v3363 V])
@[expose]
def r3363_v3365 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3363_v3364 V])
@[expose]
def r3363_v3366 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3363_v3365 V, r3363_v3363 V])

/-- The facts at pc 3363. -/
@[expose]
def r3363_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3367. -/
@[expose]
def r3363_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (3089, r3363_v3366 V)
]

/-- The condition of `r3363`: each piece's outcomes are no fault. -/
@[expose]
def r3363_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 54048 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3363_v3363 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3363_v3364 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3363_v3365 V, r3363_v3363 V] = .ok w) ∧ True

/-! ## `r3368`: pcs 3368–3371 -/

@[expose]
def r3368_v3368 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 57344 [V 2897])
@[expose]
def r3368_v3369 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3368_v3368 V])
@[expose]
def r3368_v3370 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3368_v3369 V])
@[expose]
def r3368_v3371 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3368_v3370 V, r3368_v3368 V])

/-- The facts at pc 3368. -/
@[expose]
def r3368_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3372. -/
@[expose]
def r3368_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (3093, r3368_v3371 V)
]

/-- The condition of `r3368`: each piece's outcomes are no fault. -/
@[expose]
def r3368_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 57344 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3368_v3368 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3368_v3369 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3368_v3370 V, r3368_v3368 V] = .ok w) ∧ True

/-! ## `r3373`: pcs 3373–3376 -/

@[expose]
def r3373_v3373 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 57376 [V 2897])
@[expose]
def r3373_v3374 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3373_v3373 V])
@[expose]
def r3373_v3375 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3373_v3374 V])
@[expose]
def r3373_v3376 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3373_v3375 V, r3373_v3373 V])

/-- The facts at pc 3373. -/
@[expose]
def r3373_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3377. -/
@[expose]
def r3373_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (3097, r3373_v3376 V)
]

/-- The condition of `r3373`: each piece's outcomes are no fault. -/
@[expose]
def r3373_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 57376 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3373_v3373 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3373_v3374 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3373_v3375 V, r3373_v3373 V] = .ok w) ∧ True

/-! ## `r3378`: pcs 3378–3381 -/

@[expose]
def r3378_v3378 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 61440 [V 2897])
@[expose]
def r3378_v3379 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3378_v3378 V])
@[expose]
def r3378_v3380 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3378_v3379 V])
@[expose]
def r3378_v3381 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3378_v3380 V, r3378_v3378 V])

/-- The facts at pc 3378. -/
@[expose]
def r3378_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3382. -/
@[expose]
def r3378_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (3101, r3378_v3381 V)
]

/-- The condition of `r3378`: each piece's outcomes are no fault. -/
@[expose]
def r3378_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 61440 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3378_v3378 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3378_v3379 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3378_v3380 V, r3378_v3378 V] = .ok w) ∧ True

/-! ## `r3383`: pcs 3383–3386 -/

@[expose]
def r3383_v3383 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 61472 [V 2897])
@[expose]
def r3383_v3384 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3383_v3383 V])
@[expose]
def r3383_v3385 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3383_v3384 V])
@[expose]
def r3383_v3386 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3383_v3385 V, r3383_v3383 V])

/-- The facts at pc 3383. -/
@[expose]
def r3383_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3387. -/
@[expose]
def r3383_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (3105, r3383_v3386 V)
]

/-- The condition of `r3383`: each piece's outcomes are no fault. -/
@[expose]
def r3383_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 61472 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3383_v3383 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3383_v3384 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3383_v3385 V, r3383_v3383 V] = .ok w) ∧ True

/-! ## `r3388`: pcs 3388–3391 -/

@[expose]
def r3388_v3388 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 57600 [V 2897])
@[expose]
def r3388_v3389 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3388_v3388 V])
@[expose]
def r3388_v3390 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3388_v3389 V])
@[expose]
def r3388_v3391 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3388_v3390 V, r3388_v3388 V])

/-- The facts at pc 3388. -/
@[expose]
def r3388_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3392. -/
@[expose]
def r3388_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (3109, r3388_v3391 V)
]

/-- The condition of `r3388`: each piece's outcomes are no fault. -/
@[expose]
def r3388_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 57600 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3388_v3388 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3388_v3389 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3388_v3390 V, r3388_v3388 V] = .ok w) ∧ True

/-! ## `r3393`: pcs 3393–3396 -/

@[expose]
def r3393_v3393 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 57632 [V 2897])
@[expose]
def r3393_v3394 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3393_v3393 V])
@[expose]
def r3393_v3395 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3393_v3394 V])
@[expose]
def r3393_v3396 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3393_v3395 V, r3393_v3393 V])

/-- The facts at pc 3393. -/
@[expose]
def r3393_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3397. -/
@[expose]
def r3393_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (3113, r3393_v3396 V)
]

/-- The condition of `r3393`: each piece's outcomes are no fault. -/
@[expose]
def r3393_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 57632 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3393_v3393 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3393_v3394 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3393_v3395 V, r3393_v3393 V] = .ok w) ∧ True

/-! ## `r3398`: pcs 3398–3401 -/

@[expose]
def r3398_v3398 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 61696 [V 2897])
@[expose]
def r3398_v3399 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3398_v3398 V])
@[expose]
def r3398_v3400 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3398_v3399 V])
@[expose]
def r3398_v3401 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3398_v3400 V, r3398_v3398 V])

/-- The facts at pc 3398. -/
@[expose]
def r3398_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3402. -/
@[expose]
def r3398_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (3117, r3398_v3401 V)
]

/-- The condition of `r3398`: each piece's outcomes are no fault. -/
@[expose]
def r3398_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 61696 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3398_v3398 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3398_v3399 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3398_v3400 V, r3398_v3398 V] = .ok w) ∧ True

/-! ## `r3403`: pcs 3403–3406 -/

@[expose]
def r3403_v3403 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 61728 [V 2897])
@[expose]
def r3403_v3404 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3403_v3403 V])
@[expose]
def r3403_v3405 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3403_v3404 V])
@[expose]
def r3403_v3406 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3403_v3405 V, r3403_v3403 V])

/-- The facts at pc 3403. -/
@[expose]
def r3403_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3407. -/
@[expose]
def r3403_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (3121, r3403_v3406 V)
]

/-- The condition of `r3403`: each piece's outcomes are no fault. -/
@[expose]
def r3403_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 61728 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3403_v3403 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3403_v3404 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3403_v3405 V, r3403_v3403 V] = .ok w) ∧ True

/-! ## `r3408`: pcs 3408–3411 -/

@[expose]
def r3408_v3408 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 57856 [V 2897])
@[expose]
def r3408_v3409 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3408_v3408 V])
@[expose]
def r3408_v3410 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3408_v3409 V])
@[expose]
def r3408_v3411 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3408_v3410 V, r3408_v3408 V])

/-- The facts at pc 3408. -/
@[expose]
def r3408_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3412. -/
@[expose]
def r3408_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (3125, r3408_v3411 V)
]

/-- The condition of `r3408`: each piece's outcomes are no fault. -/
@[expose]
def r3408_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 57856 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3408_v3408 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3408_v3409 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3408_v3410 V, r3408_v3408 V] = .ok w) ∧ True

/-! ## `r3413`: pcs 3413–3416 -/

@[expose]
def r3413_v3413 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 57888 [V 2897])
@[expose]
def r3413_v3414 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3413_v3413 V])
@[expose]
def r3413_v3415 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3413_v3414 V])
@[expose]
def r3413_v3416 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3413_v3415 V, r3413_v3413 V])

/-- The facts at pc 3413. -/
@[expose]
def r3413_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3417. -/
@[expose]
def r3413_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (3129, r3413_v3416 V)
]

/-- The condition of `r3413`: each piece's outcomes are no fault. -/
@[expose]
def r3413_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 57888 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3413_v3413 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3413_v3414 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3413_v3415 V, r3413_v3413 V] = .ok w) ∧ True

/-! ## `r3418`: pcs 3418–3421 -/

@[expose]
def r3418_v3418 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 61952 [V 2897])
@[expose]
def r3418_v3419 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3418_v3418 V])
@[expose]
def r3418_v3420 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3418_v3419 V])
@[expose]
def r3418_v3421 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3418_v3420 V, r3418_v3418 V])

/-- The facts at pc 3418. -/
@[expose]
def r3418_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3422. -/
@[expose]
def r3418_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (3133, r3418_v3421 V)
]

/-- The condition of `r3418`: each piece's outcomes are no fault. -/
@[expose]
def r3418_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 61952 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3418_v3418 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3418_v3419 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3418_v3420 V, r3418_v3418 V] = .ok w) ∧ True

/-! ## `r3423`: pcs 3423–3426 -/

@[expose]
def r3423_v3423 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 61984 [V 2897])
@[expose]
def r3423_v3424 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3423_v3423 V])
@[expose]
def r3423_v3425 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3423_v3424 V])
@[expose]
def r3423_v3426 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3423_v3425 V, r3423_v3423 V])

/-- The facts at pc 3423. -/
@[expose]
def r3423_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3427. -/
@[expose]
def r3423_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (3137, r3423_v3426 V)
]

/-- The condition of `r3423`: each piece's outcomes are no fault. -/
@[expose]
def r3423_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 61984 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3423_v3423 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3423_v3424 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3423_v3425 V, r3423_v3423 V] = .ok w) ∧ True

/-! ## `r3428`: pcs 3428–3431 -/

@[expose]
def r3428_v3428 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 58112 [V 2897])
@[expose]
def r3428_v3429 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3428_v3428 V])
@[expose]
def r3428_v3430 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3428_v3429 V])
@[expose]
def r3428_v3431 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3428_v3430 V, r3428_v3428 V])

/-- The facts at pc 3428. -/
@[expose]
def r3428_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3432. -/
@[expose]
def r3428_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (3141, r3428_v3431 V)
]

/-- The condition of `r3428`: each piece's outcomes are no fault. -/
@[expose]
def r3428_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 58112 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3428_v3428 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3428_v3429 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3428_v3430 V, r3428_v3428 V] = .ok w) ∧ True

/-! ## `r3433`: pcs 3433–3436 -/

@[expose]
def r3433_v3433 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 58144 [V 2897])
@[expose]
def r3433_v3434 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3433_v3433 V])
@[expose]
def r3433_v3435 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3433_v3434 V])
@[expose]
def r3433_v3436 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3433_v3435 V, r3433_v3433 V])

/-- The facts at pc 3433. -/
@[expose]
def r3433_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3437. -/
@[expose]
def r3433_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (3145, r3433_v3436 V)
]

/-- The condition of `r3433`: each piece's outcomes are no fault. -/
@[expose]
def r3433_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 58144 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3433_v3433 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3433_v3434 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3433_v3435 V, r3433_v3433 V] = .ok w) ∧ True

/-! ## `r3438`: pcs 3438–3441 -/

@[expose]
def r3438_v3438 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 62208 [V 2897])
@[expose]
def r3438_v3439 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3438_v3438 V])
@[expose]
def r3438_v3440 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3438_v3439 V])
@[expose]
def r3438_v3441 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3438_v3440 V, r3438_v3438 V])

/-- The facts at pc 3438. -/
@[expose]
def r3438_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3442. -/
@[expose]
def r3438_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (3149, r3438_v3441 V)
]

/-- The condition of `r3438`: each piece's outcomes are no fault. -/
@[expose]
def r3438_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 62208 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3438_v3438 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3438_v3439 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3438_v3440 V, r3438_v3438 V] = .ok w) ∧ True

/-! ## `r3443`: pcs 3443–3446 -/

@[expose]
def r3443_v3443 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 62240 [V 2897])
@[expose]
def r3443_v3444 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3443_v3443 V])
@[expose]
def r3443_v3445 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3443_v3444 V])
@[expose]
def r3443_v3446 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3443_v3445 V, r3443_v3443 V])

/-- The facts at pc 3443. -/
@[expose]
def r3443_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3447. -/
@[expose]
def r3443_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (3153, r3443_v3446 V)
]

/-- The condition of `r3443`: each piece's outcomes are no fault. -/
@[expose]
def r3443_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 62240 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3443_v3443 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3443_v3444 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3443_v3445 V, r3443_v3443 V] = .ok w) ∧ True

/-! ## `r3448`: pcs 3448–3451 -/

@[expose]
def r3448_v3448 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 65536 [V 2897])
@[expose]
def r3448_v3449 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3448_v3448 V])
@[expose]
def r3448_v3450 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3448_v3449 V])
@[expose]
def r3448_v3451 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3448_v3450 V, r3448_v3448 V])

/-- The facts at pc 3448. -/
@[expose]
def r3448_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3452. -/
@[expose]
def r3448_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (3157, r3448_v3451 V)
]

/-- The condition of `r3448`: each piece's outcomes are no fault. -/
@[expose]
def r3448_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 65536 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3448_v3448 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3448_v3449 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3448_v3450 V, r3448_v3448 V] = .ok w) ∧ True

/-! ## `r3453`: pcs 3453–3456 -/

@[expose]
def r3453_v3453 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.add64KE 65568 [V 2897])
@[expose]
def r3453_v3454 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swShrEK 3 [r3453_v3453 V])
@[expose]
def r3453_v3455 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.and64E 16 [r3453_v3454 V])
@[expose]
def r3453_v3456 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.swXorE [r3453_v3455 V, r3453_v3453 V])

/-- The facts at pc 3453. -/
@[expose]
def r3453_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2897, V 2897)
]

/-- The facts at pc 3457. -/
@[expose]
def r3453_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (3161, r3453_v3456 V)
]

/-- The condition of `r3453`: each piece's outcomes are no fault. -/
@[expose]
def r3453_cond (V : Nat → Value) : Prop :=
  (∃ w, Rules.add64KE 65568 [V 2897] = .ok w) ∧
    (∃ w, Rules.swShrEK 3 [r3453_v3453 V] = .ok w) ∧
    (∃ w, Rules.and64E 16 [r3453_v3454 V] = .ok w) ∧
    (∃ w, Rules.swXorE [r3453_v3455 V, r3453_v3453 V] = .ok w) ∧ True


end

end PTX.Kernels.FlashKdaFwd.Proof.Thread.Run

end
end
