-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.SiteStep.Mem
public import Lemmas.V5.SiteStep.Sync
public import Lemmas.V5.SiteStep.Tma

@[expose] public section

/-! # Concise event-site dispatch combinators (`SiteStep`)

Thin umbrella re-exporting `Mem`, `Sync`, and `Tma` template-first site combinators so existing
callers keep working without breaking changes. `Lemmas.V5.SiteStep.Tc` is kept separate so non-TC
kernels do not import `TcTmpl`. -/
