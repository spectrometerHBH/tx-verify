# SPDX-License-Identifier: Apache-2.0
"""Trust-boundary checks on kernel proofs and the model.

All 14 kernels use the Pure-PCC v5.3 architecture checked by `Tools/v5_lint.py`.
This suite checks the repository-wide soundness invariants:
  - `Theorem.lean` firewalls `Proof.*` via private imports.
  - `Core` imports only `Core` and `Mathlib`; `Assumption` imports only `Core`, `Assumption`,
    and `Mathlib`.
  - No proof module contains `sorry` or a new `axiom`.
"""

import re
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
MODULE_IMPORT = re.compile(
    r"^(?:(?:public|private)\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)", re.M
)


def _texts(folder: Path) -> dict[Path, str]:
    if not folder.exists():
        return {}
    return {p: p.read_text(errors="replace") for p in sorted(folder.rglob("*.lean"))}


def test_theorem_files_firewall_proof_imports():
    """Every kernel's `Theorem.lean` must import `Proof.*` privately (never `public import`), so
    proof-body edits never cascade into `Tests/Kernel/Statements.lean` or downstream consumers."""
    bad = []
    for thm in sorted((ROOT / "Kernels").glob("*/Theorem.lean")):
        txt = thm.read_text(errors="replace")
        for m in re.finditer(r"^public\s+import\s+(?:all\s+)?(\S+)", txt, re.M):
            if ".Proof." in m.group(1) or m.group(1).endswith(".Proof"):
                bad.append((str(thm.relative_to(ROOT)), m.group(1)))
    assert not bad, bad


@pytest.mark.parametrize(
    ("folder", "allowed"),
    [("Core", ("Core.", "Mathlib.")), ("Assumption", ("Core.", "Assumption.", "Mathlib."))],
)
def test_reviewed_module_imports(folder, allowed):
    """Core stands alone; constructors may import Core and other constructors."""
    bad = []
    for p, t in _texts(ROOT / folder).items():
        for m in MODULE_IMPORT.findall(t):
            if not m.startswith(allowed):
                bad.append((str(p.relative_to(ROOT)), m))
    assert not bad, bad


def test_no_sorry_or_new_axioms_in_proofs():
    bad = []
    for top in ("Lemmas", "Tactics", "Kernels"):
        for p in (ROOT / top).rglob("*.lean"):
            t = p.read_text(errors="replace")
            if re.search(r"\bsorry\b", t) or re.search(r"^\s*axiom\s", t, re.M):
                bad.append(str(p.relative_to(ROOT)))
    assert not bad, bad
