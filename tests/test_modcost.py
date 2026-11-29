# SPDX-License-Identifier: Apache-2.0
"""Modification cost (Tools/modcost.py): the rebuild rule, and the pattern counters' ceilings."""

import importlib
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
TOOLS = ROOT / "Tools"


@pytest.fixture
def mc(monkeypatch):
    monkeypatch.syspath_prepend(str(TOOLS))
    return importlib.import_module("modcost")


def graph(mc, files):
    return mc.Graph({m: mc.parse_header(text.splitlines()) for m, text in files.items()})


def mod(*imports):
    return "\n".join(["module", "", *imports])


def test_header(mc):
    text = "module\n\npublic import A.B\nimport C\npublic meta import D\nimport all E\n"
    is_module, imports = mc.parse_header(text.splitlines())
    assert is_module
    assert imports == [
        ("A.B", True, False, False),
        ("C", False, False, False),
        ("D", True, True, False),
        ("E", False, False, True),
    ]


def test_public_chain_reaches_everything(mc):
    g = graph(mc, {"A": mod(), "B": mod("public import A"), "C": mod("public import B")})
    assert g.downstream(["A"]) == {"A", "B", "C"}


def test_private_import_shields_the_importers(mc):
    g = graph(
        mc,
        {
            "A": mod(),
            "B": mod("import A"),
            "C": mod("public import B"),
            "D": mod("public import C"),
        },
    )
    assert g.downstream(["A"]) == {"A", "B"}
    assert g.downstream_static(["A"]) == {"A", "B", "C", "D"}
    assert g.upstream(["D"]) == {"A", "B", "C", "D"}


def test_private_import_sees_the_public_closure(mc):
    g = graph(
        mc,
        {
            "A": mod(),
            "B": mod("public import A"),
            "C": mod("import B"),
            "D": mod("public import C"),
        },
    )
    assert g.downstream(["A"]) == {"A", "B", "C"}


def test_meta_all_and_plain_files_see_private_imports(mc):
    g = graph(
        mc,
        {
            "A": mod(),
            "B": mod("import A"),
            "M": mod("public meta import B"),
            "L": mod("import all B"),
            "P": "import B\n",
            "N": mod("public import B"),
        },
    )
    assert g.downstream(["A"]) == {"A", "B", "M", "L", "P"}


def test_cost(mc):
    files = {
        "Kernels.K.Proof.Base": mod(),
        "Kernels.K.Proof.Top.Hand.X": mod("public import Kernels.K.Proof.Base"),
        "Kernels.K.Proof.Top.Y": mod("public import Kernels.K.Proof.Top.Hand.X"),
        "Kernels.J.Z": mod("public import Kernels.K.Proof.Base"),
    }
    times = {"Kernels.K.Proof.Base": 1.0, "Kernels.K.Proof.Top.Hand.X": 2.0}
    times |= {"Kernels.K.Proof.Top.Y": 4.0}
    g = graph(mc, files)
    out = mc.cost(g, ["Kernels.K.Proof.Base"], times)
    assert {k: len(v) for k, v in out["groups"].items()} == {
        "K Proof": 1,
        "K Proof Top/Hand": 1,
        "K Proof Top/": 1,
        "other kernel J": 1,
    }
    assert (out["seconds"], out["critical"], out["untimed"]) == (7.0, 7.0, 1)
    out = mc.cost(g, ["Kernels.K.Proof.Base"], times, "Kernels.K.Proof.Top.Hand.X")
    assert len(out["modules"]) == 2


def test_hunks(mc):
    diff = (
        "diff --git a/x b/x\n@@ -1 +1 @@\n-a\n+b\n@@ -9 +9 @@\ndiff --git a/y b/y\n@@ -0,0 +1 @@\n"
    )
    assert mc.hunks(diff) == {"x": 2, "y": 1}
