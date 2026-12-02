#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Regenerate the Lean files and Pure-PCC v5.3 certificates from the frozen FlashMLA PTX."""

import argparse
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path
from textwrap import wrap

KERNEL = Path(__file__).resolve().parent
ROOT = KERNEL.parents[1]
TOOLS = ROOT / "Tools"
MODULE = f"Kernels.{KERNEL.name}"
NAMESPACE = f"PTX.{MODULE}"
GENERATED = f"PTX.Generated.{KERNEL.name}"
PTX = KERNEL / "v41_h64_no_split_plain.ptx"

# Local predicates and the parameter pointer are outside the event-register scan.
DEQUANT_CONTROL_REGS = {
    "dequantParamBase": 2991,
    "dequantPastBatch": 130,
    "dequantMainLengthAbsent": 131,
    "dequantExtraLengthAbsent": 132,
    "dequantBelowBlock": 133,
    "dequantScaleHigh": 134,
    "dequantSlotZero": 135,
    "dequantNextParity": 136,
    "dequantBlocksRemain": 137,
}

ROLE_REGS = {
    "Entry parameter pointers": {
        "param1Base": 2990,
        "param0Base": "dequantParamBase",
        "wg0Param1": 3001,
        "mmaParam1": 3006,
        "startupParam1": 3022,
        "tmaParam1": 3052,
    },
    "Index warp predicates": {
        "ixPastBatch": 14,
        "ixNoMainLen": 15,
        "ixNoExtraLen": 16,
        "ixNoMainBlock": 17,
        "ixSkipMain": 18,
        "ixMainDone": 19,
        "ixSkipExtraA": 20,
        "ixMain0Valid": 23,
        "ixMain1Valid": 26,
        "ixMainPhaseFlip": 30,
        "ixMainRemain": 31,
        "ixNoExtraBlock": 32,
        "ixSkipExtra": 33,
        "ixExtraDone": 34,
        "ixSkipExtraB": 35,
        "ixExtra0Valid": 38,
        "ixExtra1Valid": 41,
        "ixExtraPhaseFlip": 45,
        "ixExtraRemain": 46,
    },
    "Warpgroup zero predicates": {
        "w0NoSink": 69,
        "w0SinkRowOut": 70,
        "w0PastBatch": 71,
        "w0NoMainLen": 72,
        "w0NoExtraLen": 73,
        "w0NoBlock": 74,
        "w0StageWarp": 75,
        "w0ScoreWarp": 76,
        "w0VoteFalse": 110,
        "w0SkipScores": 112,
        "w0FirstBlock": 113,
        "w0ScoreFlip": 114,
        "w0LastVSlot": 115,
        "w0ValueFlip": 116,
        "w0MoreBlocks": 117,
        "w0LseRowOut": 118,
        "w0ZeroSum": 120,
        "w0OutWarp0": 121,
        "w0OutWarp1": 123,
        "w0OutWarp2": 125,
        "w0OutWarp3": 127,
        "w0NotWarp0": 129,
        "w0EmptyMax": 138,
    },
    "Tensor Core and TMA predicates": {
        "tmaIsMain": 52,
        "mmaNoBlock": 62,
    },
}

sys.path.insert(0, str(TOOLS))
from decode_chunks import SOURCE_PARTS, Layout  # noqa: E402
from export_lean import export  # noqa: E402
from parse_ptx import parse  # noqa: E402
from ptx_cert.ptx_ir import flatten, register_ids  # noqa: E402


def emit(files, check, previous=()):
    stale = []
    for path, text in files.items():
        expected = text.encode("utf-8")
        if path.is_file() and path.read_bytes() == expected:
            continue
        if check:
            stale.append(path)
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(expected)
    for path in set(previous) - files.keys():
        if check:
            stale.append(path)
        else:
            path.unlink()
    if stale:
        sys.exit("\n".join(f"stale: {path.relative_to(ROOT)}" for path in sorted(stale)))


def decode_ptx(function):
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as temporary:
        output = Path(temporary) / "Decoded.lean"
        subprocess.run(
            [
                sys.executable,
                str(TOOLS / "export_decoded.py"),
                "--ptx-module",
                f"{MODULE}.Ptx",
                "--function",
                f"{GENERATED}.{function}",
                "--globals",
                f"{GENERATED}.module.globals",
                "--namespace",
                f"{NAMESPACE}.Decoded",
                "-o",
                str(output),
            ],
            cwd=ROOT,
            env={**os.environ, "TMPDIR": temporary},
            check=True,
        )
        return output.read_text(encoding="utf-8")


def live_registers(function):
    """Compute sorted live-in sets in decoder PC order."""
    code = flatten(function)
    ids = register_ids(function)
    successors = []
    predecessors = [[] for _ in code]
    reads = []
    kills = []
    for pc, ins in enumerate(code):
        guard = ins["guard"]
        next_pcs = [pc + 1] if pc + 1 < len(code) else []
        if ins["table"] is not None:
            next_pcs = ins["table"]
        elif ins["target"] is not None:
            next_pcs = [ins["target"], *next_pcs] if guard else [ins["target"]]
        elif ins["opcode"] == "ret":
            next_pcs = []
        # Preserve the conservative fallthrough at trap used by the role proofs.
        successors.append(next_pcs)
        for target in next_pcs:
            predecessors[target].append(pc)
        reads.append({ids[reg] for reg in ins["reads"]})
        if guard:
            reads[-1].add(ids[guard["register"]])
        kills.append(set() if guard else {ids[reg] for reg in ins["writes"]})

    live = [set() for _ in code]
    pending = list(range(len(code)))
    while pending:
        pc = pending.pop()
        after = set().union(*(live[target] for target in successors[pc]))
        before = reads[pc] | (after - kills[pc])
        if before != live[pc]:
            live[pc] = before
            pending.extend(predecessors[pc])
    return [sorted(regs) for regs in live]


def render_liveness(function):
    """Emit a balanced PC lookup over shared register sets."""
    block_size = 64
    rows = [tuple(row) for row in live_registers(function)]
    names = {}
    for pc, regs in enumerate(rows):
        names.setdefault(regs, f"regSet{pc}")

    def select(cases, indent):
        if len(cases) == 1:
            _, term = cases[0]
            return wrap(term, 100, initial_indent=indent, subsequent_indent=indent + "  ")
        middle = len(cases) // 2
        boundary, _ = cases[middle]
        return [
            f"{indent}bif Nat.blt pc {boundary} then",
            *select(cases[:middle], indent + "  "),
            f"{indent}else",
            *select(cases[middle:], indent + "  "),
        ]

    lines = [
        "/-! Register sets live before each instruction, ordered by register ID.",
        "Each distinct live set is emitted once. -/",
        "",
        "namespace Liveness",
        "",
    ]
    for regs, name in names.items():
        term = "[" + ", ".join(map(str, regs)) + "]"
        lines.extend(wrap(f"def {name} : List Nat := {term}", 100, subsequent_indent="  "))
    lines.append("")
    blocks = []
    for block, start in enumerate(range(0, len(rows), block_size)):
        name = f"liveBlock{block}"
        cases = []
        for pc in range(start, min(start + block_size, len(rows))):
            if pc == start or rows[pc] != rows[pc - 1]:
                cases.append((pc, names[rows[pc]]))
        lines.append(f"def {name} (pc : Nat) : List Nat :=")
        lines.extend(select(cases, "  "))
        lines.append("")
        blocks.append((start, f"{name} pc"))
    blocks.append((len(rows), "[]"))
    lines.extend(
        [
            "end Liveness",
            "",
            "open Liveness in",
            "/-- Registers live immediately before instruction `pc`. -/",
            "def liveBefore (pc : Nat) : List Nat :=",
            *select(blocks, "  "),
            "",
        ]
    )
    return "\n".join(lines) + "\n"


def generate_certs():
    with tempfile.TemporaryDirectory() as temporary:
        out_dir = Path(temporary) / "Cert"
        subprocess.run(
            [
                sys.executable,
                str(TOOLS / "ptx_cert" / "sym_cert.py"),
                str(PTX),
                "--namespace",
                f"{NAMESPACE}.Proof",
                "--sharded-dir",
                str(out_dir),
                "--full-sharded",
                "--chunk-size",
                "512",
            ],
            cwd=ROOT,
            check=True,
        )
        cert_dir = KERNEL / "Proof" / "Cert"
        files = {}
        for p in sorted(out_dir.glob("*.lean")):
            text = p.read_text(encoding="utf-8")
            if p.stem.startswith("Paths"):
                # The generator can leave a closing delimiter beyond column 100
                # after a string gap in an entry path.
                text = (
                    "\n".join(
                        re.sub(r'"(\] \} \}\),)$', r'"\n                \1', line)
                        if len(line) > 100
                        else line
                        for line in text.splitlines()
                    )
                    + "\n"
                )
            elif p.stem == "Regs":
                (function,) = parse(PTX.read_text(encoding="utf-8")).functions
                footer = f"end {NAMESPACE}.Proof.Regs\n"
                anchors = "\n".join(
                    f"abbrev {name} : Nat := {reg}" for name, reg in DEQUANT_CONTROL_REGS.items()
                )
                role_anchors = "".join(
                    f"/-! {title}. -/\n\n"
                    + "\n".join(f"abbrev {name} : Nat := {reg}" for name, reg in group.items())
                    + "\n\n"
                    for title, group in ROLE_REGS.items()
                )
                text = text.removesuffix(footer) + (
                    "/-! Control operands in the dequantizer's certified local paths. -/\n\n"
                    f"{anchors}\n\n{role_anchors}{render_liveness(function)}{footer}"
                )
            files[cert_dir / p.name] = text
        # A path proof uses only the code certificate of its own shard. Keep
        # both in one module while preserving the generated namespaces.
        for path in tuple(files):
            if not path.stem.startswith("Paths"):
                continue
            shard = path.with_name(path.name.replace("Paths", "Shard", 1))
            marker = f"namespace {NAMESPACE}.Proof.{path.stem}"
            _, namespace, body = files.pop(path).partition(marker)
            if not namespace:
                raise ValueError(f"missing namespace in {path.name}")
            files[shard] = f"{files[shard].rstrip()}\n\n{namespace}{body}"
        return files


def regenerate_audit(check):
    source = PTX.read_text(encoding="utf-8")
    (function,) = parse(source).functions
    emit({KERNEL / "Ptx.lean": export(source, GENERATED)}, check=True)

    subprocess.run(
        [str(TOOLS / "build.sh"), "Core.Source.Decode", f"{MODULE}.Ptx"], cwd=ROOT, check=True
    )
    emit({KERNEL / "Data" / "Decoded.lean": decode_ptx(function.name)}, check=True)

    audit = Layout(KERNEL.name, 768, SOURCE_PARTS, 0, header_literal=True)
    previous_audit = [
        path
        for path in audit.out.glob("Decode*.lean")
        if re.fullmatch(r"Decode(Prep|Header|Source\d+|Code\d+)?\.lean", path.name)
    ]
    files = {
        audit.out / name: text.replace(
            "Lemmas.Kernel.DecodeChunks", f"{MODULE}.Audit.DecodeChunks"
        ).replace("Lemmas/Kernel/DecodeChunks.lean", "Audit/DecodeChunks.lean")
        for name, text in audit.render().items()
    }
    emit(files, check, previous_audit)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare without rewriting sources")
    parser.add_argument("--cert-only", action="store_true", help="skip the decode audit")
    args = parser.parse_args()

    subprocess.run([sys.executable, str(KERNEL / "gen_ptx.py"), "--check"], check=True)
    if not args.cert_only:
        regenerate_audit(args.check)
    cert_dir = KERNEL / "Proof" / "Cert"
    previous_certs = [
        path
        for path in cert_dir.glob("*.lean")
        if re.fullmatch(r"(Exhaustive|Regs|Shard\d+|Paths\d+)\.lean", path.name)
    ]
    emit(generate_certs(), args.check, previous_certs)


if __name__ == "__main__":
    main()
