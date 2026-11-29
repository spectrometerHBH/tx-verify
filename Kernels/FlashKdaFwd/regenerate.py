#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Regenerate the generated files of the FlashKDA packed-recurrence kernel, or check them.

Everything is made from the frozen PTX (`packed_fp32_sm100a.ptx`), in two parts:

1. The repository's shared tools (`Tools/`) write `Ptx.lean`, `Data/Decoded.lean`, and
   `Audit/Decode*.lean`. The decoder is a Lean program, so this part builds Lean
   (`Tools/build.sh`).
2. The scripts in `Scripts/` verify/generate the Pure-PCC v5.3 sharded certificates under
   `Proof/Cert/` (via `Tools/ptx_cert/sym_cert.py`), `Proof/Ref/Live*.lean`, and
   `Math/FragmentsTable.lean` (`Scripts/matrix_table.py`).

    python3 Kernels/FlashKdaFwd/regenerate.py                # write every generated file
    python3 Kernels/FlashKdaFwd/regenerate.py --check        # write nothing; fail if one is stale
    python3 Kernels/FlashKdaFwd/regenerate.py --only-scripts # part 2 alone (also with --check)
"""

import argparse
import hashlib
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

KERNEL = Path(__file__).resolve().parent
ROOT = KERNEL.parents[1]
TOOLS = ROOT / "Tools"
MODULE = f"Kernels.{KERNEL.name}"
NAMESPACE = f"PTX.{MODULE}"
GENERATED = f"PTX.Generated.{KERNEL.name}"
PTX = KERNEL / "packed_fp32_sm100a.ptx"
SHA256 = "19629983dc136cc19e18811d12ce4d423b775e7dc8d5ec29f7423b450c546108"

sys.path.insert(0, str(TOOLS))
from decode_chunks import SOURCE_PARTS, Layout  # noqa: E402
from export_lean import export  # noqa: E402
from parse_ptx import parse  # noqa: E402

SCRIPTS = [
    "gen_cert",
    "matrix_table",
]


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


def from_ptx(check):
    """Part 1: the files the shared tools make from the PTX. This builds Lean."""
    source = PTX.read_text(encoding="utf-8")
    (function,) = parse(source).functions
    emit({KERNEL / "Ptx.lean": export(source, GENERATED)}, check)

    # The decoder reads the freshly built PTX module and Core decoder.
    subprocess.run(
        [str(TOOLS / "build.sh"), "Core.Source.Decode", f"{MODULE}.Ptx"], cwd=ROOT, check=True
    )
    decoded = KERNEL / "Data" / "Decoded.lean"
    emit({decoded: decode_ptx(function.name)}, check)

    audit = Layout(
        KERNEL.name,
        256,
        SOURCE_PARTS,
        0,
        header_literal=True,
        scope_ptx=PTX.name,
        long_symbol=256,
    )
    previous_audit = [
        path
        for path in audit.out.glob("Decode*.lean")
        if re.fullmatch(
            r"Decode(Prep|Header|Source\d+|Code\d+|Scope(Setup|Names|\d+)|Resolved)?\.lean",
            path.name,
        )
    ]
    emit(
        {audit.out / name: text for name, text in audit.render().items()},
        check,
        previous_audit,
    )


def run_scripts(check):
    """Part 2: run each script in `Scripts/` to write or check its outputs."""
    failed = []
    for name in SCRIPTS:
        command = [sys.executable, str(KERNEL / "Scripts" / f"{name}.py")]
        if check:
            command.append("--check")
        print(f"== Scripts/{name}.py{' --check' if check else ''}", flush=True)
        if subprocess.run(command, cwd=ROOT).returncode:
            if not check:
                sys.exit(f"Scripts/{name}.py failed")
            failed.append(name)
    if failed:
        sys.exit("stale or failing: " + ", ".join(f"Scripts/{name}.py" for name in failed))


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--check", action="store_true", help="compare without rewriting sources")
    parser.add_argument(
        "--only-scripts",
        action="store_true",
        help="run only the scripts in Scripts/ (part 2), which build no Lean",
    )
    args = parser.parse_args()

    if hashlib.sha256(PTX.read_bytes()).hexdigest() != SHA256:
        sys.exit(f"{PTX.name}: SHA256 differs from the pinned build product")
    if not args.only_scripts:
        from_ptx(args.check)
    run_scripts(args.check)


if __name__ == "__main__":
    main()
