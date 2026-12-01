# SPDX-License-Identifier: Apache-2.0
"""Verify or regenerate the V5 certificates in `Proof/Cert/` via `sym_cert.py`."""

import argparse
import re
import subprocess
import sys
import tempfile
from pathlib import Path

KERNEL = Path(__file__).resolve().parents[1]
ROOT = KERNEL.parents[1]
sys.path.insert(0, str(ROOT / "Tools"))
import outputs  # noqa: E402

PTX = KERNEL / "packed_fp32_sm100a.ptx"
DECODED = KERNEL / "Data" / "Decoded.lean"
CERT_DIR = KERNEL / "Proof" / "Cert"
CHUNK = 512
MODULE = f"Kernels.{KERNEL.name}.Proof"
CERT_FILE = re.compile(r"(?:Exhaustive|Regs|Shard\d+|Paths\d+)\.lean")


def build_files() -> dict[Path, str]:
    files: dict[Path, str] = {}

    with tempfile.TemporaryDirectory() as tmp:
        tmp_dir = Path(tmp) / "Cert"
        subprocess.run(
            [
                sys.executable,
                str(ROOT / "Tools" / "ptx_cert" / "sym_cert.py"),
                str(PTX),
                "--decoded",
                str(DECODED),
                "--namespace",
                f"PTX.{MODULE}",
                "--sharded-dir",
                str(tmp_dir),
                "--full-sharded",
                "--chunk-size",
                str(CHUNK),
            ],
            cwd=ROOT,
            check=True,
        )
        for path in sorted(tmp_dir.glob("*.lean")):
            content = path.read_text(encoding="utf-8")
            if path.stem.startswith("Paths"):
                # The generator derives the shard import from its temporary output directory.
                shard = path.stem.replace("Paths", "Shard", 1)
                content, imports = re.subn(
                    rf"^public import \S+\.{shard}$",
                    f"public import {MODULE}.Cert.{shard}",
                    content,
                    flags=re.MULTILINE,
                )
                if imports != 1:
                    raise ValueError(f"{path.name}: expected one import for {shard}")
            files[CERT_DIR / path.name] = content

    return files


def main() -> int:
    cli = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    cli.add_argument("--check", action="store_true", help="write nothing; fail if stale")
    args = cli.parse_args()
    files = build_files()
    prev = [path for path in CERT_DIR.glob("*.lean") if CERT_FILE.fullmatch(path.name)]
    outputs.write_or_check(files, args.check, previous=prev)
    if args.check:
        print("gen_cert: up to date")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
