# SPDX-License-Identifier: Apache-2.0
"""TxVerify v5.2 architecture, encapsulation, blast-radius, and PTX-invariance linter.

Checks any kernel opted into v5 (marked by `Proof/Contracts.lean`) for:
  1. Dependency inversion: `Protocol/`, `Progress/`, `Top/`, `Math/` never import `Ref/` or `Cert/`.
  2. Zero cross-phase rebuild leakage: `modcost.Graph.downstream` of any `Ref/<Phase>` internal
     module contains 0 modules in `Protocol/`, `Progress/`, `Top/`, or any other `Ref/<Phase'>`.
  3. Module encapsulation: no `@[expose] public section` in proof implementation files
     (`Ref/`, `Protocol/`, `Progress/`, `Top/`, `Assembly/`, `Correct.lean`), no `import all`
     outside `Audit/Decode*`.
  4. Zero `maxHeartbeats` raises in `Proof/`.
  5. Zero unreachable modules under `Proof/`.
  6. Criterion 6 (Pure-PCC kernels with `Proof/Cert.lean` or `Proof/Cert/`):
     - `Proof/Contracts.lean`: zero hardcoded PC `abbrev`s, zero raw `Instr`/`IntInstr` ASTs,
       zero `Cert` imports.
     - `Proof/Ref/**/*.lean`: zero raw PTX register names (`reg_r3`, `reg_rd6`, `reg_p1`),
       zero hand-written `{ guard := ... }` `Instr` AST literals.
     - `Proof/Cert*.lean`: lightweight `CodeCert`-only imports (never `SymExec` or `Lemmas.Flow`),
       and sharded `Proof/Cert/` required when > 1,500 lines.

Usage:
    python3 Tools/v5_lint.py [KERNEL ...]
"""

import argparse
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "Tools"))
import modcost  # noqa: E402

EXPOSE_RE = re.compile(r"@\[expose\]\s+public\s+section")
IMPORT_ALL_RE = re.compile(r"^(?:public\s+)?import\s+all\s+", re.M)
MAX_HB_RE = re.compile(r"set_option\s+maxHeartbeats\b")
RAW_PC_ABBREV_RE = re.compile(
    r"^\s*(?:private\s+)?(?:abbrev|def)\s+\w*Pc\s*:\s*Nat\s*:=\s*\d+", re.M
)
RAW_PTX_REG_RE = re.compile(r"\breg_(?:r|rd|f|fd|p|b|h)\d+\b")
RAW_INSTR_LIT_RE = re.compile(r"\{\s*guard\s*:=")
RAW_AST_DEF_RE = re.compile(r"\b(?:IntInstr|FloatInstr|MoveInstr|CvtInstr|MemAccess)\b")
STRICT_LIVE_RE = re.compile(r"\b(?:Flow\.factsFrom|seg_fp|Ref\.refLive)\b")
STRICT_RAW_PC_ARR_RE = re.compile(r"#\[\s*\d+\s*,\s*\d+\s*,\s*\d+")
STRICT_RAW_REG_TUPLE_RE = re.compile(r"\(\s*\d{2,4}\s*,\s*(?:b32|b64|\.pred|\.ptr|\.old)\b")
STRICT_CONTRACTS_FACTS_RE = re.compile(r"\bfacts\s*:\s*.*List\s*\(\s*Nat\s*×\s*Value\s*\)")
STRICT_ALLOWED_CERT_RE = re.compile(r"^(?:Exhaustive|Regs|Shard\d+|Paths\d+)\.lean$")
STRICT_FORBIDDEN_FLOW_PREFIXES = (
    "Lemmas.Flow.Live",
    "Lemmas.Flow.Seg",
    "Lemmas.Flow.Footprint",
    "Lemmas.Flow.Step",
    "Lemmas.Flow.Tmpl",
    "Lemmas.Flow.Out",
    "Lemmas.Flow.Typed",
)
UPPER_DIRS = {"Protocol", "Progress", "Top", "Math"}


def v5_kernels() -> list[str]:
    out = []
    for kdir in sorted((ROOT / "Kernels").iterdir()):
        if (kdir / "Proof" / "Contracts.lean").exists():
            out.append(kdir.name)
    return out


def check_kernel(kernel: str, graph: modcost.Graph, strict: bool = False) -> list[str]:
    errs: list[str] = []
    kroot = ROOT / "Kernels" / kernel
    proot = kroot / "Proof"
    prefix = f"Kernels.{kernel}.Proof."
    cert_prefix = f"Kernels.{kernel}.Cert."
    has_cert = (proot / "Cert.lean").exists() or (proot / "Cert").is_dir()

    # 1. Dependency inversion + encapsulation + maxHeartbeats + Criterion 6 invariance
    for p in sorted(proot.rglob("*.lean")):
        rel = p.relative_to(proot).as_posix()
        parts = rel.split("/")
        top = parts[0]
        mod = f"{prefix}{rel[:-5].replace('/', '.')}"
        txt = p.read_text(errors="replace")

        if top in UPPER_DIRS:
            for imp in graph.imports.get(mod, []):
                if (
                    imp.module.startswith(f"{prefix}Ref.")
                    or imp.module == f"{prefix}Cert"
                    or imp.module.startswith(f"{prefix}Cert.")
                    or imp.module.startswith(cert_prefix)
                ):
                    errs.append(f"{kernel}: upper module {rel} imports lower {imp.module}")

        if rel not in ("Contracts.lean", "Cert.lean") and top not in ("Data", "Cert"):
            if EXPOSE_RE.search(txt):
                errs.append(
                    f"{kernel}: {rel} uses `@[expose] public section` (use `public section`)"
                )

        if IMPORT_ALL_RE.search(txt):
            errs.append(f"{kernel}: {rel} uses `import all`")

        if MAX_HB_RE.search(txt):
            errs.append(f"{kernel}: {rel} raises `maxHeartbeats`")

        if has_cert:
            if rel == "Contracts.lean":
                if RAW_PC_ABBREV_RE.search(txt):
                    errs.append(f"{kernel}: Contracts.lean hardcodes raw PC literal")
                if RAW_INSTR_LIT_RE.search(txt) or RAW_AST_DEF_RE.search(txt):
                    errs.append(f"{kernel}: Contracts.lean embeds raw PTX instruction AST")
                for imp in graph.imports.get(mod, []):
                    if imp.module == f"{prefix}Cert" or imp.module.startswith(f"{prefix}Cert."):
                        errs.append(f"{kernel}: Contracts.lean imports {imp.module}")

            if top == "Ref":
                m_reg = RAW_PTX_REG_RE.search(txt)
                if m_reg:
                    errs.append(
                        f"{kernel}: {rel} uses raw PTX register name `{m_reg.group(0)}` "
                        f"(use semantic anchor alias from Cert)"
                    )
                if RAW_INSTR_LIT_RE.search(txt):
                    errs.append(f"{kernel}: {rel} embeds hand-written `Instr` literal")
                for imp in graph.imports.get(mod, []):
                    if imp.public and (
                        imp.module == f"{prefix}Cert" or imp.module.startswith(f"{prefix}Cert.")
                    ):
                        errs.append(
                            f"{kernel}: {rel} uses `public import {imp.module}` "
                            f"(Ref must import Cert privately)"
                        )

            if rel == "Cert.lean" or top == "Cert":
                if rel == "Cert/Partition.lean":
                    errs.append(
                        f"{kernel}: Cert/Partition.lean is forbidden "
                        f"(use zero-hub Cert/Shard*.lean + Cert/Exhaustive.lean)"
                    )
                for imp in graph.imports.get(mod, []):
                    if imp.module == f"Kernels.{kernel}.Spec":
                        errs.append(
                            f"{kernel}: {rel} imports heavy {imp.module} "
                            f"(use Kernels.{kernel}.Data.Decoded instead)"
                        )
                    if imp.module == "Lemmas.V5.Cert.SymExec" or imp.module.startswith(
                        "Lemmas.Flow."
                    ):
                        errs.append(
                            f"{kernel}: {rel} imports heavy {imp.module} (use CodeCert only)"
                        )
                if rel == "Cert.lean" and txt.count("\n") > 1500:
                    errs.append(
                        f"{kernel}: monolithic Cert.lean exceeds 1500 lines "
                        f"(use zero-hub Proof/Cert/Exhaustive.lean + Proof/Cert/Shard*.lean)"
                    )
                if strict and top == "Cert" and not STRICT_ALLOWED_CERT_RE.match(p.name):
                    errs.append(
                        f"{kernel}: strict Pure-PCC forbids compatibility cert {rel} "
                        f"(only Exhaustive, Regs, Shard*, Paths* allowed)"
                    )

            if strict:
                if rel == "Contracts.lean" and STRICT_CONTRACTS_FACTS_RE.search(txt):
                    errs.append(
                        f"{kernel}: strict Pure-PCC forbids register-table `facts` in Contracts.lean"
                    )
                if rel != "Cert.lean" and top != "Cert":
                    if "Gen" in parts[:-1]:
                        errs.append(f"{kernel}: strict Pure-PCC forbids hidden Gen/ file {rel}")
                    if (
                        p.name.startswith("Live")
                        or p.name == "SiteCode.lean"
                        or "GenRules" in p.name
                    ):
                        errs.append(f"{kernel}: strict Pure-PCC forbids legacy shim {rel}")
                    if STRICT_LIVE_RE.search(txt):
                        errs.append(
                            f"{kernel}: strict Pure-PCC forbids `seg_fp`/`factsFrom` in {rel}"
                        )
                    if STRICT_RAW_PC_ARR_RE.search(txt):
                        errs.append(
                            f"{kernel}: strict Pure-PCC forbids hardcoded PC array in {rel}"
                        )
                    if STRICT_RAW_REG_TUPLE_RE.search(txt):
                        errs.append(
                            f"{kernel}: strict Pure-PCC forbids raw numeric register tuple in {rel}"
                        )
                    for imp in graph.imports.get(mod, []):
                        if imp.module.startswith(STRICT_FORBIDDEN_FLOW_PREFIXES):
                            errs.append(
                                f"{kernel}: strict Pure-PCC forbids `{imp.module}` in {rel}"
                            )

    # 2. Zero cross-phase / upper rebuild leakage for Ref/<Phase> internals
    ref_root = proot / "Ref"
    if ref_root.exists():
        for phase_dir in sorted(p for p in ref_root.iterdir() if p.is_dir()):
            phase = phase_dir.name
            for p in sorted(phase_dir.rglob("*.lean")):
                rel = p.relative_to(proot).as_posix()
                if p.name == "Export.lean":
                    continue
                mod = f"{prefix}{rel[:-5].replace('/', '.')}"
                ds = graph.downstream([mod])
                for m in ds:
                    if not m.startswith(prefix):
                        continue
                    sub = m[len(prefix) :].split(".")
                    if sub[0] in UPPER_DIRS:
                        errs.append(f"{kernel}: {rel} rebuilds upper module {m[len(prefix) :]}")
                    elif sub[0] == "Ref" and len(sub) >= 2 and sub[1] != phase:
                        errs.append(f"{kernel}: {rel} rebuilds sibling phase {m[len(prefix) :]}")

    # 3. Reachability from Theorem.lean
    thm = f"Kernels.{kernel}.Theorem"
    if thm in graph.names:
        reached = graph.upstream([thm])
        for p in sorted(proot.rglob("*.lean")):
            rel = p.relative_to(proot).as_posix()
            mod = f"{prefix}{rel[:-5].replace('/', '.')}"
            if mod not in reached:
                errs.append(f"{kernel}: unreachable Proof module {rel}")

    return errs


def main() -> int:
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("kernels", nargs="*", help="Kernels to check (default: all v5 kernels)")
    cli.add_argument(
        "--strict",
        action="store_true",
        help="Enforce anti-compatibility-shim Pure-PCC rules (no Cert/Code*, Ref/Live*, seg_fp)",
    )
    args = cli.parse_args()
    targets = args.kernels or v5_kernels()
    if not targets:
        print("v5_lint: no v5 kernels yet")
        return 0
    graph = modcost.Graph.from_tree(ROOT)
    all_errs: list[str] = []
    for k in targets:
        all_errs.extend(check_kernel(k, graph, strict=args.strict))
    if all_errs:
        for e in all_errs[:50]:
            print(f"FAIL: {e}")
        print(f"v5_lint: {len(all_errs)} error(s) across {len(targets)} kernel(s)")
        return 1
    print(f"v5_lint: OK ({len(targets)} kernel(s): {', '.join(targets)})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
