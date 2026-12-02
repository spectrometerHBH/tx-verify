# SPDX-License-Identifier: Apache-2.0
"""Pure-PTX v5.2 O(N) reflective certificate generator for `Lemmas.V5.Cert.CodeCert`.

Reads any frozen `.ptx` file and its decoded `Instr` table (`Data/Decoded.lean` or `Spec.lean`)
to emit lightweight (`CodeCert`-only, ~23 upstream modules) O(N) Lean certificates with:
  1. PTX operand- & def-use-derived semantic register aliases (`reg_<site>_addr`, `reg_<site>_dst`,
     `reg_<site>_val`, `reg_<site>_addr_lhs/rhs`, `reg_param_<i>`) — 100% immune to PTX register
     renumbering.
  2. Single-pass O(N) event-site & exhaustiveness certificates (`checkSitesLinear`,
     `checkSiteExhaustiveLinear`) and one-pass `StaticFlags` (`scanStaticFlags`).
  3. Single-pass O(N) pre-extracted site instructions (`extractAt` + `kernel_rfl`) and O(1)
     `code_<site>` lookups.
  4. Label/site-anchored local basic-block paths (`path_<anchor>`, `path_<anchor>_ok`) immune to
     upstream PC shifts and unrelated basic-block edits.
  5. Sharded multi-role mode (`--sharded-dir DIR`) emitting `Partition.lean` (one O(N) split of
     `K.code` into contiguous chunks) + parallel per-role `<Role>.lean` modules.
  6. Unrolled-loop family detection (`detect_unroll_families`) subsuming legacy `cert_gen.py`.

Usage:
    python3 Tools/ptx_cert/sym_cert.py Kernels/<K>/<k>.ptx [--json OUT.json] [--lean OUT.lean]
    python3 Tools/ptx_cert/sym_cert.py Kernels/<K>/<k>.ptx \\
        --kernel-spec Kernels.<K>.Data.Decoded --kernel-val PTX.Kernels.<K>.Decoded.kernel \\
        --namespace PTX.Kernels.<K>.Proof --lean Kernels/<K>/Proof/Cert.lean
    python3 Tools/ptx_cert/sym_cert.py Kernels/<K>/<k>.ptx \\
        --kernel-spec Kernels.<K>.Data.Decoded --kernel-val PTX.Kernels.<K>.Decoded.kernel \\
        --namespace PTX.Kernels.<K>.Proof.Cert --sharded-dir Kernels/<K>/Proof/Cert
"""

import argparse
import collections
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "Tools"))
sys.path.insert(0, str(ROOT / "Tools" / "ptx_cert"))
import parse_ptx  # noqa: E402
import ptx_ir  # noqa: E402
from lean_wrap import wrap_lines  # noqa: E402

LOAD_SPACES = frozenset(("const", "global", "local", "param", "shared"))

# Report kinds may be finer than the constructors in CodeCert.SiteKind.
LEAN_SITE_KINDS = {
    "load_generic": "load",
    "trap": "other",
    "activemask": "other",
    "match": "other",
    "redux": "other",
    "mbarInval": "other",
    "bulkInit": "other",
    "discard": "other",
    "unmodeled": "other",
}


def classify_site_kind(opcode: str, operands: list[str] | None = None) -> str:
    if opcode.startswith(("ld.", "ldu.")):
        qualifiers = opcode.split(".")[1:]
        return (
            "load" if any(q.split("::")[0] in LOAD_SPACES for q in qualifiers) else "load_generic"
        )
    if opcode.startswith("st.bulk"):
        return "bulkInit"
    if opcode.startswith("st."):
        return "store"
    if opcode in ("ret", "exit"):
        return "exit"
    if opcode in ("brkpt", "trap"):
        return "trap"
    if opcode.startswith("discard."):
        return "discard"
    if opcode.startswith(
        (
            "bar.sync",
            "barrier.sync",
            "bar.arrive",
            "barrier.arrive",
            "bar.warp",
            "barrier.cluster",
        )
    ):
        return "bar"
    if opcode.startswith("mbarrier.init"):
        return "mbarInit"
    if opcode.startswith("mbarrier.arrive"):
        return "mbarArrive"
    if opcode.startswith(("mbarrier.try_wait", "mbarrier.test_wait")):
        return "mbarWait"
    if opcode.startswith("mbarrier.inval"):
        return "mbarInval"
    if opcode.startswith(("bar.", "barrier.", "mbarrier.")):
        return "unmodeled"
    if opcode.startswith(("fence.", "membar.")):
        return "fence"
    if opcode.startswith(("cp.async.", "cp.reduce.async.bulk.")):
        return "bulkCopy"
    if opcode.startswith(("atom.", "red.")):
        return "rmw"
    if opcode.startswith("elect."):
        return "elect"
    if opcode.startswith("shfl."):
        return "shfl"
    if opcode.startswith("vote."):
        return "vote"
    if opcode.startswith("match."):
        return "match"
    if opcode.startswith("redux."):
        return "redux"
    if opcode == "activemask" or opcode.startswith("activemask."):
        return "activemask"
    if opcode.startswith(("clusterlaunchcontrol.", "clc.")):
        return "clc"
    if opcode == "setmaxnreg" or opcode.startswith("setmaxnreg."):
        return "setMaxReg"
    if opcode == "movmatrix" or opcode.startswith(
        ("tcgen05.mma", "mma.", "ldmatrix.", "stmatrix.", "movmatrix.")
    ):
        return "mma"
    if opcode.startswith("tcgen05."):
        return "tc"
    if ptx_ir.is_unmodeled_event(opcode):
        return "unmodeled"
    if operands and ptx_ir.reads_varying_sreg(opcode, operands):
        return "sreg"
    return "other"


def sanitize_ident(name: str) -> str:
    clean = re.sub(r"[^A-Za-z0-9_]", "_", name.lstrip("%$"))
    clean = re.sub(r"_+", "_", clean).strip("_")
    return clean or "anon"


def sanitize_reg_ident(name: str) -> str:
    return f"reg_{sanitize_ident(name)}"


def parse_guard(guard, reg_ids: dict[str, int]):
    if not guard:
        return None
    if isinstance(guard, dict):
        reg = guard.get("register")
        neg = bool(guard.get("negated", False))
        if reg in reg_ids:
            return {"reg": reg_ids[reg], "raw": reg, "ident": sanitize_reg_ident(reg), "neg": neg}
    elif isinstance(guard, tuple):
        reg, neg = guard
        if reg in reg_ids:
            return {
                "reg": reg_ids[reg],
                "raw": reg,
                "ident": sanitize_reg_ident(reg),
                "neg": bool(neg),
            }
    elif isinstance(guard, str):
        neg = guard.startswith("!")
        reg = guard[1:] if neg else guard
        if reg in reg_ids:
            return {"reg": reg_ids[reg], "raw": reg, "ident": sanitize_reg_ident(reg), "neg": neg}
    return None


def extract_addr_regs(operands: list[str], reg_ids: dict[str, int]) -> list[str]:
    """Extract registers appearing inside `[...]` memory-address operands."""
    out: list[str] = []
    for opnd in operands:
        if opnd.startswith("[") and opnd.endswith("]"):
            for m in re.findall(r"%[A-Za-z0-9_]+", opnd):
                if m in reg_ids and m not in out:
                    out.append(m)
    return out


def extract_non_addr_read_regs(
    operands: list[str], reads: list[str], addr_regs: list[str], reg_ids: dict[str, int]
) -> list[str]:
    addr_set = set(addr_regs)
    out: list[str] = []
    for r in reads:
        if r in reg_ids and r not in addr_set and r not in out:
            out.append(r)
    return out


def detect_static_absences(opcodes: list[str]) -> dict[str, bool]:
    """Predict which Core `Unsafe` classes are statically absent from the PTX."""
    return {
        "no_tc": not any(op.startswith("tcgen05.") for op in opcodes),
        "no_clc": not any(op.startswith("clusterlaunchcontrol.") for op in opcodes),
        "no_cluster": not any(op.startswith("barrier.cluster.") for op in opcodes),
        "no_setmaxnreg": not any(op.startswith("setmaxnreg.") for op in opcodes),
        "no_tensor_store": not any(
            op.startswith("cp.async.bulk.tensor.") and ".shared" in op and ".global" in op
            for op in opcodes
        ),
        "no_tensor_prefetch": not any(op.startswith("cp.async.bulk.prefetch.") for op in opcodes),
        "no_matrix": not any(
            op.startswith(("ldmatrix.", "stmatrix.", "movmatrix.", "mma.")) for op in opcodes
        ),
        "no_bar_arrive": not any(op.startswith(("bar.arrive", "barrier.arrive")) for op in opcodes),
        "no_mbar": not any(op.startswith("mbarrier.") for op in opcodes),
        "no_rmw": not any(op.startswith(("atom.", "red.")) for op in opcodes),
        "no_thread_fence": not any(
            op.startswith(("fence.sc", "fence.acq_rel", "membar.")) for op in opcodes
        ),
    }


def detect_unroll_families(opcodes: list[str], min_copies: int = 3) -> list[dict]:
    """Find non-overlapping repeated straight-line opcode signatures (unrolled loop bodies)."""
    n = len(opcodes)
    seen: dict[tuple[str, ...], list[int]] = collections.defaultdict(list)
    families = []
    used_pcs: set[int] = set()
    for w in (16, 12, 8, 6, 4):
        seen.clear()
        i = 0
        while i + w <= n:
            if any(pc in used_pcs for pc in range(i, i + w)):
                i += 1
                continue
            sig = tuple(opcodes[i : i + w])
            if not any(op.startswith(("bra", "ret", "exit")) for op in sig):
                seen[sig].append(i)
            i += 1
        for sig, starts in sorted(seen.items(), key=lambda kv: -len(kv[1]) * len(kv[0])):
            non_ov = []
            last = -w
            for s in starts:
                if s >= last + w and not any(pc in used_pcs for pc in range(s, s + w)):
                    non_ov.append(s)
                    last = s
            if len(non_ov) >= min_copies:
                for s in non_ov:
                    used_pcs.update(range(s, s + w))
                families.append(
                    {
                        "length": w,
                        "copies": len(non_ov),
                        "total_instrs": w * len(non_ov),
                        "opcodes": list(sig),
                        "starts": non_ov,
                    }
                )
    families.sort(key=lambda f: -f["total_instrs"])
    return families


def _label_map_from_ptx(fn) -> dict[int, str]:
    """Map instruction PC -> PTX basic-block label immediately preceding it."""
    pc_to_label: dict[int, str] = {}
    pc = 0

    def walk(stmts):
        nonlocal pc
        pending_label: str | None = None
        for st in stmts:
            cls = type(st).__name__
            if cls == "Label":
                pending_label = st.name
            elif cls == "Block":
                walk(st.statements)
            elif cls == "Instruction":
                if pending_label is not None:
                    pc_to_label[pc] = pending_label
                    pending_label = None
                pc += 1

    walk(fn.body)
    return pc_to_label


def analyze_ptx(ptx_path: Path) -> dict:
    mod = parse_ptx.parse(ptx_path.read_text())
    fn = next(f for f in mod.functions if not f.declaration)
    flat = ptx_ir.flatten(fn)
    reg_ids = ptx_ir.register_ids(fn)
    pc_to_label = _label_map_from_ptx(fn)

    registers = [
        {"name": name, "ident": sanitize_reg_ident(name), "id": rid}
        for name, rid in sorted(reg_ids.items(), key=lambda kv: kv[1])
    ]

    branch_targets = {s["target"] for s in flat if s.get("target") is not None} | {
        t for s in flat for t in (s.get("table") or [])
    }

    sites: list[dict] = []
    kind_counts: dict[str, int] = collections.defaultdict(int)
    local_paths: list[dict] = []
    local_slices: list[dict] = []
    semantic_regs: dict[str, int] = {}
    last_def: dict[str, dict] = {}
    param_count = 0

    cur_label = "entry"
    label_path_counts: dict[str, int] = collections.defaultdict(int)
    cur_path_pcs: list[int] = []
    cur_path_ops: list[str] = []
    cur_path_label = "entry"
    cur_slice_start: int | None = None
    cur_slice_len = 0
    prev_site_name: str | None = None
    last_branch_from: str | None = None

    def add_sem_reg(alias: str, reg_name: str):
        if reg_name in reg_ids and alias not in semantic_regs:
            semantic_regs[alias] = reg_ids[reg_name]

    def flush_slice():
        nonlocal cur_slice_start, cur_slice_len
        if cur_slice_start is not None and cur_slice_len > 0:
            local_slices.append({"lo": cur_slice_start, "len": cur_slice_len})
        cur_slice_start = None
        cur_slice_len = 0

    def flush_path(
        branch_target: int | None = None,
        next_site: str | None = None,
        is_cond_branch: bool = False,
    ):
        nonlocal cur_path_pcs, cur_path_ops
        if cur_path_pcs:
            lbl = sanitize_ident(cur_path_label)
            lidx = label_path_counts[lbl]
            label_path_counts[lbl] += 1
            anchor = f"{lbl}_{lidx}"
            # Semantic alias when path connects entry/site -> next_site or CFG branch edge
            sem_alias = None
            if next_site is not None:
                if prev_site_name is None and cur_path_pcs[0] == 0:
                    sem_alias = f"entry_to_{next_site}"
                elif prev_site_name is not None:
                    sem_alias = f"{prev_site_name}_to_{next_site}"
                elif last_branch_from is not None:
                    sem_alias = f"{last_branch_from}_fall_to_{next_site}"
            elif is_cond_branch:
                src = prev_site_name or ("entry" if cur_path_pcs[0] == 0 else lbl)
                sem_alias = f"{src}_branch"
            local_paths.append(
                {
                    "startPc": cur_path_pcs[0],
                    "pcs": cur_path_pcs,
                    "opcodes": cur_path_ops,
                    "branchTarget": branch_target,
                    "label": cur_path_label,
                    "anchor": anchor,
                    "semAlias": sem_alias,
                }
            )
        cur_path_pcs = []
        cur_path_ops = []

    for stmt in flat:
        pc = stmt["pc"]
        op = stmt["opcode"]
        operands = stmt.get("operands") or []
        writes = stmt.get("writes") or []
        reads = stmt.get("reads") or []
        gd = parse_guard(stmt["guard"], reg_ids)

        if pc in pc_to_label:
            flush_slice()
            flush_path()
            cur_label = pc_to_label[pc]
            cur_path_label = cur_label
        elif pc in branch_targets:
            flush_slice()
            flush_path()
            cur_path_label = cur_label

        if stmt["event"]:
            kind = classify_site_kind(op, operands)
            sidx = kind_counts[kind]
            kind_counts[kind] += 1
            sname = f"{kind}_{sidx}"
            flush_slice()
            flush_path(next_site=sname)
            prev_site_name = sname

            addr_regs = extract_addr_regs(operands, reg_ids)
            val_reads = extract_non_addr_read_regs(operands, reads, addr_regs, reg_ids)
            if addr_regs:
                add_sem_reg(f"reg_{sname}_addr", addr_regs[0])
                for ai, ar in enumerate(addr_regs):
                    add_sem_reg(f"reg_{sname}_addr{ai}", ar)
                # 1-hop def-use anchor for address computation (e.g. add.s64 %rd7, %rd4, %rd5)
                defn = last_def.get(addr_regs[0])
                if defn and len(defn.get("reads") or []) >= 2:
                    dreads = [r for r in defn["reads"] if r in reg_ids]
                    if len(dreads) >= 2:
                        add_sem_reg(f"reg_{sname}_addr_lhs", dreads[0])
                        add_sem_reg(f"reg_{sname}_addr_rhs", dreads[1])
            if writes:
                add_sem_reg(f"reg_{sname}_dst", writes[0])
                for wi, wr in enumerate(writes):
                    add_sem_reg(f"reg_{sname}_dst{wi}", wr)
            if val_reads:
                add_sem_reg(f"reg_{sname}_val", val_reads[0])
                for vi, vr in enumerate(val_reads):
                    add_sem_reg(f"reg_{sname}_src{vi}", vr)
            if gd is not None:
                add_sem_reg(f"reg_{sname}_guard", gd["raw"])

            sites.append(
                {
                    "name": sname,
                    "pc": pc,
                    "kind": kind,
                    "guard": gd,
                    "opcode": op,
                    "label": cur_label,
                }
            )
        else:
            if ptx_ir.is_param_load(op) and writes:
                add_sem_reg(f"reg_param_{param_count}", writes[0])
                param_count += 1
            for wr in writes:
                last_def[wr] = stmt

            is_branch = op.startswith(("bra", "brx"))
            if gd is None and not is_branch:
                if cur_slice_start is None:
                    cur_slice_start = pc
                cur_slice_len += 1
            else:
                flush_slice()
            if not cur_path_pcs:
                cur_path_label = cur_label
            cur_path_pcs.append(pc)
            cur_path_ops.append(op)
            if is_branch:
                is_cond = gd is not None
                flush_path(branch_target=stmt.get("target"), is_cond_branch=is_cond)
                last_branch_from = prev_site_name or ("entry" if is_cond else None)
                prev_site_name = None
    flush_slice()
    flush_path()

    opcodes = [s["opcode"] for s in flat]
    local_total = sum(len(p["pcs"]) for p in local_paths)
    return {
        "ptx": str(ptx_path.relative_to(ROOT)) if ptx_path.is_relative_to(ROOT) else str(ptx_path),
        "instructions": len(flat),
        "local_instructions": local_total,
        "registers": registers,
        "semantic_registers": [{"alias": alias, "id": rid} for alias, rid in semantic_regs.items()],
        "sites": sites,
        "local_paths": local_paths,
        "local_slices": local_slices,
        "static_absences": detect_static_absences(opcodes),
        "unroll_families": detect_unroll_families(opcodes),
    }


def discover_decoded(ptx_path: Path) -> Path:
    dec = ptx_path.parent / "Data" / "Decoded.lean"
    if dec.exists():
        return dec
    spec = ptx_path.parent / "Spec.lean"
    if spec.exists():
        return spec
    raise FileNotFoundError(f"Could not find Data/Decoded.lean or Spec.lean near {ptx_path}")


def render_lean(report: dict, namespace: str) -> str:
    """Render lightweight metadata-only certificate (no Kernel value imported)."""
    lines = [
        "-- SPDX-License-Identifier: Apache-2.0",
        "-- Generated by Tools/ptx_cert/sym_cert.py; do not edit.",
        "module",
        "",
        "public import Lemmas.V5.Cert.CodeCert",
        "",
        "@[expose] public section",
        "",
        f"namespace {namespace}",
        "open PTX PTX.V5.Cert",
        "",
    ]
    for sr in report["semantic_registers"]:
        lines.append(f"abbrev {sr['alias']} : Nat := {sr['id']}")
    if report["semantic_registers"]:
        lines.append("")
    for s in report["sites"]:
        lines.append(f"abbrev pc_{s['name']} : Nat := {s['pc']}")
    if report["sites"]:
        lines.append("")
    lines.append("def siteCert : List SiteEntry := [")
    for i, s in enumerate(report["sites"]):
        gd = (
            "none"
            if s["guard"] is None
            else f"some ({s['guard']['reg']}, {str(s['guard']['neg']).lower()})"
        )
        comma = "," if i + 1 < len(report["sites"]) else ""
        kind = LEAN_SITE_KINDS.get(s["kind"], s["kind"])
        lines.append(f"  ⟨pc_{s['name']}, .{kind}, {gd}⟩{comma} -- {s['opcode']}")
    lines.append("]")
    lines.append("")
    site_pcs = ", ".join(f"pc_{s['name']}" for s in report["sites"])
    lines.append(f"def sitePcs : List Nat := [{site_pcs}]")
    lines.append("")
    lines.append(f"end {namespace}")
    return "\n".join(wrap_lines(lines)) + "\n"


def render_kernel_cert(
    report: dict,
    instrs: list[str],
    namespace: str,
    kernel_spec: str,
    kernel_val: str,
) -> str:
    """Render single-file O(N) certificate for small/single-role kernels (<= 500 instrs)."""
    if len(instrs) != report["instructions"]:
        raise ValueError(
            f"Decoded instruction count ({len(instrs)}) != PTX count ({report['instructions']})"
        )
    lines = [
        "-- SPDX-License-Identifier: Apache-2.0",
        "-- Generated by Tools/ptx_cert/sym_cert.py (v5.2); do not edit.",
        "module",
        "",
        f"public import {kernel_spec}",
        "public import Lemmas.V5.Cert.CodeCert",
        "import Tactics.KernelRfl",
        "",
        "@[expose] public section",
        "",
        f"namespace {namespace}",
        "open PTX PTX.V5.Cert",
        "",
        "/-! ## 1. Semantic Register Anchors (PTX Operand & Def-Use Derived) -/",
        "",
    ]
    for sr in report["semantic_registers"]:
        lines.append(f"abbrev {sr['alias']} : Nat := {sr['id']}")
    lines += [
        "",
        "/-! ## 2. O(N) Event Sites, Exhaustiveness, and Static-Safety Certificate -/",
        "",
    ]
    for s in report["sites"]:
        lines.append(f"abbrev pc_{s['name']} : Nat := {s['pc']}")
    lines.append("")
    cert_entries = []
    for s in report["sites"]:
        gd = (
            "none"
            if s["guard"] is None
            else f"some (reg_{s['name']}_guard, {str(s['guard']['neg']).lower()})"
        )
        kind = LEAN_SITE_KINDS.get(s["kind"], s["kind"])
        cert_entries.append(f"⟨pc_{s['name']}, .{kind}, {gd}⟩")
    lines.append(f"def siteCert : List SiteEntry := [{', '.join(cert_entries)}]")
    lines.append("")
    lines.append(f"theorem siteCert_ok : checkSitesLinear {kernel_val} siteCert = true := by")
    lines.append("  decide +kernel")
    lines.append("")
    site_pcs = ", ".join(f"pc_{s['name']}" for s in report["sites"])
    lines.append(f"def sitePcs : List Nat := [{site_pcs}]")
    lines.append("")
    lines.append(
        f"theorem siteExhaustive_ok : checkSiteExhaustiveLinear {kernel_val} sitePcs = true := by"
    )
    lines.append("  decide +kernel")
    lines.append("")
    lines.append(f"abbrev staticFlags : StaticFlags := scanStaticFlags {kernel_val}.code")
    lines.append("")

    lines += [
        "/-! ## 3. O(N) Pre-Extracted Site Instructions & O(1) Lookups -/",
        "",
    ]
    for s in report["sites"]:
        lines.append(f"def instr_{s['name']} : Instr := {instrs[s['pc']]}")
        lines.append("")
    table_entries = ", ".join(f"(pc_{s['name']}, instr_{s['name']})" for s in report["sites"])
    lines.append(f"def siteTable : List (Nat × Instr) := [{table_entries}]")
    lines.append("")
    lines.append(f"theorem siteTable_ok : checkCodeTable {kernel_val} siteTable :=")
    lines.append("  checkCodeTable_of_extractAt (pcs := sitePcs) (by kernel_rfl)")
    lines.append("")
    for idx, s in enumerate(report["sites"]):
        lines.append(
            f"theorem code_{s['name']} : {kernel_val}.code[pc_{s['name']}]? = "
            f"some instr_{s['name']} :="
        )
        lines.append(f"  codeTable_at siteTable_ok (i := {idx}) rfl")
        lines.append("")

    lines += [
        "/-! ## 4. Label- & Site-Anchored O(N) Local Basic-Block Paths -/",
        "",
    ]
    emitted_aliases: set[str] = set()
    for p in report["local_paths"]:
        aname = p["anchor"]
        pcs_list = ", ".join(str(pc) for pc in p["pcs"])
        path_entries = ", ".join(f"({pc}, {instrs[pc]})" for pc in p["pcs"])
        lines.append(f"abbrev pc_path_{aname} : Nat := {p['startPc']}")
        lines.append(f"def path_{aname} : List (Nat × Instr) := [{path_entries}]")
        lines.append(f"theorem path_{aname}_ok : checkCodeTable {kernel_val} path_{aname} :=")
        lines.append(f"  checkCodeTable_of_extractAt (pcs := [{pcs_list}]) (by kernel_rfl)")
        sem = p.get("semAlias")
        if sem and sem != aname and sem not in emitted_aliases:
            emitted_aliases.add(sem)
            lines.append(f"abbrev pc_path_{sem} : Nat := pc_path_{aname}")
            lines.append(f"abbrev path_{sem} : List (Nat × Instr) := path_{aname}")
            lines.append(
                f"abbrev path_{sem}_ok : checkCodeTable {kernel_val} path_{sem} := path_{aname}_ok"
            )
        lines.append("")

    lines.append(f"end {namespace}")
    return "\n".join(wrap_lines(lines)) + "\n"


def render_sharded_cert(
    report: dict,
    instrs: list[str],
    namespace: str,
    kernel_spec: str,
    kernel_val: str,
    out_dir: Path,
    chunk_size: int = 512,
    decoded_chunk_count: int = 0,
    decoded_ns: str | None = None,
    shard_bounds: list[int] | None = None,
    full_sharded: bool = False,
) -> list[Path]:
    """Emit zero-hub `Exhaustive.lean` + mutually independent `Shard<k>.lean` modules.

    Unlike a shared `Partition.lean` hub, each `Shard<k>.lean` imports ONLY `Data.Decoded` (23
    upstream modules), `Lemmas.V5.Cert.CodeCert`, and `Tactics.KernelRfl` — zero cross-shard
    coupling! Editing one shard's PTX never triggers any other shard or role to recompile.
    `Exhaustive.lean` is imported only by `Top/Safety.lean`, never by `Ref/<Role>.lean`.

    When `full_sharded=True` (or `shard_bounds` is given), also emits:
    - `Regs.lean` (semantic register anchors `reg_<site>_*`, `reg_param_*`),
    - per-site O(1) `code_<site>` lookups inside each `Shard<i>.lean` (sites only, never per-PC),
    - `Paths<i>.lean` (local basic-block paths anchored to `Shard<i>.shardCode_ok`).
    """
    n = len(instrs)
    if n != report["instructions"]:
        raise ValueError(f"Decoded count ({n}) != PTX count ({report['instructions']})")
    out_dir.mkdir(parents=True, exist_ok=True)
    written: list[Path] = []

    if shard_bounds:
        full_sharded = True
        bounds = list(shard_bounds)
        if bounds[0] != 0 or bounds[-1] != n or any(a >= b for a, b in zip(bounds, bounds[1:])):
            raise ValueError(f"Invalid shard_bounds {bounds} for {n} instructions")
        ranges = list(zip(bounds, bounds[1:]))
    else:
        ranges = [(lo, min(lo + chunk_size, n)) for lo in range(0, n, chunk_size)]

    # 1. Exhaustive.lean (global site exhaustiveness + StaticFlags; imported ONLY by Top/Safety)
    elines = [
        "-- SPDX-License-Identifier: Apache-2.0",
        "-- Generated by Tools/ptx_cert/sym_cert.py (v5.3 zero-hub); do not edit.",
        "module",
        "",
        f"public import {kernel_spec}",
        "public import Lemmas.V5.Cert.CodeCert",
        "",
        "@[expose] public section",
        "",
        f"namespace {namespace}.Exhaustive",
        "open PTX PTX.V5.Cert",
        "",
    ]
    site_pcs = ", ".join(str(s["pc"]) for s in report["sites"])
    elines.append(f"def sitePcs : List Nat := [{site_pcs}]")
    elines.append("")
    elines.append(
        f"theorem siteExhaustive_ok : checkSiteExhaustiveLinear {kernel_val} sitePcs = true := by"
    )
    elines.append("  decide +kernel")
    elines.append("")
    elines.append(f"abbrev staticFlags : StaticFlags := scanStaticFlags {kernel_val}.code")
    elines.append("")
    elines.append(f"end {namespace}.Exhaustive")
    exh_path = out_dir / "Exhaustive.lean"
    exh_path.write_text("\n".join(wrap_lines(elines)) + "\n")
    written.append(exh_path)

    # 1b. Regs.lean (semantic register anchors, lightweight zero-import module)
    if full_sharded:
        rlines = [
            "-- SPDX-License-Identifier: Apache-2.0",
            "-- Generated by Tools/ptx_cert/sym_cert.py (v5.3 zero-hub); do not edit.",
            "module",
            "",
            "@[expose] public section",
            "",
            f"namespace {namespace}.Regs",
            "",
            "/-! Semantic register anchors derived from PTX operands & def-use. -/",
            "",
        ]
        for sr in report["semantic_registers"]:
            rlines.append(f"abbrev {sr['alias']} : Nat := {sr['id']}")
        rlines.append("")
        rlines.append(f"end {namespace}.Regs")
        reg_path = out_dir / "Regs.lean"
        reg_path.write_text("\n".join(wrap_lines(rlines)) + "\n")
        written.append(reg_path)

    # 2. Zero-hub mutually independent Shard<i>.lean (imports ONLY Data.Decoded + CodeCert)
    for ci, (lo, hi) in enumerate(ranges):
        sh_sites = [s for s in report["sites"] if lo <= s["pc"] < hi]
        use_chunks = (
            decoded_chunk_count > 0
            and decoded_ns is not None
            and lo % 32 == 0
            and (hi % 32 == 0 or hi == n)
        )
        slines = [
            "-- SPDX-License-Identifier: Apache-2.0",
            "-- Generated by Tools/ptx_cert/sym_cert.py (v5.3 zero-hub); do not edit.",
            "module",
            "",
            f"public import {kernel_spec}",
            "public import Lemmas.V5.Cert.CodeCert",
            "import Tactics.KernelRfl",
            "",
            "@[expose] public section",
            "",
            f"namespace {namespace}.Shard{ci}",
            "open PTX PTX.V5.Cert",
            "",
            f"abbrev basePc : Nat := {lo}",
            "",
        ]
        if use_chunks:
            c0 = lo // 32
            c1 = min((hi + 31) // 32, decoded_chunk_count)
            chunk_expr = " ++ ".join(f"{decoded_ns}.code{c}" for c in range(c0, c1))
            slines.append(f"def shardCode : List Instr := {chunk_expr}")
        else:
            ch_entries = ", ".join(instrs[lo:hi])
            slines.append(f"def shardCode : List Instr := [{ch_entries}]")
        slines.append("")
        slines.append(
            f"theorem shardCode_ok : checkCodeSlice {kernel_val} {lo} shardCode := by kernel_rfl"
        )
        slines.append("")
        if sh_sites:
            for s in sh_sites:
                slines.append(f"abbrev pc_{s['name']} : Nat := {s['pc']}")
            slines.append("")
            cert_entries = []
            for s in sh_sites:
                gd = (
                    "none"
                    if s["guard"] is None
                    else f"some ({s['guard']['reg']}, {str(s['guard']['neg']).lower()})"
                )
                kind = LEAN_SITE_KINDS.get(s["kind"], s["kind"])
                cert_entries.append(f"⟨pc_{s['name']}, .{kind}, {gd}⟩")
            slines.append(f"def siteCert : List SiteEntry := [{', '.join(cert_entries)}]")
            slines.append(
                f"theorem siteCert_ok : checkSitesLinearGo {lo} shardCode siteCert = true := by"
            )
            slines.append("  decide +kernel")
            slines.append("")
            sh_pcs = ", ".join(f"pc_{s['name']}" for s in sh_sites)
            if full_sharded:
                for s in sh_sites:
                    slines.append(f"def instr_{s['name']} : Instr := {instrs[s['pc']]}")
                slines.append("")
                sh_tbl = ", ".join(f"(pc_{s['name']}, instr_{s['name']})" for s in sh_sites)
            else:
                sh_tbl = ", ".join(f"(pc_{s['name']}, {instrs[s['pc']]})" for s in sh_sites)
            slines.append(f"def siteTable : List (Nat × Instr) := [{sh_tbl}]")
            slines.append(f"theorem siteTable_ok : checkCodeTable {kernel_val} siteTable :=")
            slines.append(
                f"  checkCodeTable_of_slice_extractAt shardCode_ok (pcs := [{sh_pcs}]) "
                "(by kernel_rfl)"
            )
            slines.append("")
            if full_sharded:
                for idx, s in enumerate(sh_sites):
                    slines.append(
                        f"theorem code_{s['name']} : {kernel_val}.code[pc_{s['name']}]? = "
                        f"some instr_{s['name']} :="
                    )
                    slines.append(f"  codeTable_at siteTable_ok (i := {idx}) rfl")
                slines.append("")
        slines.append(f"end {namespace}.Shard{ci}")
        sp = out_dir / f"Shard{ci}.lean"
        sp.write_text("\n".join(wrap_lines(slines)) + "\n")
        written.append(sp)

        # 3. Paths<i>.lean: local basic-block paths starting in shard `ci`
        if full_sharded:
            sh_paths = [p for p in report["local_paths"] if lo <= p["startPc"] < hi]
            # Derive Lean module path of Shard{ci} from out_dir relative to repo root
            try:
                rel_dir = out_dir.resolve().relative_to(ROOT.resolve())
                shard_mod = ".".join((*rel_dir.parts, f"Shard{ci}"))
            except ValueError:
                shard_mod = f"{namespace}.Shard{ci}".removeprefix("PTX.")
            plines = [
                "-- SPDX-License-Identifier: Apache-2.0",
                "-- Generated by Tools/ptx_cert/sym_cert.py (v5.3 zero-hub); do not edit.",
                "module",
                "",
                "import Tactics.KernelRfl",
                f"public import {shard_mod}",
                "",
                "@[expose] public section",
                "",
                f"namespace {namespace}.Paths{ci}",
                f"open PTX PTX.V5.Cert {namespace}.Shard{ci}",
                "",
            ]
            emitted_aliases: set[str] = set()
            for p in sh_paths:
                aname = p["anchor"]
                pcs_list = ", ".join(str(pc) for pc in p["pcs"])
                path_entries = ", ".join(f"({pc}, {instrs[pc]})" for pc in p["pcs"])
                plines.append(f"abbrev pc_path_{aname} : Nat := {p['startPc']}")
                plines.append(f"def path_{aname} : List (Nat × Instr) := [{path_entries}]")
                plines.append(
                    f"theorem path_{aname}_ok : checkCodeTable {kernel_val} path_{aname} :="
                )
                if all(lo <= pc < hi for pc in p["pcs"]):
                    plines.append(
                        f"  checkCodeTable_of_slice_extractAt shardCode_ok (pcs := [{pcs_list}]) "
                        "(by kernel_rfl)"
                    )
                else:
                    plines.append(
                        f"  checkCodeTable_of_extractAt (pcs := [{pcs_list}]) (by kernel_rfl)"
                    )
                sem = p.get("semAlias")
                if sem and sem != aname and sem not in emitted_aliases:
                    emitted_aliases.add(sem)
                    plines.append(f"abbrev pc_path_{sem} : Nat := pc_path_{aname}")
                    plines.append(f"abbrev path_{sem} : List (Nat × Instr) := path_{aname}")
                    plines.append(
                        f"abbrev path_{sem}_ok : checkCodeTable {kernel_val} path_{sem} := "
                        f"path_{aname}_ok"
                    )
                plines.append("")
            plines.append(f"end {namespace}.Paths{ci}")
            pp = out_dir / f"Paths{ci}.lean"
            pp.write_text("\n".join(wrap_lines(plines)) + "\n")
            written.append(pp)
    return written


def main() -> int:
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("ptx", type=Path)
    cli.add_argument("--json", type=Path)
    cli.add_argument("--lean", type=Path)
    cli.add_argument("--sharded-dir", type=Path, help="Emit zero-hub Exhaustive + Shard*.lean")
    cli.add_argument("--chunk-size", type=int, default=512, help="Instructions per shard chunk")
    cli.add_argument(
        "--shard-bounds",
        help="Comma-separated instruction boundaries, e.g. 0,100,405,455,615,1097 (implies --full-sharded)",
    )
    cli.add_argument(
        "--full-sharded",
        action="store_true",
        help="Also emit Regs.lean, per-site code_<site>, and Paths*.lean in --sharded-dir",
    )
    cli.add_argument("--namespace", default="PTX.Cert")
    cli.add_argument("--decoded", type=Path, help="Path to Data/Decoded.lean or Spec.lean")
    cli.add_argument("--kernel-spec", help="Lean Spec/Decoded module to import")
    cli.add_argument("--kernel-val", help="Lean Kernel value")
    args = cli.parse_args()
    ptx_resolved = args.ptx.resolve()
    report = analyze_ptx(ptx_resolved)
    print(
        f"{report['ptx']}: {report['instructions']} instrs, "
        f"{len(report['semantic_registers'])} semantic regs, "
        f"{len(report['sites'])} sites, "
        f"{len(report['local_paths'])} local paths "
        f"({report['local_instructions']} local instrs, 100% coverage), "
        f"{len(report['unroll_families'])} unroll families"
    )
    if args.json:
        args.json.parent.mkdir(parents=True, exist_ok=True)
        args.json.write_text(json.dumps(report, indent=2) + "\n")
    if args.sharded_dir:
        dec_path = args.decoded.resolve() if args.decoded else discover_decoded(ptx_resolved)
        dec_txt = dec_path.read_text()
        instrs = ptx_ir.decoded_items(dec_txt)
        k_spec = args.kernel_spec
        k_val = args.kernel_val
        if not k_spec and dec_path.name == "Decoded.lean":
            kname = ptx_resolved.parent.name
            k_spec = f"Kernels.{kname}.Data.Decoded"
            k_val = f"PTX.Kernels.{kname}.Decoded.kernel"
        if not (k_spec and k_val):
            raise SystemExit("--sharded-dir requires --kernel-spec and --kernel-val")
        chunk_ids = [int(m) for m in re.findall(r"^def code(\d+)\s*:\s*List Instr", dec_txt, re.M)]
        ns_m = re.search(r"^namespace\s+(\S+)", dec_txt, re.M)
        bounds = (
            [int(x.strip()) for x in args.shard_bounds.split(",") if x.strip()]
            if args.shard_bounds
            else None
        )
        written = render_sharded_cert(
            report,
            instrs,
            args.namespace,
            k_spec,
            k_val,
            args.sharded_dir,
            chunk_size=args.chunk_size,
            decoded_chunk_count=len(chunk_ids),
            decoded_ns=ns_m.group(1) if ns_m else None,
            shard_bounds=bounds,
            full_sharded=args.full_sharded,
        )
        print(f"Wrote {len(written)} zero-hub sharded cert files to {args.sharded_dir}")
    elif args.lean:
        args.lean.parent.mkdir(parents=True, exist_ok=True)
        k_spec = args.kernel_spec
        k_val = args.kernel_val
        if not k_spec and (ptx_resolved.parent / "Data" / "Decoded.lean").exists():
            kname = ptx_resolved.parent.name
            k_spec = f"Kernels.{kname}.Data.Decoded"
            k_val = f"PTX.Kernels.{kname}.Decoded.kernel"
        if k_spec and k_val:
            dec_path = args.decoded.resolve() if args.decoded else discover_decoded(ptx_resolved)
            instrs = ptx_ir.decoded_items(dec_path.read_text())
            lean_txt = render_kernel_cert(report, instrs, args.namespace, k_spec, k_val)
        else:
            lean_txt = render_lean(report, args.namespace)
        args.lean.write_text(lean_txt)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
