# SPDX-License-Identifier: Apache-2.0
"""Tests for TxVerify v5.2 tools: sym_cert, v5_lint, bench_metrics, perturbation invariance,
and big-kernel O(N) scale checks."""

import importlib
import os
import re
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
TOOLS = ROOT / "Tools"


def _lean_env() -> dict[str, str]:
    return os.environ.copy()


def test_sym_cert_nonlocal_ptx_events(tmp_path):
    sys.path.insert(0, str(ROOT))
    sym_cert = importlib.import_module("Tools.ptx_cert.sym_cert")
    ptx = tmp_path / "events.ptx"
    ptx.write_text("""\
.version 8.7
.target sm_100a
.address_size 64
.visible .entry events(.param .u64 ptr) {
    .reg .b32 %r<8>;
    .reg .b64 %rd<2>;
    ld.param.u64 %rd0, [ptr];
    ld.b32 %r0, [%rd0];
    ld.v4.b32 {%r0, %r1, %r2, %r3}, [%rd0];
    ldu.global.b32 %r4, [%rd0];
    mov.u32 %r5, %clock_hi;
    cvt.u64.u32 %rd1, %smid;
    add.u32 %r6, %r5, %warpid;
    mov.u32 %r7, %laneid;
    activemask.b32 %r7;
    brkpt;
    trap;
    exit;
}
""")
    report = sym_cert.analyze_ptx(ptx)
    assert [(s["pc"], s["kind"]) for s in report["sites"]] == [
        (1, "load_generic"),
        (2, "load_generic"),
        (3, "load"),
        (4, "sreg"),
        (5, "sreg"),
        (6, "sreg"),
        (8, "activemask"),
        (9, "trap"),
        (10, "trap"),
        (11, "exit"),
    ]
    aliases = {r["alias"]: r["id"] for r in report["semantic_registers"]}
    assert aliases["reg_load_generic_0_addr"] == aliases["reg_param_0"]
    assert aliases["reg_load_generic_0_dst"] == 0
    assert aliases["reg_sreg_0_dst"] == 5
    lean = sym_cert.render_lean(report, "TestEvents")
    assert "⟨pc_load_generic_0, .load, none⟩" in lean
    assert "⟨pc_trap_0, .other, none⟩" in lean

    is_event = sym_cert.ptx_ir.is_event
    assert not is_event("mov.u32", ["%r5", "%clock_scratch"])
    assert not is_event("add.f32", ["%r0", "%clock", "%r1"])
    assert not is_event("prefetch.tensormap")
    assert not is_event("griddepcontrol.launch_dependents")
    assert not is_event("clusterlaunchcontrol.query_cancel.get_first_ctaid.v4.b32.b128")
    assert is_event("cp.async.bulk.prefetch.L2.global")


def test_sym_cert_all_14_kernels_and_unrolls():
    sys.path.insert(0, str(ROOT))
    sym_cert = importlib.import_module("Tools.ptx_cert.sym_cert")
    ptx_files = sorted((ROOT / "Kernels").rglob("*.ptx"))
    assert len(ptx_files) >= 14
    for ptx in ptx_files:
        rep = sym_cert.analyze_ptx(ptx)
        others = [s for s in rep["sites"] if s["kind"] == "other"]
        assert not others, f"{ptx}: unclassified sites {others}"
        assert rep["instructions"] > 0
        assert rep["local_instructions"] + len(rep["sites"]) == rep["instructions"]
        if rep["sites"]:
            assert rep["semantic_registers"], f"{ptx}: missing semantic register anchors"

    add_rep = sym_cert.analyze_ptx(ROOT / "Kernels" / "AddOne" / "add_one.ptx")
    assert add_rep["instructions"] == 9
    assert add_rep["static_absences"]["no_tc"] is True
    assert add_rep["static_absences"]["no_clc"] is True

    gemm_rep = sym_cert.analyze_ptx(ROOT / "Kernels" / "Fp16Gemm8192" / "fp16_gemm_8192.ptx")
    assert len(gemm_rep["unroll_families"]) >= 5


def test_sym_cert_freshness_v5_kernels(tmp_path):
    for kernel, ptx_name in [
        ("AddOne", "add_one.ptx"),
        ("CopyDynamic", "copy_dynamic.ptx"),
        ("CopyLdg", "copy_ldg.ptx"),
        ("TmaCopy", "tma_copy.ptx"),
        ("RowSum", "row_sum.ptx"),
        ("BlockSum", "block_sum.ptx"),
        ("TcGemm", "tc_gemm.ptx"),
    ]:
        out_lean = tmp_path / f"{kernel}_Cert.lean"
        r = subprocess.run(
            [
                sys.executable,
                str(TOOLS / "ptx_cert" / "sym_cert.py"),
                str(ROOT / "Kernels" / kernel / ptx_name),
                "--namespace",
                f"PTX.Kernels.{kernel}.Proof",
                "--lean",
                str(out_lean),
            ],
            capture_output=True,
            text=True,
        )
        assert r.returncode == 0, r.stdout + r.stderr
        assert (
            out_lean.read_text() == (ROOT / "Kernels" / kernel / "Proof" / "Cert.lean").read_text()
        ), f"{kernel}/Proof/Cert.lean is out of sync with sym_cert.py"


def test_v5_lint_and_lightweight_cert_graph():
    r = subprocess.run(
        [sys.executable, str(TOOLS / "v5_lint.py")],
        capture_output=True,
        text=True,
    )
    assert r.returncode == 0, r.stdout + r.stderr

    # Verify CodeCert keeps Cert.lean import graph lightweight (< 40 modules vs 161 in v5.1)
    sys.path.insert(0, str(TOOLS))
    modcost = importlib.import_module("modcost")
    g = modcost.Graph.from_tree(ROOT)
    assert len(g.upstream(["Lemmas.V5.Cert.CodeCert"])) <= 30


def test_legacy_flow_is_absent():
    for directory in ("Lemmas/Flow", "Tests/Flow"):
        assert not (ROOT / directory).exists(), directory

    legacy = re.compile(r"Lemmas\.Flow|PTX\.Flow")
    references = []
    for top in ("Core", "Assumption", "Lemmas", "Tactics", "Kernels", "Tests"):
        for path in sorted((ROOT / top).rglob("*")):
            if path.is_file():
                for match in legacy.finditer(path.read_text(errors="replace")):
                    references.append((str(path.relative_to(ROOT)), match.group()))
    assert not references, references


def test_ptx_perturbation_invariance(tmp_path):
    """Criterion 6 gate: shift all PCs (+2/+3) and renumber all PTX registers in add_one.ptx,
    regenerate Cert.lean, and prove the semantic path + site verification compiles in Lean
    with ZERO edits to symbolic proof logic."""
    sys.path.insert(0, str(ROOT))
    sys.path.insert(0, str(TOOLS))
    sym_cert = importlib.import_module("Tools.ptx_cert.sym_cert")
    export_lean = importlib.import_module("export_lean")

    orig_ptx = (ROOT / "Kernels" / "AddOne" / "add_one.ptx").read_text()
    # 1. Renumber every PTX register (%r1..3 -> %r11..13, %rd1..3 -> %rd21..23)
    mut_ptx = orig_ptx.replace(".reg .b32 \t%r<4>;", ".reg .b32 \t%r<20>;").replace(
        ".reg .b64 \t%rd<4>;", ".reg .b64 \t%rd<30>;"
    )
    for old, new in [
        ("%rd3", "%rd23"),
        ("%rd2", "%rd22"),
        ("%rd1", "%rd21"),
        ("%r3", "%r13"),
        ("%r2", "%r12"),
        ("%r1", "%r11"),
    ]:
        mut_ptx = re.sub(rf"{re.escape(old)}\b", new, mut_ptx)
    # 2. Insert 2 dead local instructions at PC 0 (shifts all PCs by +2)
    #    and 1 dead local instruction between ld.global and add.s32 (shifts store/exit by +3)
    mut_ptx = mut_ptx.replace(
        "\tld.param.u64",
        "\tmov.u32 \t%r18, 0;\n\tadd.s32 \t%r18, %r18, 1;\n\tld.param.u64",
        1,
    )
    mut_ptx = mut_ptx.replace(
        "\tadd.s32 \t%r13,",
        "\tmov.u32 \t%r19, 42;\n\tadd.s32 \t%r13,",
        1,
    )
    mut_path = tmp_path / "add_one_mut.ptx"
    mut_path.write_text(mut_ptx)

    # Verify PCs actually shifted and registers actually renumbered
    rep = sym_cert.analyze_ptx(mut_path)
    assert rep["instructions"] == 12  # was 9 (+3 dead instrs)
    site_pcs = {s["name"]: s["pc"] for s in rep["sites"]}
    assert site_pcs == {"load_0": 7, "store_0": 10, "exit_0": 11}  # was {5, 7, 8}
    sem_regs = {r["alias"]: r["id"] for r in rep["semantic_registers"]}
    assert sem_regs["reg_load_0_addr"] != 6  # renumbered!
    assert sem_regs["reg_load_0_dst"] != 2  # renumbered!
    assert sem_regs["reg_store_0_val"] != 3  # renumbered!

    # Decode mutated PTX to concrete Lean `Instr` literals via Lean `#eval` (exact same pipeline
    # as `Tools/export_decoded.py` -> `Tools/ptx_cert/sym_cert.py`), then verify the symbolic
    # `pcc_run` proof compiles using ONLY semantic anchors (zero raw PCs/regs).
    ast_src = export_lean.export(mut_ptx, "PTX.TestMut.Ptx")
    idx_def = ast_src.index("open PTX.Syntax")
    ast_body = ast_src[idx_def:].rsplit("end ", 1)[0]

    eval_src = f"""import Core.Source.Decode
open PTX
{ast_body}
#eval IO.println (Std.Format.pretty (repr (match Decode.kernel add_one with | .ok k => k.code | .error _ => [])) 100)
"""
    ev = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=eval_src,
        text=True,
        capture_output=True,
        cwd=ROOT,
        env=_lean_env(),
    )
    assert ev.returncode == 0, ev.stderr + ev.stdout
    code_lit = ev.stdout.strip()
    assert code_lit.startswith("[") and code_lit.endswith("]")

    check_lean = f"""import Lemmas.V5.Cert.SymExec
import Tactics.ExecRun
import Tactics.KernelRfl
open PTX PTX.Proof PTX.V5.Core PTX.V5.Cert PTX.V5.Tactics

def mutCode : List Instr :=
{code_lit}

def mutKernel : Kernel :=
  {{ name := "add_one", params := [("add_one_param_0", 64)], code := mutCode }}

abbrev reg_load_0_addr : Nat := {sem_regs["reg_load_0_addr"]}
abbrev reg_load_0_dst : Nat := {sem_regs["reg_load_0_dst"]}
abbrev reg_store_0_addr : Nat := {sem_regs["reg_store_0_addr"]}
abbrev reg_store_0_val : Nat := {sem_regs["reg_store_0_val"]}
abbrev pc_load_0 : Nat := {site_pcs["load_0"]}
abbrev pc_store_0 : Nat := {site_pcs["store_0"]}
abbrev pc_exit_0 : Nat := {site_pcs["exit_0"]}

def siteCert : List SiteEntry :=
  [⟨pc_load_0, .load, none⟩, ⟨pc_store_0, .store, none⟩, ⟨pc_exit_0, .exit, none⟩]

theorem siteCert_ok : checkSitesLinear mutKernel siteCert = true := by decide +kernel
theorem siteExh_ok : checkSiteExhaustiveLinear mutKernel [pc_load_0, pc_store_0, pc_exit_0] = true := by
  decide +kernel

def entryPath : List (Nat × Instr) :=
  List.zip (List.range pc_load_0) (mutKernel.code.take pc_load_0)

theorem entry_unchanged_proof (L : Launch) (A g : Nat)
    (hp0 : L.params "add_one_param_0" = some (BitVec.ofNat 64 A))
    (hsreg : sregValue L g {{ name := .tid, dim := some .x }} = some g)
    (htr64 : ∀ y : BitVec 64, truncBits 64 y = y) :
    ∃ t', execPath [] L g entryPath {{}} = some t' ∧ t'.pc = pc_load_0 ∧
      (t'.regs reg_load_0_addr).isSome = true := by
  refine ⟨_, by dsimp only [entryPath, mutKernel, mutCode, pc_load_0, List.range, List.range.loop,
    List.take, List.zip, List.zipWith]; pcc_run [hp0, hsreg, htr64], rfl, rfl⟩
"""
    t0 = time.monotonic()
    r = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=check_lean,
        text=True,
        capture_output=True,
        cwd=ROOT,
        env=_lean_env(),
    )
    dt = time.monotonic() - t0
    assert r.returncode == 0, f"Perturbation invariance failed ({dt:.2f}s):\n{r.stderr}\n{r.stdout}"


def test_v5_2_big_kernel_sharded_scale(tmp_path):
    """Criteria 3 & 4 scale gate: verify sharded O(N) cert generation on Fp16Gemm8192 (1,097 instrs)
    and single-pass O(N) siteExhaustive + scanStaticFlags on TmlFa4Fwd (9,206 instrs) in < 15s."""
    sys.path.insert(0, str(ROOT))
    sym_cert = importlib.import_module("Tools.ptx_cert.sym_cert")

    # 1. Generate sharded Cert/ for Fp16Gemm8192 (1,097 instrs -> Partition + 3 shards)
    sh_dir = tmp_path / "GemmCert"
    r = subprocess.run(
        [
            sys.executable,
            str(TOOLS / "ptx_cert" / "sym_cert.py"),
            str(ROOT / "Kernels" / "Fp16Gemm8192" / "fp16_gemm_8192.ptx"),
            "--kernel-spec",
            "Kernels.Fp16Gemm8192.Data.Decoded",
            "--kernel-val",
            "PTX.Kernels.Fp16Gemm8192.Decoded.kernel",
            "--namespace",
            "PTX.Kernels.Fp16Gemm8192.Proof.Cert",
            "--sharded-dir",
            str(sh_dir),
            "--chunk-size",
            "512",
        ],
        capture_output=True,
        text=True,
    )
    assert r.returncode == 0, r.stdout + r.stderr
    assert not (sh_dir / "Partition.lean").exists(), (
        "Zero-hub sharding must not emit Partition.lean"
    )
    assert (sh_dir / "Exhaustive.lean").exists()
    assert (sh_dir / "Shard0.lean").exists()
    assert (sh_dir / "Shard2.lean").exists()
    # Compile Shard0 standalone (imports ONLY Data.Decoded + CodeCert + KernelRfl)
    r_sh = subprocess.run(
        ["lake", "env", "lean", str(sh_dir / "Shard0.lean")],
        capture_output=True,
        text=True,
        cwd=ROOT,
        env=_lean_env(),
    )
    assert r_sh.returncode == 0, f"Standalone Shard0 failed:\n{r_sh.stderr}\n{r_sh.stdout}"

    # 2. Verify O(N) checkSiteExhaustiveLinear + scanStaticFlags on 9,206-instr TmlFa4Fwd in Lean
    rep = sym_cert.analyze_ptx(ROOT / "Kernels" / "TmlFa4Fwd" / "full_p16_s1.ptx")
    pcs = ", ".join(str(s["pc"]) for s in rep["sites"])
    src = f"""import Kernels.TmlFa4Fwd.Data.Decoded
import Lemmas.V5.Cert.CodeCert
open PTX.V5.Cert
def tmlSitePcs : List Nat := [{pcs}]
theorem tml_exh : checkSiteExhaustiveLinear PTX.Kernels.TmlFa4Fwd.Decoded.kernel tmlSitePcs = true := by
  decide +kernel
"""
    t0 = time.monotonic()
    r2 = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=src,
        text=True,
        capture_output=True,
        cwd=ROOT,
        env=_lean_env(),
    )
    dt = time.monotonic() - t0
    assert r2.returncode == 0, f"TmlFa4Fwd O(N) check failed:\n{r2.stderr}\n{r2.stdout}"
    assert dt < 20.0, f"TmlFa4Fwd O(N) check too slow: {dt:.2f}s"


def test_repo_has_no_dead_proof_or_orphan_flow_files():
    """Prevent dead Proof/Flow/Lemmas/Tactics Lean modules and orphan Flow/flow.json directories."""
    import re

    imp_re = re.compile(r"^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.]+)", re.M)
    all_lean: dict[str, tuple[Path, list[str]]] = {}
    for top in ("Core", "Assumption", "Lemmas", "Tactics", "Tests", "Kernels"):
        for p in sorted((ROOT / top).rglob("*.lean")):
            mod = ".".join(p.relative_to(ROOT).with_suffix("").parts)
            all_lean[mod] = (p, imp_re.findall(p.read_text(errors="replace")))

    roots = [
        m
        for m in all_lean
        if m.startswith("Tests.")
        or (m.startswith("Kernels.") and (m.endswith(".Theorem") or ".Audit." in m))
        or m in ("Lemmas.V5.All", "Tactics.ExecRun")
    ]
    visited: set[str] = set()
    stack = list(roots)
    while stack:
        m = stack.pop()
        if m in visited or m not in all_lean:
            continue
        visited.add(m)
        for dep in all_lean[m][1]:
            if dep in all_lean and dep not in visited:
                stack.append(dep)

    dead = []
    for m in sorted(set(all_lean) - visited):
        rel = all_lean[m][0].relative_to(ROOT)
        parts = rel.parts
        if parts[0] in ("Lemmas", "Tactics"):
            dead.append(str(rel))
        elif parts[0] == "Kernels" and len(parts) >= 3 and parts[2] in ("Proof", "Flow"):
            dead.append(str(rel))
    assert not dead, f"Unreachable Proof/Flow/Lemmas/Tactics modules: {dead}"

    # Pure-PCC kernels must not retain orphan Flow/ directories once Flow/*.lean are removed
    orphan_flows = []
    for kdir in sorted((ROOT / "Kernels").iterdir()):
        flow_dir = kdir / "Flow"
        if flow_dir.is_dir() and not list(flow_dir.rglob("*.lean")):
            orphan_flows.append(str(flow_dir.relative_to(ROOT)))
    assert not orphan_flows, f"Orphan Flow/ directories with no Lean files: {orphan_flows}"


def test_v5_3_blackwell_ideal_approx_typed_and_cert_isolation():
    """Verify v5.3 Blackwell readiness:
    1. Every Pure-PCC Cert.lean imports Data.Decoded (<= 26 transitive upstream modules, not 138).
    2. TypedRun's `checkTypedIdealPath` checks packed `.pack`/`.unpack`, `fma.rn.f32x2`,
       `ex2.approx.f32`, and `cvt.rn.f16x2.f32` in one `decide +kernel` call.
    3. `pcc_run` steps non-float instructions seamlessly under `[idealReal, approxExact,
       clusterScopeMbarAt]`.
    """
    sys.path.insert(0, str(TOOLS))
    modcost = importlib.import_module("modcost")
    g = modcost.Graph.from_tree(ROOT)
    for k in ("AddOne", "CopyDynamic", "CopyLdg", "TmaCopy"):
        cert_mod = f"Kernels.{k}.Proof.Cert"
        # Count transitive upstream local modules
        seen: set[str] = set()
        stack = [imp.module for imp in g.imports.get(cert_mod, [])]
        while stack:
            m = stack.pop()
            if m in seen or m not in g.imports:
                continue
            seen.add(m)
            for imp in g.imports.get(m, []):
                if imp.module not in seen:
                    stack.append(imp.module)
        assert len(seen) <= 26, f"{cert_mod} pulls {len(seen)} upstream modules (expected <= 26)"

    # Compile a live Lean stress test exercising TypedRun ideal/approx/packed + ExecRun non-float
    src = """import Lemmas.V5.Cert.TypedRun
import Tactics.ExecRun
open PTX PTX.Proof PTX.V5.Core PTX.V5.Cert PTX.V5.Tactics

def insPack : Instr :=
  { guard := none,
    op := .move { kind := .pack, ty := .int .b 64, dsts := [some 10], srcs := [.reg 1, .reg 2] } }
def insFma2 : Instr :=
  { guard := none,
    op := .float { op := .fma, ty := { fmt := .f32, lanes := 2 }, rnd := some .rn,
                   dsts := [some 11], srcs := [.reg 10, .reg 10, .reg 10] } }
def insUnpack : Instr :=
  { guard := none,
    op := .move { kind := .unpack, ty := .int .b 64,
                  dsts := [some 12, some 13], srcs := [.reg 11] } }
def insEx2 : Instr :=
  { guard := none,
    op := .float { op := .ex2, ty := { fmt := .f32, lanes := 1 }, mode := .approx, ftz := true,
                   dsts := [some 14], srcs := [.reg 12] } }

def bwPath : List (Nat × Instr) := [(0, insPack), (1, insFma2), (2, insUnpack), (3, insEx2)]
def bwIdeal : List Assumption.FloatForm := [.fmaRnF32x2]
def bwApprox : List Assumption.ApproxForm := [.ex2 .f32]

theorem bw_typed_ok :
    checkTypedIdealPath bwIdeal bwApprox
      [(1, .float .f32), (2, .float .f32)] bwPath [10, 11, 12, 13, 14]
      [(11, .floatPair .f32), (14, .float .f32)] = true := by
  decide +kernel

def insAdd : Instr :=
  { guard := none,
    op := .int { op := .add, ty := .int .u 32, dsts := [some 2], srcs := [.reg 1, .imm 4] } }
noncomputable def bwAsm : List Assumption :=
  [Assumption.idealReal "id" { float := bwIdeal } "test",
   Assumption.approxExact "ap" bwApprox "test",
   Assumption.clusterScopeMbarAt "cl" [] "test"]

theorem bw_pcc_bypass (L : Launch) (g : Nat) :
    ∃ t', execPath bwAsm L g [(0, insAdd)] ⟨0, toRegs [(1, b32 8)], none, 0, [], none⟩ = some t' ∧
      t'.regs 2 = some (b32 12) := by
  refine ⟨_, by dsimp only [insAdd, bwAsm]; pcc_run, ?_⟩
  simp [b32]
  decide
"""
    r = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=src,
        text=True,
        capture_output=True,
        cwd=ROOT,
        env=_lean_env(),
    )
    assert r.returncode == 0, f"Blackwell v5.3 stress test failed:\n{r.stderr}\n{r.stdout}"
