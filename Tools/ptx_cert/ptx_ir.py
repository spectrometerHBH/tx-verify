# SPDX-License-Identifier: Apache-2.0
"""Self-contained PTX flattening, register-ID resolution, and Decoded.lean instruction parser.

Used by `Tools/ptx_cert/sym_cert.py` with zero dependency on legacy `flow_gen.py` or
`code_table.py`.
"""

import re

EVENT_PREFIXES = (
    "ld.global",
    "ld.local",
    "ld.shared",
    "ld.acquire",
    "st.",
    "ldmatrix.",
    "stmatrix.",
    "movmatrix.",
    "mma.",
    "bar.",
    "barrier.",
    "shfl.",
    "vote.",
    "ret",
    "cp.async",
    "cp.reduce",
    "mbarrier.",
    "fence.",
    "tcgen05.",
    "clusterlaunchcontrol.",
    "setmaxnreg.",
    "elect.",
)

SPECIAL = re.compile(
    r"^%(tid|ntid|ctaid|nctaid|clusterid|nclusterid|cluster_ctaid|"
    r"cluster_nctaid|cluster_ctarank|cluster_nctarank|laneid)(\.[xyz])?$"
)


def is_event(opcode: str) -> bool:
    if opcode.startswith("ld.param"):
        return False
    if opcode.startswith("cp.async.bulk.prefetch"):
        return False
    return opcode.startswith(EVENT_PREFIXES)


def operand_text(o) -> str:
    if o.kind in ("register", "symbol", "literal"):
        return o.text
    if o.kind == "sink":
        return "_"
    inner = ",".join(operand_text(c) for c in o.children)
    if o.kind == "address":
        return f"[{inner}]"
    if o.kind == "vector":
        return "{" + inner + "}"
    if o.kind == "pair":
        return "|".join(operand_text(c) for c in o.children)
    if o.kind == "offset":
        return operand_text(o.children[0]) + o.text + operand_text(o.children[1])
    return f"{o.kind}({inner})"


def registers(o) -> list[str]:
    if o.kind == "register":
        return [] if SPECIAL.match(o.text) else [o.text]
    if o.kind == "symbol":
        return [o.text]
    return [r for c in o.children for r in registers(c)]


def scope_bindings(body, path: str):
    out = []
    for s in body:
        if s.kind != "declaration" or not s.tokens or s.tokens[0] != ".reg":
            continue
        t = s.tokens
        qualify = (lambda n: n) if path == "" else (lambda n: f"#{path}#{n}")
        if len(t) == 6 and t[3] == "<":
            out.append((t[2], int(t[4]), qualify(t[2])))
        else:
            out.extend((n, 0, qualify(n)) for n in t[2:] if n != ",")
    return out


def register_ids(function) -> dict[str, int]:
    """Register ids matching `Core/Source/Decode.lean` declaration order."""
    names = []

    def walk_scope(body, path: str):
        for i, s in enumerate(body):
            if s.kind == "declaration" and s.tokens and s.tokens[0] == ".reg":
                for _, count, target in scope_bindings([s], path):
                    names.extend([target] if count == 0 else [f"{target}{k}" for k in range(count)])
            elif s.kind == "scope":
                walk_scope(s.body, f"{path}/{i}")

    walk_scope(function.body, "")
    return {n: i for i, n in enumerate(names)}


def is_register(name: str) -> bool:
    return name.startswith("%") or name.startswith("#")


def resolve(name: str, regenv) -> str:
    for bindings in regenv:
        for pre, count, target in bindings:
            if count == 0 and name == pre:
                return target
            if count and name.startswith(pre):
                rest = name[len(pre) :]
                if (
                    rest.isdigit()
                    and (rest == "0" or not rest.startswith("0"))
                    and int(rest) < count
                ):
                    return target + rest
    return name


def _count_instructions(body) -> int:
    total = 0
    for s in body:
        if s.kind == "instruction":
            total += 1
        elif s.kind == "scope":
            total += _count_instructions(s.body)
    return total


def flatten(function) -> list[dict]:
    """Flatten PTX function instructions in decoder order with resolved branch targets."""
    instrs = []
    tables = {}

    def collect(body, scopes, path: str, regenv):
        labels = {}
        count = len(instrs)
        pending = []
        for s in body:
            if s.kind == "label":
                pending.append(s.text)
            elif s.kind == "instruction":
                for name in pending:
                    labels[name] = count
                pending = []
                count += 1
            elif s.kind == "scope":
                for name in pending:
                    labels[name] = count
                pending = []
                count += _count_instructions(s.body)
        for name in pending:
            labels[name] = count
        env = [labels] + scopes
        renv = [scope_bindings(body, path)] + regenv
        for i, s in enumerate(body):
            if s.kind == "directive" and s.tokens and s.tokens[0] == ".branchtargets":
                prev = body[i - 1] if i > 0 else None
                if prev is None or prev.kind != "label":
                    raise ValueError(".branchtargets without a table label")
                names = [t for t in s.tokens[1:] if t != ","]
                tables[prev.text] = [next(scope[n] for scope in env if n in scope) for n in names]
        for i, s in enumerate(body):
            if s.kind == "instruction":
                instrs.append((s, env, renv))
            elif s.kind == "scope":
                collect(s.body, env, f"{path}/{i}", renv)

    collect(function.body, [], "", [])
    declared = set(register_ids(function))
    out = []
    for pc, (s, env, renv) in enumerate(instrs):
        target = None
        if s.opcode.split(".")[0] == "bra":
            name = s.operands[0].text
            target = next(scope[name] for scope in env if name in scope)
        table = None
        if s.opcode.split(".")[0] == "brx":
            table = tables[s.operands[1].text]
        guard = None
        if s.predicate:
            guard = {"register": resolve(s.predicate, renv), "negated": s.negated}
        writes, reads = [], []
        ops = s.operands
        if table is not None:
            reads = registers(ops[0])
        elif ops and not is_event(s.opcode) and s.opcode.split(".")[0] not in ("bra", "prefetch"):
            writes = registers(ops[0])
            reads = [r for o in ops[1:] for r in registers(o)]
        elif ops:
            reads = [r for o in ops for r in registers(o)]
            if (
                s.opcode.startswith(
                    (
                        "mbarrier.try_wait",
                        "ld.",
                        "tcgen05.ld",
                        "elect",
                        "shfl",
                        "vote",
                        "mbarrier.arrive",
                        "clusterlaunchcontrol.query",
                        "ldmatrix.",
                        "movmatrix.",
                        "mma.",
                    )
                )
                and ops[0].kind != "address"
            ):
                writes = registers(ops[0])
                reads = [r for o in ops[1:] for r in registers(o)]
        writes = [n for n in (resolve(r, renv) for r in writes) if is_register(n) or n in declared]
        reads = [n for n in (resolve(r, renv) for r in reads) if is_register(n) or n in declared]
        out.append(
            {
                "pc": pc,
                "opcode": s.opcode,
                "operands": [operand_text(o) for o in ops],
                "guard": guard,
                "event": is_event(s.opcode),
                "target": target,
                "table": table,
                "writes": writes,
                "reads": reads,
            }
        )
    return out


def decoded_items(text: str) -> list[str]:
    """Extract `Instr` terms from `Data/Decoded.lean` `def codeN : List Instr := [...]` lists."""
    out = []
    text = re.sub(r"--[^\n]*", "", text)
    text = re.sub(r"\\\n\s*", "", text)
    starts = r"^def code\d+ : List Instr :=\n\[|^\s*code := \["
    for m in re.finditer(starts, text, re.M):
        i, depth, start = m.end(), 0, m.end()
        while True:
            c = text[i]
            if c in "([{⟨":
                depth += 1
            elif c in ")]}⟩":
                if depth == 0:
                    out.append(text[start:i].strip())
                    break
                depth -= 1
            elif c == "," and depth == 0:
                out.append(text[start:i].strip())
                start = i + 1
            i += 1
    return [re.sub(r"\s+", " ", x) for x in out if x]
