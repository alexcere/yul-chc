#!/usr/bin/env python3
"""Counterexample extraction for yul-chc.

Given the specialized CHCs in SMT-LIBv2 (FILE.t.smt2, produced by
`transform --map2smtInt FILE.t.pl`), this script
  1. asks Z3 (Spacer) for satisfiability; if the CHCs are unsat, the property
     is violated and Z3 returns a refutation (a hyper-resolution derivation of
     `false` made of ground atoms newK(c1,...,cn));
  2. maps every ground atom back to the Yul program using the map
     FILE.t.pl-cexmap.pl written by the transformer: each new predicate newK
     stands for reachable(cf(cmd(Label,Cmd),Env1), cf(...,Env2)), and each of
     its arguments is a Yul location (local variable vN, storage slot, memory
     location or EVM global) of the entry (Env1) or exit (Env2) environment;
  3. prints a summary of the counterexample: the failure, the function called
     and its arguments, the EVM variables and the storage at the beginning of
     the call (and at the end, for an invariant violation). With --trace, it
     prints instead the sequence of Yul blocks with the values of the Yul
     locations. All values are printed in hexadecimal.

The Solidity source (--sol, by default FILE.sol next to FILE.t.smt2) gives the
names of the functions, parameters and state variables (`solc --standard-json`,
outputs `ast` and `storageLayout`), and the line of the assert. The Yul CFG
(--cfg, by default FILE_intermediate.json) gives the parameters of the Yul
functions.

Usage:
  python3 scripts/cex.py FILE.t.smt2 [--map FILE.t.pl-cexmap.pl] [--sol FILE.sol]
                         [--cfg FILE_intermediate.json] [--timeout SECONDS]
                         [--trace [--full] [--all]] [--json]
"""

import argparse
import json
import os
import re
import subprocess
import sys

# ------------------------------------------------------------------------------
# A tiny reader for the (flat) Prolog facts in FILE.t.pl-cexmap.pl
# ------------------------------------------------------------------------------

_TOKEN = re.compile(r"""
    \s*(?:
      (?P<qatom>'(?:[^'\\]|\\.|'')*')       |
      (?P<num>0x[0-9a-fA-F]+|0'.|\d+(?:\.\d+)?(?:[eE][+-]?\d+)?) |
      (?P<name>[a-z][A-Za-z0-9_]*)          |
      (?P<var>[A-Z_][A-Za-z0-9_]*)          |
      (?P<punct>[()\[\],|])                 |
      (?P<sym>[-+*/\\^<>=~:.?@#&$]+)
    )""", re.VERBOSE)


class Term:
    """A Prolog compound term (functor/args); atoms are str, numbers int."""
    __slots__ = ("functor", "args")

    def __init__(self, functor, args):
        self.functor, self.args = functor, args

    def __repr__(self):
        return f"{self.functor}({', '.join(map(show_term, self.args))})"


class Var:
    __slots__ = ("name",)

    def __init__(self, name):
        self.name = name


def show_term(t):
    """Render a parsed term in a compact, Yul-like form."""
    if isinstance(t, Term):
        if t.functor == "-" and len(t.args) == 2:
            return f"{show_term(t.args[0])}-{show_term(t.args[1])}"
        return f"{t.functor}({', '.join(show_term(a) for a in t.args)})"
    if isinstance(t, list):
        return "[" + ", ".join(show_term(a) for a in t) + "]"
    if isinstance(t, Var):
        return "_"
    if isinstance(t, int):
        return hex(t) if t > 0xffff else str(t)
    return str(t)


def _tokenize(text):
    pos, toks = 0, []
    while pos < len(text):
        m = _TOKEN.match(text, pos)
        if not m or m.end() == pos:
            if text[pos:].strip() == "":
                break
            raise ValueError(f"cannot tokenize at: {text[pos:pos+40]!r}")
        pos = m.end()
        kind = m.lastgroup
        val = m.group(kind)
        if kind == "qatom":
            val = val[1:-1].replace("''", "'").replace("\\'", "'").replace("\\\\", "\\")
            kind = "name"
        elif kind == "num":
            if val.startswith("0'"):
                val = ord(val[2])
            elif val.startswith("0x"):
                val = int(val, 16)
            else:
                val = float(val) if "." in val or "e" in val.lower() else int(val)
        toks.append((kind, val))
    return toks


class _Parser:
    def __init__(self, toks):
        self.toks, self.i = toks, 0

    def peek(self):
        return self.toks[self.i] if self.i < len(self.toks) else (None, None)

    def next(self):
        tok = self.peek()
        self.i += 1
        return tok

    def expect(self, val):
        tok = self.next()
        if tok[1] != val:
            raise ValueError(f"expected {val!r}, got {tok!r}")

    def term(self):
        left = self.primary()
        # the only infix operator occurring in the map is '-' (Side-Location)
        while self.peek() == ("sym", "-"):
            self.next()
            left = Term("-", [left, self.primary()])
        return left

    def primary(self):
        kind, val = self.next()
        if kind == "sym" and val == "-" and self.peek()[0] == "num":
            return -self.next()[1]
        if kind == "num":
            return val
        if kind == "var":
            return Var(val)
        if kind == "punct" and val == "[":
            items = []
            if self.peek() == ("punct", "]"):
                self.next()
                return items
            while True:
                items.append(self.term())
                kind, val = self.next()
                if val == "]":
                    return items
                if val == "|":          # partial list: keep the known prefix
                    self.term()
                    self.expect("]")
                    return items
                if val != ",":
                    raise ValueError(f"bad list separator {val!r}")
        if kind == "punct" and val == "(":
            t = self.term()
            # ','/2 terms (e.g. environments (D,M,S)) become tuples
            items = [t]
            while self.peek() == ("punct", ","):
                self.next()
                items.append(self.term())
            self.expect(")")
            return items[0] if len(items) == 1 else Term(",", items)
        if kind in ("name", "sym"):
            if self.peek() == ("punct", "("):
                self.next()
                args = [self.term()]
                while self.peek() == ("punct", ","):
                    self.next()
                    args.append(self.term())
                self.expect(")")
                return Term(val, args)
            return val
        raise ValueError(f"unexpected token {(kind, val)!r}")


def read_facts(path):
    """Read the facts of a Prolog file (one clause per line, no rules)."""
    facts = []
    with open(path) as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith("%"):
                continue
            if line.endswith("."):
                line = line[:-1]
            facts.append(_Parser(_tokenize(line)).term())
    return facts


class CexMap:
    """Map from new predicates to Yul labels/commands and argument locations."""

    def __init__(self, path):
        self.defs, self.args = {}, {}
        for f in read_facts(path):
            if not isinstance(f, Term):
                continue
            if f.functor == "cex_def":
                pred, arity, l1, c1, l2, c2 = f.args
                self.defs[pred] = dict(arity=arity, entry=l1, cmd=c1, exit=l2, exit_cmd=c2)
            elif f.functor == "cex_arg":
                pred, idx, locs = f.args
                self.args.setdefault(pred, {})[idx] = [
                    (loc.args[0], loc.args[1]) for loc in locs
                    if isinstance(loc, Term) and loc.functor == "-"]


def loc_name(loc):
    """Human-readable name of a Yul location glb(K) | mem(K) | stk(Id)."""
    if isinstance(loc, Term) and len(loc.args) == 1:
        k = loc.args[0]
        if loc.functor == "stk":
            return show_term(k)
        if loc.functor == "mem":
            return f"mem[{hex(k) if isinstance(k, int) else show_term(k)}]"
        if loc.functor == "glb":
            if isinstance(k, int):
                return f"storage[{hex(k)}]"
            if isinstance(k, Term) and k.functor == "cd":       # symbolic calldata word
                return f"calldata[{show_term(k.args[0])}]"
            if k == "cd_size":
                return "calldatasize"
            return show_term(k)
    return show_term(loc)


# ------------------------------------------------------------------------------
# Solving and refutation extraction
# ------------------------------------------------------------------------------

# Z3 preprocessing steps that would inline, slice or change the arity of the
# predicates; they are disabled so that the refutation mentions every newK
# with all its arguments.
Z3_XFORM_OFF = [
    "xform.slice", "xform.inline_linear", "xform.inline_eager",
    "xform.compress_unbound", "xform.coalesce_rules",
    "xform.tail_simplifier_pve", "xform.subsumption_checker",
]


def z3_value(e):
    import z3
    if z3.is_int_value(e):
        return e.as_long()
    if z3.is_rational_value(e):
        return f"{e.numerator_as_long()}/{e.denominator_as_long()}"
    if z3.is_true(e):
        return True
    if z3.is_false(e):
        return False
    return str(e)


def _uninterpreted_atoms(e):
    import z3
    conj = e.children() if z3.is_and(e) else [e]
    return [a for a in conj if z3.is_app(a) and a.decl().kind() == z3.Z3_OP_UNINTERPRETED]


def source_body_orders(clauses):
    """(head, sorted body preds) -> body preds in the order of the input file.

    Z3 stores rule bodies in its own order (in practice reversed), so the
    premises of a hyper-resolution step are re-sorted using the source rules,
    in which the body follows the execution order (callee summaries first,
    then the continuation of the current frame)."""
    import z3
    orders = {}
    for f in clauses:
        r = f.body() if z3.is_quantifier(f) else f
        if not z3.is_implies(r):
            continue
        head, body = r.arg(1), r.arg(0)
        if not z3.is_app(head) or z3.is_false(head):
            continue
        names = [a.decl().name() for a in _uninterpreted_atoms(body)]
        orders.setdefault((head.decl().name(), tuple(sorted(names))), names)
    return orders


def _run_solver(cmd, timeout):
    """Run a solver command line; return 'sat', 'unsat' or None."""
    try:
        out = subprocess.run(cmd, capture_output=True, text=True,
                             timeout=timeout or None).stdout
    except (OSError, subprocess.TimeoutExpired):
        return None
    for line in reversed(out.splitlines()):
        line = line.strip()
        if line in ("sat", "unsat"):
            return line
    return None


def check_sat(smt2, timeout):
    """'sat', 'unsat' or 'unknown', trying the z3 executable, then Eldarica (eld),
    then the Z3 Python bindings. The executables are tried first: on these
    instances the z3 executable is often much faster than the bindings, and
    Eldarica succeeds on some instances on which Spacer diverges."""
    import shutil
    for cmd in (["z3", smt2], ["eld", smt2]):
        if shutil.which(cmd[0]):
            res = _run_solver(cmd, timeout)
            if res:
                return res
    import z3
    s0 = z3.SolverFor("HORN")
    if timeout:
        s0.set("timeout", int(timeout * 1000))
    s0.add(z3.parse_smt2_file(smt2))
    return str(s0.check())


def z3_refutation(smt2, timeout, fun_of=lambda pred: None):
    """Return ('sat'|'unsat'|'unknown', [(depth, pred, [values])] in execution order).

    depth is the nesting level of function calls: a premise whose Yul block
    (fun_of) belongs to a different function than its parent is the summary of
    a call, and it is one level deeper than the clause that performs the call."""
    import z3
    # 1) satisfiability, with the solvers' default settings (much faster on sat
    #    instances: proofs and disabled preprocessing are only needed to build
    #    a counterexample)
    res = check_sat(smt2, timeout)
    if res != "unsat":
        return res, []
    # 2) unsat: solve again, in a context with proofs enabled, to get the refutation
    ctx = z3.Context(proof=True)
    s = z3.SolverFor("HORN", ctx=ctx)
    for opt in Z3_XFORM_OFF:
        s.set(opt, False)
    if timeout:
        s.set("timeout", int(timeout * 1000))
    clauses = z3.parse_smt2_file(smt2, ctx=ctx)
    orders = source_body_orders(clauses)
    s.add(clauses)
    if s.check() != z3.unsat:
        # Z3 did not reproduce the refutation within the timeout (with proofs and
        # without preprocessing it can be much slower): ask Eldarica for it
        steps = eld_refutation(smt2, timeout, orders, fun_of)
        return ("unsat", steps) if steps is not None else ("unknown", [])

    steps = []

    def is_proof(e):
        return e.sort().name() == "Proof"

    def concl_name(q):
        c = q.children()[-1]
        return c.decl().name() if z3.is_app(c) else ""

    def in_source_order(head, premises):
        names = [concl_name(q) for q in premises]
        order = orders.get((head, tuple(sorted(names))))
        if order is None:
            return premises
        pool, out = list(premises), []
        for n in order:
            q = next(q for q in pool if concl_name(q) == n)
            pool.remove(q)
            out.append(q)
        return out

    def walk(p, depth):
        # Pre-order. The conclusion newK(...) of a hyper-resolution step stands
        # for "the error is reachable from the configuration of newK", and its
        # premises are the subsequent segments of the execution. Hence the
        # pre-order visit gives the execution order.
        ch = p.children()
        if not ch:
            return
        concl = ch[-1]
        premises = [q for q in ch[:-1] if is_proof(q) and q.decl().name() != "asserted"]
        head = concl.decl().name() if z3.is_app(concl) else ""
        if p.decl().name() == "hyper-res" and z3.is_app(concl) and not z3.is_false(concl):
            steps.append((depth, head, [z3_value(a) for a in concl.children()]))
        parent = fun_of(head)
        for q in in_source_order(head, premises):
            child = fun_of(concl_name(q))
            walk(q, depth + (1 if parent and child and child != parent else 0))

    walk(s.proof(), 0)
    return "unsat", steps


_ELD_LINE = re.compile(r"^\s*(\d+):\s*(.*?)(?:\s*->\s*([\d,\s]+))?\s*$")


def eld_refutation(smt2, timeout, orders, fun_of):
    """The refutation computed by Eldarica (eld -cex), in the same form as
    z3_refutation, or None. Eldarica prints the derivation of false as numbered
    nodes "i: atom -> children"; it is walked like the Z3 proof."""
    import shutil
    if not shutil.which("eld"):
        return None
    try:
        out = subprocess.run(["eld", "-cex", smt2], capture_output=True, text=True,
                             timeout=timeout or None).stdout
    except (OSError, subprocess.TimeoutExpired):
        return None
    lines = out.splitlines()
    if not lines or lines[0].strip() != "unsat":
        return None
    nodes = {}
    for line in lines[1:]:
        m = _ELD_LINE.match(line)
        if not m:
            continue
        atom, kids = m.group(2), m.group(3)
        am = re.match(r"^([^(\s]+)(?:\((.*)\))?$", atom)
        if not am:
            continue
        vals = [int(v) for v in am.group(2).split(",")] if am.group(2) else []
        children = [int(k) for k in kids.split(",") if k.strip()] if kids else []
        nodes[int(m.group(1))] = (am.group(1), vals, children)
    if 0 not in nodes:
        return None

    steps = []

    def walk(i, depth):
        name, vals, children = nodes[i]
        if name not in ("FALSE", "false"):
            steps.append((depth, name, vals))
        names = [nodes[c][0] for c in children]
        order = orders.get((name, tuple(sorted(names))))
        if order is not None:
            pool, ordered = list(children), []
            for n in order:
                c = next(c for c in pool if nodes[c][0] == n)
                pool.remove(c)
                ordered.append(c)
            children = ordered
        parent = fun_of(name)
        for c in children:
            child = fun_of(nodes[c][0])
            walk(c, depth + (1 if parent and child and child != parent else 0))

    walk(0, 0)
    return steps


# ------------------------------------------------------------------------------
# Solidity and Yul CFG information
# ------------------------------------------------------------------------------

def _line_of(src_field, text):
    start = int(src_field.split(":")[0])
    return text[:start].count(b"\n") + 1


def solidity_info(sol, solc):
    """Functions (by AST id), state variables (by slot) of a Solidity file, from
    `solc --standard-json` with the outputs ast and storageLayout.

    funcs: id -> dict(name, kind, line, params [(name, type)], asserts [line])
    storage: contract name -> {slot: [variable names]}"""
    info = {"file": os.path.basename(sol), "funcs": {}, "storage": {}}
    name = os.path.basename(sol)
    inp = {"language": "Solidity", "sources": {name: {"urls": [name]}},
           "settings": {"outputSelection": {"*": {"*": ["storageLayout"], "": ["ast"]}}}}
    try:
        out = subprocess.run([solc, "--standard-json", "--allow-paths", "."],
                             input=json.dumps(inp), capture_output=True, text=True,
                             cwd=os.path.dirname(os.path.abspath(sol)) or ".").stdout
        d = json.loads(out)
    except (OSError, ValueError) as e:
        print(f"warning: cannot run {solc} on {sol}: {e}", file=sys.stderr)
        return None
    errors = [e for e in d.get("errors", []) if e.get("severity") == "error"]
    if errors or "sources" not in d:
        print(f"warning: {solc} failed on {sol}: "
              f"{errors[0].get('message') if errors else 'no output'}", file=sys.stderr)
        return None
    with open(sol, "rb") as f:
        text = f.read()
    for src in d["sources"].values():
        stack = [src.get("ast", {})]
        while stack:
            n = stack.pop()
            if isinstance(n, list):
                stack.extend(n)
                continue
            if not isinstance(n, dict):
                continue
            if n.get("nodeType") in ("FunctionDefinition", "ModifierDefinition"):
                params = [(p.get("name", ""), p.get("typeDescriptions", {}).get("typeString", ""))
                          for p in n.get("parameters", {}).get("parameters", [])]
                asserts = []
                body = [n.get("body")]
                while body:
                    b = body.pop()
                    if isinstance(b, list):
                        body.extend(b)
                    elif isinstance(b, dict):
                        e = b.get("expression")
                        if b.get("nodeType") == "FunctionCall" and isinstance(e, dict) \
                                and e.get("nodeType") == "Identifier" and e.get("name") == "assert":
                            asserts.append(_line_of(b["src"], text))
                        body.extend(b.values())
                info["funcs"][n["id"]] = dict(
                    name=n.get("name") or n.get("kind", ""), kind=n.get("kind", "modifier"),
                    line=_line_of(n["src"], text), params=params, asserts=sorted(asserts))
            stack.extend(n.values())
    for contracts in d.get("contracts", {}).values():
        for cname, outs in contracts.items():
            slots = {}
            for v in (outs.get("storageLayout") or {}).get("storage", []):
                slots.setdefault(int(v["slot"]), []).append(v["label"])
            info["storage"][cname] = slots
    return info


_YUL_FUN = re.compile(r"^(?:subO_|obj_)?(?P<kind>external_fun|fun|modifier|constructor)_"
                      r"(?P<name>.+?)(?:_(?P<id>\d+))?(?:_inner)?$")


def solidity_function(yul_fun, info):
    """The Solidity function (dict of solidity_info) of a Yul function name such
    as subO_fun_offer_84: by name, using the AST id only to choose among
    functions with the same name (the ids depend on the solc version)."""
    m = _YUL_FUN.match(yul_fun or "")
    if not m or not info:
        return None
    name, fid = m.group("name"), m.group("id")
    if m.group("kind") == "constructor":
        cands = [f for f in info["funcs"].values() if f["kind"] == "constructor"]
    else:
        cands = [f for f in info["funcs"].values() if f["name"] == name]
    if fid and int(fid) in info["funcs"] and info["funcs"][int(fid)] in cands:
        return info["funcs"][int(fid)]
    return cands[0] if len(cands) == 1 else None


def yul_cfg_info(path):
    """(contract name, {Yul function name: [argument variables]}) from the CFG
    JSON; the names get the prefixes of the facts (subO_ deployed, obj_ creation)."""
    try:
        with open(path) as f:
            d = json.load(f)
    except (OSError, ValueError):
        return None, {}
    key, cfg = next(iter(d.items()))
    args = {}

    def walk(obj, prefix):
        for fname, fdata in obj.get("functions", {}).items():
            args[prefix + fname] = fdata.get("arguments", [])

    for k, v in cfg.items():
        if k == "subObjects" and isinstance(v, dict):
            for sk, sv in v.items():
                if isinstance(sv, dict) and sk.endswith("_deployed"):
                    walk(sv, "subO_")
        elif isinstance(v, dict):
            walk(v, "obj_")
    return key.split(":")[-1], args


# ------------------------------------------------------------------------------
# Main
# ------------------------------------------------------------------------------

def loc_key(loc):
    """A Yul location as a tuple: ('glb', K) | ('cd', N) | ('mem', K) | ('stk', V)."""
    if isinstance(loc, Term) and len(loc.args) == 1:
        k = loc.args[0]
        if loc.functor == "glb" and isinstance(k, Term) and k.functor == "cd":
            return ("cd", k.args[0])
        return (loc.functor, k)
    return ("other", show_term(loc))


def build_trace(steps, cmap):
    """Join the ground atoms of the refutation with the counterexample map."""
    trace = []
    for depth, pred, vals in steps:
        d = cmap.defs.get(pred)
        if d is None:          # e.g. incorrect, query!0: not introduced by the VCG
            continue
        if d["arity"] != len(vals):
            print(f"warning: arity mismatch for {pred}: map {d['arity']}, solver {len(vals)}",
                  file=sys.stderr)
        entry, exit_, aux, local = {}, {}, {}, set()
        raw_in, raw_out = {}, {}
        for i, v in enumerate(vals, start=1):
            locs = cmap.args.get(pred, {}).get(i, [])
            if not locs:
                aux[f"#{i}"] = v
            for side, loc in locs:
                name = loc_name(loc)
                (entry if side == "in" else exit_)[name] = v
                (raw_in if side == "in" else raw_out)[loc_key(loc)] = v
                if isinstance(loc, Term) and loc.functor == "stk":
                    local.add(name)
        trace.append(dict(depth=depth, pred=pred, label=d["entry"], cmd=show_term(d["cmd"]),
                          exit_label=d["exit"], exit_cmd=show_term(d["exit_cmd"]),
                          entry=entry, exit=exit_, aux=aux, locals=sorted(local),
                          raw_in=raw_in, raw_out=raw_out))
    return trace


def changed_values(trace):
    """For each step, the entry values that changed w.r.t. the previous step.

    Globals (storage, memory, EVM variables) are compared with their last
    printed value; local Yul variables with the previous step of the same
    function frame (a new frame starts when the depth increases)."""
    glb, frames, out = {}, [], []
    for st in trace:
        d = st["depth"]
        del frames[d + 1:]
        while len(frames) <= d:
            frames.append(None)
        prev_frame = frames[d]
        same_fun = prev_frame is not None and \
            _function_of(prev_frame[0]) == _function_of(st["label"])
        loc = prev_frame[1] if same_fun else {}
        ch, local = {}, set(st["locals"])
        for k, v in st["entry"].items():
            ref = loc if k in local else glb
            if k not in ref or ref[k] != v:
                ch[k] = v
            ref[k] = v
        frames[d] = (st["label"], loc)
        # values at the exit of the segment that differ from the entry ones
        ex = {k: v for k, v in st["exit"].items() if st["entry"].get(k) != v}
        out.append((ch, ex))
    return out


_BLOCK = re.compile(r"_(?:Block\d+(?:_\d+)*|ret)$")


def _function_of(label):
    return _BLOCK.sub("", str(label))


def fmt_value(v):
    """Values are printed in hexadecimal."""
    if isinstance(v, bool):
        return str(v).lower()
    if isinstance(v, int):
        return hex(v)
    return str(v)


def fmt_vals(vals):
    return " ".join(f"{k}={fmt_value(v)}" for k, v in vals.items())


# ------------------------------------------------------------------------------
# Summary
# ------------------------------------------------------------------------------

PANICS = {0x01: "assertion failed", 0x11: "arithmetic overflow or underflow",
          0x12: "division or modulo by zero", 0x21: "invalid enum conversion",
          0x22: "invalid storage byte array", 0x31: "pop on an empty array",
          0x32: "array index out of bounds", 0x41: "out of memory",
          0x51: "call to a zero-initialized function"}

_DYNAMIC = re.compile(r"\[\]|^string|^bytes( |$)|mapping")


def _sol_where(f, info):
    return f"{f['name']} [{info['file']}:{f['line']}]" if f and info else None


def build_summary(trace, sol, yul_args, contract):
    """The failure, the call and its arguments, the EVM variables and the
    storage at the beginning of the call (and at the end of the trace)."""
    last = trace[-1]
    sfun = lambda st: solidity_function(_function_of(st["label"]), sol)  # noqa: E731

    # the call: the first step in the deployed code (after the deployment, if any)
    call = next((st for st in trace if str(st["label"]).startswith("subO_")), trace[0])
    call_fun = _function_of(call["label"])
    call_sol = sfun(call)

    # the failure: the last segment of the trace ends at the error configuration
    m = re.search(r"panic_error_0x([0-9a-fA-F]+)", str(last["exit_label"]))
    if m:
        code = int(m.group(1), 16)
        kind = f"{PANICS.get(code, 'panic')} (panic 0x{code:02x})"
    elif str(last["exit_label"]) == "tx_end" or "return" in last["exit_cmd"] \
            or str(last["exit_label"]).endswith("_ret"):
        kind = f"invariant violated when {call_sol['name'] if call_sol else call_fun} returns"
        code = None
    else:
        kind = f"error configuration {last['exit_label']}: {last['exit_cmd']}"
        code = None
    # the innermost Solidity function on the path to the error
    fail_sol, fail_fun = None, None
    for st in reversed(trace):
        f = sfun(st)
        if f:
            fail_sol, fail_fun = f, _function_of(st["label"])
            break
    if fail_fun is None:
        fail_fun = _function_of(last["label"])
    where = _sol_where(fail_sol, sol) or fail_fun
    assert_lines = fail_sol["asserts"] if (fail_sol and code == 0x01) else []

    # arguments
    args = []
    params = call_sol["params"] if call_sol else []
    if call_fun.startswith("subO_external_fun_"):
        # symbolic calldata: parameter i is the word at offset 4 + 32*i
        n = len(params) if call_sol else len([k for k in call["raw_in"] if k[0] == "cd"]) - 1
        for i in range(max(n, 0)):
            pname, ptype = params[i] if i < len(params) else (f"arg{i}", "")
            v = call["raw_in"].get(("cd", 4 + 32 * i))
            note = " (dynamic type: offset word)" if _DYNAMIC.search(ptype) else ""
            args.append((pname or f"arg{i}", ptype, v, note))
    else:
        for i, var in enumerate(yul_args.get(call_fun, [])):
            pname, ptype = params[i] if i < len(params) else (var, "")
            args.append((pname or var, ptype, call["raw_in"].get(("stk", var)), ""))

    # EVM variables and storage at the beginning of the call, and at the end
    env = {k[1]: v for k, v in call["raw_in"].items()
           if k[0] == "glb" and isinstance(k[1], str) and k[1] != "cd_size"}
    st_in = {k[1]: v for k, v in call["raw_in"].items()
             if k[0] == "glb" and isinstance(k[1], int)}
    st_end = {k[1]: v for k, v in last["raw_in"].items() if k[0] == "glb" and isinstance(k[1], int)}
    st_end.update({k[1]: v for k, v in last["raw_out"].items()
                   if k[0] == "glb" and isinstance(k[1], int)})
    names = (sol or {}).get("storage", {})
    slots = names.get(contract) or {k: v for c in names.values() for k, v in c.items()}
    storage = [dict(slot=k, variables=slots.get(k, []), entry=st_in.get(k), end=st_end.get(k))
               for k in sorted(set(st_in) | set(st_end))]
    return dict(failure=kind, panic=code, function=fail_fun,
                solidity=_sol_where(fail_sol, sol),
                assert_lines=assert_lines, where=where,
                call=call_fun, call_solidity=_sol_where(call_sol, sol),
                arguments=[dict(name=a, type=t, value=v, note=n) for a, t, v, n in args],
                environment=env, storage=storage, show_end=code is None)


def print_summary(sm, sol):
    print("unsat: the property is violated.\n")
    w = 13
    print(f"{'Failure':{w}}{sm['failure']}")
    print(f"{'':{w}}in {sm['where']}")
    if sm["assert_lines"]:
        f = sol["file"] if sol else ""
        lines = ", ".join(str(n) for n in sm["assert_lines"])
        if len(sm["assert_lines"]) == 1:
            print(f"{'':{w}}assert at {f}:{lines}")
        else:
            print(f"{'':{w}}one of the asserts at {f}:{lines}")
    print(f"{'Call':{w}}{sm['call_solidity'] or sm['call']}")
    if sm["arguments"]:
        for i, a in enumerate(sm["arguments"]):
            t = f"{a['type']} " if a["type"] else ""
            print(f"{'Arguments' if i == 0 else '':{w}}{t}{a['name']} = "
                  f"{fmt_value(a['value']) if a['value'] is not None else '?'}{a['note']}")
    else:
        print(f"{'Arguments':{w}}(none)")
    env = "  ".join(f"{k} = {fmt_value(v)}" for k, v in sm["environment"].items())
    print(f"{'Environment':{w}}{env or '(none)'}")
    if not sm["storage"]:
        print(f"{'Storage':{w}}(no storage slot is tracked)")
        return
    rows = [(hex(s["slot"]), ", ".join(s["variables"]) or "-", fmt_value(s["entry"]),
             fmt_value(s["end"]) if sm["show_end"] else "") for s in sm["storage"]]
    head = ("slot", "variable", "entry", "end" if sm["show_end"] else "")
    widths = [max(len(r[i]) for r in rows + [head]) for i in range(4)]
    for i, r in enumerate([head] + rows):
        line = "  ".join(c.ljust(widths[j]) for j, c in enumerate(r)).rstrip()
        if sm["show_end"] and i > 0 and r[2] != r[3]:
            line += "   (changed)"
        print(f"{'Storage' if i == 0 else '':{w}}{line}")


# ------------------------------------------------------------------------------
# Main
# ------------------------------------------------------------------------------

def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("smt2", help="specialized CHCs (FILE.t.smt2)")
    ap.add_argument("--map", help="counterexample map (default: FILE.t.pl-cexmap.pl)")
    ap.add_argument("--sol", help="Solidity source (default: FILE.sol, if it exists)")
    ap.add_argument("--solc", default="solc", help="solc executable (default: solc)")
    ap.add_argument("--cfg", help="Yul CFG JSON (default: FILE_intermediate.json or FILE.json)")
    ap.add_argument("--timeout", type=float, default=0, help="solver timeout in seconds")
    ap.add_argument("--json", action="store_true", help="print the summary and the trace as JSON")
    ap.add_argument("--trace", action="store_true",
                    help="print the Yul trace instead of the summary")
    ap.add_argument("--full", action="store_true",
                    help="with --trace: print the whole state at each step "
                         "(default: changed values only)")
    ap.add_argument("--all", action="store_true",
                    help="with --trace: also print arguments that are not Yul locations")
    a = ap.parse_args()

    base = re.sub(r"\.t\.smt2$|\.smt2$", "", a.smt2)
    cmap_path = a.map or re.sub(r"\.smt2$", ".pl", a.smt2) + "-cexmap.pl"
    if not os.path.exists(cmap_path):
        sys.exit(f"error: counterexample map {cmap_path} not found "
                 f"(re-run the transformation with the current transformer)")
    cmap = CexMap(cmap_path)

    def fun_of(pred):
        d = cmap.defs.get(pred)
        return _function_of(d["entry"]) if d else None

    result, steps = z3_refutation(a.smt2, a.timeout, fun_of)
    if result != "unsat":
        msg = {"sat": "sat: the property holds, no counterexample",
               "unknown": "unknown: the solver gave up (timeout or incompleteness)"}
        if a.json:
            print(json.dumps({"result": result, "summary": None, "trace": []}))
        else:
            print(msg.get(result, result))
        return

    trace = build_trace(steps, cmap)
    sol_path = a.sol or (base + ".sol" if os.path.exists(base + ".sol") else None)
    sol = solidity_info(sol_path, a.solc) if sol_path else None
    cfg_path = a.cfg or next((p for p in (base + "_intermediate.json", base + ".json")
                              if os.path.exists(p)), None)
    contract, yul_args = yul_cfg_info(cfg_path) if cfg_path else (None, {})
    if not cfg_path:
        print("warning: no Yul CFG JSON found (--cfg): arguments are not named",
              file=sys.stderr)
    for st in trace:
        f = solidity_function(_function_of(st["label"]), sol)
        st["solidity"] = _sol_where(f, sol)
    summary = build_summary(trace, sol, yul_args, contract) if trace else None

    if a.json:
        for st in trace:
            st.pop("raw_in", None)
            st.pop("raw_out", None)
        print(json.dumps({"result": "unsat", "summary": summary, "trace": trace},
                         default=str, indent=2))
        return

    if not a.trace:
        if summary:
            print_summary(summary, sol)
        else:
            print("unsat: the property is violated (empty trace).")
        return

    print("unsat: the property is violated. Counterexample (Yul trace):")
    for n, (st, (ch, ex)) in enumerate(zip(trace, changed_values(trace)), start=1):
        ind = "    " * st["depth"]
        sl = f"   [{st['solidity']}]" if st["solidity"] else ""
        print(f"\n{ind}[{n}] {st['label']}  ({st['pred']}){sl}")
        print(f"{ind}     cmd : {st['cmd']}")
        entry = st["entry"] if a.full else ch
        if entry:
            print(f"{ind}     in  : {fmt_vals(entry)}")
        if ex:
            print(f"{ind}     out : {fmt_vals(ex)}   (at {st['exit_label']})")
        if a.all and st["aux"]:
            print(f"{ind}     aux : {fmt_vals(st['aux'])}")


if __name__ == "__main__":
    main()
