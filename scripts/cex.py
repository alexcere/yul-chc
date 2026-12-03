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
  3. prints the counterexample as a sequence of Yul blocks with the values of
     the Yul locations, and optionally the Solidity function each block
     belongs to (--sol).

Usage:
  python3 scripts/cex.py FILE.t.smt2 [--map FILE.t.pl-cexmap.pl] [--sol FILE.sol]
                         [--timeout SECONDS] [--json] [--all]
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
# Solidity mapping (function level)
# ------------------------------------------------------------------------------

_AST_ID = re.compile(r"_(\d+)_(?:Block\d+|ret|deployed)")


def solidity_functions(sol, solc):
    """AST id -> 'file:line name' using `solc --ast-compact-json`."""
    try:
        out = subprocess.run([solc, "--ast-compact-json", sol], capture_output=True,
                             text=True, check=True).stdout
    except (OSError, subprocess.CalledProcessError) as e:
        print(f"warning: cannot run {solc}: {e}", file=sys.stderr)
        return {}
    with open(sol) as f:
        src = f.read().encode()
    ids = {}
    # solc prints a header before each JSON document
    for chunk in re.split(r"^=+.*?=+\s*$", out, flags=re.M):
        chunk = chunk.strip()
        if not chunk.startswith("{"):
            continue
        stack = [json.loads(chunk)]
        while stack:
            n = stack.pop()
            if isinstance(n, dict):
                if "id" in n and "src" in n and n.get("nodeType") in (
                        "FunctionDefinition", "ContractDefinition", "ModifierDefinition"):
                    start = int(n["src"].split(":")[0])
                    line = src[:start].count(b"\n") + 1
                    name = n.get("name") or n.get("kind", "")
                    ids[n["id"]] = f"{os.path.basename(sol)}:{line} {n['nodeType'][:-10].lower()} {name}"
                stack.extend(n.values())
            elif isinstance(n, list):
                stack.extend(n)
    return ids


def solidity_of(label, ids):
    m = _AST_ID.search(str(label))
    return ids.get(int(m.group(1))) if m and ids else None


# ------------------------------------------------------------------------------
# Main
# ------------------------------------------------------------------------------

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
        for i, v in enumerate(vals, start=1):
            locs = cmap.args.get(pred, {}).get(i, [])
            if not locs:
                aux[f"#{i}"] = v
            for side, loc in locs:
                name = loc_name(loc)
                (entry if side == "in" else exit_)[name] = v
                if isinstance(loc, Term) and loc.functor == "stk":
                    local.add(name)
        trace.append(dict(depth=depth, pred=pred, label=d["entry"], cmd=show_term(d["cmd"]),
                          exit_label=d["exit"], entry=entry, exit=exit_, aux=aux,
                          locals=sorted(local)))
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


def fmt_vals(vals):
    return " ".join(f"{k}={show_term(v)}" for k, v in vals.items())


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("smt2", help="specialized CHCs (FILE.t.smt2)")
    ap.add_argument("--map", help="counterexample map (default: FILE.t.pl-cexmap.pl)")
    ap.add_argument("--sol", help="Solidity source, to map blocks to Solidity functions")
    ap.add_argument("--solc", default="solc", help="solc executable (default: solc)")
    ap.add_argument("--timeout", type=float, default=0, help="solver timeout in seconds")
    ap.add_argument("--json", action="store_true", help="print the trace as JSON")
    ap.add_argument("--full", action="store_true",
                    help="print the whole state at each step (default: changed values only)")
    ap.add_argument("--all", action="store_true",
                    help="also print arguments that are not Yul locations")
    a = ap.parse_args()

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
            print(json.dumps({"result": result, "trace": []}))
        else:
            print(msg.get(result, result))
        return

    trace = build_trace(steps, cmap)
    ids = solidity_functions(a.sol, a.solc) if a.sol else {}
    for st in trace:
        st["solidity"] = solidity_of(st["label"], ids)

    if a.json:
        print(json.dumps({"result": "unsat", "trace": trace}, default=str, indent=2))
        return

    print("unsat: the property is violated. Counterexample (Yul trace):")
    for n, (st, (ch, ex)) in enumerate(zip(trace, changed_values(trace)), start=1):
        ind = "    " * st["depth"]
        sol = f"   [{st['solidity']}]" if st["solidity"] else ""
        print(f"\n{ind}[{n}] {st['label']}  ({st['pred']}){sol}")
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
