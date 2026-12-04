#!/usr/bin/env python3
"""Check a contract invariant with yul-chc.

FILE.aux.pl declares the invariant of the contract as inv/2 (see README). The
assertions of the contract hold after any sequence of transactions if:

  1. initiation:   the deployment establishes the invariant
                   (YULCHC_CHECK=init);
  2. preservation: for every external function F, a transaction calling F
                   from any state satisfying the invariant, with symbolic
                   calldata, neither fails an assertion nor returns in a
                   state violating the invariant
                   (YULCHC_INIT=symbolic YULCHC_ENTRY=F).

Each check is a separate run of the pipeline (transform, map2smtInt, cex.py);
the external functions are the ones the dispatcher calls in FILE.pl. Every
run is done in its own copy of the example directory under --out.

Usage:
  python3 scripts/check_invariant.py examples/TPLP/Auction/Auction.pl
         [--out DIR] [--only ENTRY ...] [--timeout SECONDS] [--transform-args ARGS]
"""

import argparse
import os
import re
import shutil
import subprocess
import sys

BASE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CONFIG = os.path.join("lib", "yul", "configs", "vcg_multistep.iteration")


def external_functions(pl):
    """The external functions called by the dispatcher, in order of appearance."""
    with open(pl) as f:
        text = f.read()
    names = re.findall(r"fun_call\((subO_external_fun_\w+), \[\], \[\]\)", text)
    return list(dict.fromkeys(names))


def run_check(tag, pl, out, env_extra, timeout, transform_args):
    """Run the pipeline on a copy of the example; return (result, cex text)."""
    src_dir = os.path.dirname(os.path.abspath(pl))
    name = os.path.splitext(os.path.basename(pl))[0]
    work = os.path.join(out, tag)
    if os.path.exists(work):
        shutil.rmtree(work)
    # Skip generated files and the output directories of this script, which
    # may lie inside the example directory (copying them would recurse).
    skip = shutil.ignore_patterns("*.t.*", "*.smt2", "*-cexmap.pl", "*_invariant")

    def ignore(d, names):
        return set(skip(d, names)) | {n for n in names
                                      if os.path.abspath(os.path.join(d, n)) == out}
    shutil.copytree(src_dir, work, ignore=ignore)
    wpl = os.path.join(work, name + ".pl")
    tpl = os.path.join(work, name + ".t.pl")
    smt = os.path.join(work, name + ".t.smt2")
    env = dict(os.environ, **env_extra)
    for var in ("YULCHC_INIT", "YULCHC_CHECK", "YULCHC_ENTRY"):
        if var not in env_extra:
            env.pop(var, None)
    transform = os.path.join(BASE, "scripts", "transform")
    with open(os.path.join(work, "transform.log"), "w") as log:
        for cmd in ([transform, *transform_args, wpl, CONFIG],
                    [transform, *transform_args, "--map2smtInt", tpl]):
            subprocess.run(cmd, cwd=BASE, env=env, stdin=subprocess.DEVNULL,
                           stdout=log, stderr=subprocess.STDOUT, timeout=timeout)
    if not os.path.exists(smt):
        return "error", f"no VCs were generated (see {work}/transform.log)"
    cex = subprocess.run([sys.executable, os.path.join(BASE, "scripts", "cex.py"), smt,
                          "--timeout", str(timeout)],
                         capture_output=True, text=True, env=env).stdout
    with open(os.path.join(work, "cex.txt"), "w") as f:
        f.write(cex)
    first = cex.splitlines()[0] if cex else ""
    result = first.split(":")[0] if first else "error"
    return result, cex


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("pl", help="the CHC facts of the contract (FILE.pl, with FILE.aux.pl)")
    ap.add_argument("--out", help="working directory (default: FILE_invariant next to FILE.pl)")
    ap.add_argument("--only", nargs="*", help="check only these external functions")
    ap.add_argument("--timeout", type=float, default=600, help="timeout of each step (s)")
    ap.add_argument("--transform-args", default="",
                    help="extra arguments for scripts/transform (e.g. --interactive)")
    a = ap.parse_args()

    pl = os.path.abspath(a.pl)
    out = os.path.abspath(a.out or os.path.splitext(pl)[0] + "_invariant")
    os.makedirs(out, exist_ok=True)
    targs = a.transform_args.split()
    entries = a.only or external_functions(pl)

    aux = os.path.splitext(pl)[0] + ".aux.pl"
    with open(aux) as f:
        has_inv = re.search(r"^inv\(", f.read(), flags=re.M) is not None
    if not has_inv:
        print("no inv/2 in the .aux.pl file: only the assertions are checked, "
              "from any state", flush=True)
    checks = [("initiation", {"YULCHC_CHECK": "init"})] if has_inv else []
    checks += [(f"preservation:{e}", {"YULCHC_INIT": "symbolic", "YULCHC_ENTRY": e})
               for e in entries]

    verdict = {"sat": "holds", "unsat": "VIOLATED", "unknown": "unknown", "error": "error"}
    results = []
    for tag, env in checks:
        res, cex = run_check(tag.replace(":", "_"), pl, out, env, a.timeout, targs)
        results.append((tag, res))
        print(f"{tag:60s} {verdict.get(res, res)}", flush=True)
        if res == "unsat":
            print("\n".join("    " + l for l in cex.splitlines()[:1]))
            print(f"    full counterexample: {os.path.join(out, tag.replace(':', '_'))}")

    ok = all(r == "sat" for _, r in results)
    print("\ninvariant (and assertions) proved for every sequence of transactions"
          if ok else "\nnot proved: see the checks above")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
