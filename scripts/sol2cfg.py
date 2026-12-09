#!/usr/bin/env python3
"""Generate the Yul CFG JSON read by yul2chc.py from a Solidity file.

Runs solc in standard-JSON mode with the `yulCFGJson` output and writes, for
every contract, {"FILE.sol:Contract": CFG} with the layout generate_facts.py
expects. The benchmarks in examples/TPLP were generated with the solc build
0.8.29-develop.2025.1.20+commit.e4dbdcc8, whose output already has that layout.
For solc 0.8.30 the output is adapted to it:
  - the subObjects (the deployed code) are moved next to the creation object
    (0.8.30 nests them inside it);
  - if the creation code calls no constructor (0.8.30 omits the call when the
    contract declares none), an empty constructor_<Object> function and a call
    to it are added before the codecopy + return of the runtime code, as in the
    output of the 0.8.29 build. generate_facts.py ends the deployment code at
    that call.
solc 0.8.30 drops the AST id from the names of the Yul functions
(fun_f instead of fun_f_54), so `cex.py --sol` cannot map them to Solidity.

Usage:
  python3 scripts/sol2cfg.py FILE.sol [-o FILE_intermediate.json] [--solc SOLC]

With solc-select: `solc-select install 0.8.30 && solc-select use 0.8.30`, or
pass --solc ~/.solc-select/artifacts/solc-0.8.30/solc-0.8.30.
"""

import argparse
import json
import os
import subprocess
import sys

VERSIONS = ("0.8.29-develop.2025.1.20+commit.e4dbdcc8", "0.8.30")


def add_empty_constructor(obj_name, obj):
    """If the creation code of obj calls no constructor_* function, add an empty
    one and call it first in the block that returns the runtime code."""
    blocks = obj.get("blocks", [])
    ops = [i.get("op", "") for b in blocks for i in b.get("instructions", [])]
    if any(op.startswith("constructor_") for op in ops):
        return False
    for b in blocks:
        bops = [i.get("op") for i in b.get("instructions", [])]
        if "codecopy" in bops and "return" in bops:
            name = f"constructor_{obj_name}"
            obj.setdefault("functions", {})[name] = {
                "arguments": [],
                "blocks": [{"exit": {"returnValues": [], "type": "FunctionReturn"},
                            "id": "Block0", "instructions": []}],
                "entry": "Block0", "numReturns": 0, "type": "Function"}
            b["instructions"].insert(0, {"in": [], "op": name, "out": []})
            return True
    return False


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("sol")
    ap.add_argument("-o", "--output")
    ap.add_argument("--solc", default="solc")
    a = ap.parse_args()

    sol = os.path.abspath(a.sol)
    out = a.output or os.path.splitext(sol)[0] + "_intermediate.json"
    name = os.path.basename(sol)

    ver = subprocess.run([a.solc, "--version"], capture_output=True, text=True).stdout
    if not any(v in ver for v in VERSIONS):
        found = ver.strip().splitlines()[-1] if ver.strip() else "no version"
        print(f"warning: {a.solc} is not solc {' or '.join(VERSIONS)} ({found}); "
              "the JSON may not be readable by generate_facts.py", file=sys.stderr)

    inp = {"language": "Solidity",
           "sources": {name: {"urls": [name]}},
           "settings": {"outputSelection": {"*": {"*": ["yulCFGJson"]}}}}
    res = subprocess.run([a.solc, "--standard-json", "--allow-paths", "."],
                         input=json.dumps(inp), capture_output=True, text=True,
                         cwd=os.path.dirname(sol))
    if not res.stdout.strip():
        sys.exit(f"{a.solc} produced no output (is it a working solc?)\n{res.stderr}")
    d = json.loads(res.stdout)
    errors = [e for e in d.get("errors", []) if e["severity"] == "error"]
    for e in errors:
        print(e.get("formattedMessage", e["message"]), file=sys.stderr)
    if errors:
        sys.exit(1)

    cfgs = {}
    for src, contracts in d.get("contracts", {}).items():
        for contract, outputs in contracts.items():
            cfg = outputs.get("yulCFGJson")
            if not cfg:         # abstract contracts and interfaces have no code
                print(f"{contract}: no yulCFGJson (abstract?), skipped", file=sys.stderr)
                continue
            # move the subObjects next to the creation object
            for obj in [k for k in cfg if k not in ("type", "subObjects")]:
                if isinstance(cfg[obj], dict) and "subObjects" in cfg[obj]:
                    cfg["subObjects"] = cfg[obj].pop("subObjects")
            for obj in [k for k in cfg if k not in ("type", "subObjects")]:
                if isinstance(cfg[obj], dict) and add_empty_constructor(obj, cfg[obj]):
                    print(f"{contract}: added an empty constructor_{obj}", file=sys.stderr)
            cfgs[f"{src}:{contract}"] = cfg
    with open(out, "w") as f:
        json.dump(cfgs, f, indent=4)
    print(f"written {out} ({', '.join(cfgs)})")


if __name__ == "__main__":
    main()
