# yul-chc

This branch includes the sources of yul-chc: a proof-of-concept implementation of a CHC-based verification framework for Yul programs.

### Requirements
* SWI Prolog: http://www.swi-prolog.org/
* Z3 Theorem Prover: https://github.com/z3prover
* Eldarica model checker: https://github.com/uuverifiers/eldarica
* Python

#### Notes

yul-chc has been tested using SWI-Prolog version 9.2.9, Z3 version 4.15.4, and Eldarica version 2.2.1 

### USAGE

1. Translating Yul to CHCs

```shell
$ python3 yul2chc
```
The prompt will ask you to enter whath follows:
- the full path to the Yul source file
- the full path of the output file
- the name of the output file (FILENAME)

and produces as output a file named FILENAME.pl

2. Generating VCs

```shell
$ ./scripts/transform FILENAME.pl lib/yul/configs/vcg_multistep.iteration
```

3. Translating CHCs to SMT-LIBv2 

```shell
$ ./scripts/transform --map2smtInt FILENAME.t.pl
```

4. Checking satisfiability of CHCs

```shell
$ z3 FILENAME.t.smt2
```

`unsat` means that the property is violated (an error configuration is reachable), `sat` that it holds.

5. Extracting a counterexample (when the CHCs are `unsat`)

```shell
$ python3 scripts/cex.py FILENAME.t.smt2 [--sol FILENAME.sol] [--full] [--json]
```

Step 2 also writes `FILENAME.t.pl-cexmap.pl`. This file maps every predicate `newK` introduced by the specialization to the Yul block it starts from, and maps each argument of `newK` to a Yul location: a local variable `vN`, a storage slot, a memory location or an EVM variable. `cex.py` asks Z3 (Python bindings, `pip install z3-solver`) for a refutation and maps its ground atoms back to the Yul program. It prints the counterexample as the sequence of Yul blocks that leads to the error, with the values of the Yul locations. Function calls are indented, and by default only changed values are shown (`--full` shows the whole state). With `--sol`, each block is also mapped to the Solidity function it comes from, using `solc --ast-compact-json`. The same `solc` version must be used to generate the Yul.

## Acknowledgments

This project is partially supported by the PNRR project FAIR –- Future AI Research (PE00000013), Spoke 9 -- Green-aware AI, under the NRRP MUR program funded by the NextGenerationEU.
