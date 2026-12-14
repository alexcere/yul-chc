# yul-chc

This branch includes the sources of yul-chc: a proof-of-concept implementation of a CHC-based verification framework for Yul programs.

### Requirements
* SWI Prolog: http://www.swi-prolog.org/
* Z3 Theorem Prover: https://github.com/z3prover
* Eldarica model checker: https://github.com/uuverifiers/eldarica
* Python

#### Notes

yul-chc has been tested using SWI-Prolog version 9.2.9, Z3 version 4.15.4, Eldarica version 2.2.1, and solc 0.8.29-develop.2025.1.20+commit.e4dbdcc8 (see step 1). solc 0.8.30, through `scripts/sol2cfg.py`, has only been tested on the Operation examples.

### USAGE

1. Translating Yul to CHCs

First, generate the Yul CFG JSON of the contract (`FILENAME_intermediate.json`). There are two options:

- **The `solc` build used for the benchmarks** in `examples/TPLP`: `0.8.29-develop.2025.1.20+commit.e4dbdcc8`, a development build of the Solidity compiler at commit `e4dbdcc8`. It reproduces the committed `*_intermediate.json` files exactly, and the names of its Yul functions contain the AST id of the Solidity function (`fun_offer_84`).

  ```shell
  $ python3 scripts/sol2cfg.py FILENAME.sol --solc PATH/TO/solc-0.8.29-e4dbdcc8
  ```

- **solc 0.8.30** (e.g. `solc-select install 0.8.30 && solc-select use 0.8.30`):

  ```shell
  $ python3 scripts/sol2cfg.py FILENAME.sol      # writes FILENAME_intermediate.json
  ```

  `sol2cfg.py` adapts the output of 0.8.30 to the format of the build above: it moves the deployed code (`subObjects`) next to the creation object and, when the contract declares no constructor, adds an empty `constructor_*` function and its call before the code that returns the runtime code (0.8.30 omits this call, and the translation ends the deployment code at it). The names of the Yul functions differ from those of the build above (`fun_offer` instead of `fun_offer_84`, `cleanup_uint256` instead of `cleanup_t_uint256`), so the labels in the `.aux.pl` files of the examples must be adapted.

Then, from the `scripts` directory:

```shell
$ python3 yul2chc.py
```
The prompt will ask you to enter whath follows:
- the full path to the JSON file (FILENAME_intermediate.json)
- the full path of the output directory, ending in `/`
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
$ python3 scripts/cex.py FILENAME.t.smt2 [--sol FILENAME.sol] [--cfg FILENAME_intermediate.json] [--json]
$ python3 scripts/cex.py FILENAME.t.smt2 --trace [--full] [--all]
```

Step 2 also writes `FILENAME.t.pl-cexmap.pl`. This file maps every predicate `newK` introduced by the specialization to the Yul block it starts from, and maps each argument of `newK` to a Yul location: a local variable `vN`, a storage slot, a memory location or an EVM variable. `cex.py` asks Z3 (Python bindings, `pip install z3-solver`) for a refutation and maps its ground atoms back to the Yul program. By default it prints a summary of the counterexample:

```
unsat: the property is violated.

Failure      assertion failed (panic 0x01)
             in positiveDifference [Operation_faulty.sol:5]
             assert at Operation_faulty.sol:18
Call         positiveDifference [Operation_faulty.sol:5]
Arguments    uint256 x = 0x8000000000000000000000000000000000000000000000000000000000000001
             uint256 y = 0x1
Environment  msg.value = 0x0
Storage      (no storage slot is tracked)
```

- **Failure**: the error configuration reached by the trace: a panic (with its code), or, in symbolic mode with a contract invariant, the return of the external function in a state that violates the invariant. It also gives the innermost Solidity function on the path to the error and, for an assertion, the line of the `assert` (all of them, if the function has several: the Yul CFG has no source locations).
- **Call** and **Arguments**: the function that the transaction calls and the values of its parameters. In symbolic mode, these are the calldata words of the static ABI arguments; in deploy mode, the arguments given by `prop/3`.
- **Environment** and **Storage**: the EVM variables and the tracked storage slots at the beginning of the call (in deploy mode, after the deployment and the updates of `prop/3`) and, for an invariant violation, at the end of the transaction. State variables are named using the storage layout.

All values are in hexadecimal. They are one assignment that reaches the error, not necessarily the only one: values that the path does not constrain (e.g. EVM variables the function does not read) are arbitrary.

The Solidity names come from `FILENAME.sol` (`--sol`, by default next to `FILENAME.t.smt2`), compiled with `solc --standard-json` (`--solc`, outputs `ast` and `storageLayout`). Yul functions are matched to Solidity functions by name, using the AST id in the Yul name (if any) to choose between functions with the same name. The Yul parameters come from the CFG JSON (`--cfg`, by default `FILENAME_intermediate.json` or `FILENAME.json`).

`--trace` prints instead the sequence of Yul blocks that leads to the error, with the values of the Yul locations. Function calls are indented, and by default only changed values are shown (`--full` shows the whole state; `--all` also shows the arguments that are not Yul locations). `--json` prints the summary and the trace.

### Initial configurations

The property `prop/3` in `FILENAME.aux.pl` selects the entry point and constrains the initial state. There are two modes.

- **deploy** (default): run the deployment code from the zero state. `prop/3` then selects the call and may overwrite part of the state, e.g. with concrete values.
- **symbolic**: skip the deployment and check a single transaction that starts from a symbolic state. Select it with `YULCHC_INIT=symbolic ./scripts/transform ...` or with the fact `initial_state(symbolic).` in the `.aux.pl` file. The initial state is:
  - storage slots (`globals/1`) and EVM variables: fresh 256-bit words (160-bit for addresses);
  - memory: zero, except the free memory pointer (`mem[0x40] = 0x80`);
  - calldata: symbolic words at the offsets of the static ABI arguments (8 words by default; declare `calldata_words(N).` to change it) and a symbolic size.

  `external_call(Wrapper, Env, Cf0)` enters the external function through the dispatcher's call site. The arguments are therefore decoded from the symbolic calldata by the ABI decoder generated by `solc`, which reverts on malformed values. `entry_function(Default, F)` selects the external function: the one named by `YULCHC_ENTRY`, or `Default`.

The examples in `examples/TPLP` define a `prop/3` for each mode.

### Contract invariants (several transactions)

A symbolic state over-approximates the states the contract can reach. The reachable states are described by a contract invariant, declared in the `.aux.pl` file as a list (conjunction) of linear constraints over storage slots and EVM variables. `slot_value(Env, Key, V)` gives the value of a storage slot or EVM variable:

```prolog
inv(Env, [Bid =< Cash, Winner < Addr]) :-
    slot_value(Env, 0, Bid), slot_value(Env, 1, Cash), slot_value(Env, 2, Winner),
    Addr is 2^160.
```

With an invariant:

- symbolic mode assumes it at the beginning of the transaction. Besides the failure of an assertion, it reports as an error a normal return of the external function in a state that violates it (**preservation**);
- `YULCHC_CHECK=init` checks that the deployment establishes it (**initiation**).

If initiation holds and every external function preserves the invariant without failing an assertion, the assertions hold after any sequence of transactions. `scripts/check_invariant.py` runs all these checks, one per external function called by the dispatcher:

```shell
$ python3 scripts/check_invariant.py examples/TPLP/Auction_faulty/Auction_faulty.pl
initiation                                         holds
preservation:subO_external_fun_bid_4               holds
preservation:subO_external_fun_cash_7              holds
preservation:subO_external_fun_offer_84            VIOLATED
...
```

A violation of preservation comes with a one-transaction counterexample (`cex.txt` in the directory of the check): a state satisfying the invariant and calldata that lead to a state violating it. The `receive`/`fallback` functions are not checked yet, since the dispatcher handles them inline.

### Unsupported operations

Operations whose semantics is not modelled are havocked: their output is a fresh value, and memory (and storage, for `delegatecall`/`callcode` and unknown statements) is havocked when they may write it. Step 2 reports the havocked operations and writes the program points where they occur to `FILENAME.t.pl-havoc.txt`. Limitations: accesses to a storage slot computed at run time only consider the tracked slots. Mappings and dynamic arrays are unsupported: when `keccak256` cannot be evaluated in the helpers that `solc` generates to compute their slots (`mapping_index_access_*`, `array_dataslot_*`), step 2 stops with `[MAPSystem] ERROR: unsupported: keccak256-derived storage slot ...` (see `examples/TPLP/Splitter_original`, OpenZeppelin's PaymentSplitter). A `keccak256` elsewhere (e.g. in inline assembly) is havocked. `add` and `sub` wrap around modulo 2^256 as in the EVM; `mul`, `div`, `exp`, `or`, `shl` and `shr` are only approximated.

## Acknowledgments

This project is partially supported by the PNRR project FAIR –- Future AI Research (PE00000013), Spoke 9 -- Green-aware AI, under the NRRP MUR program funded by the NextGenerationEU.
