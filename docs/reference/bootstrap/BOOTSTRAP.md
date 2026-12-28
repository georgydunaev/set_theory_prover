# Bootstrap prototype

## Interpret, extract and compile an ODL entry

Every command below checks the entire ODL module. The example's
`certifiedAdd` declaration returns a dependent pair containing a sum and its
equality proof. Run from the prover repository.

| Command | Result |
| --- | --- |
| `check SOURCE` | Checks every declaration and reports the total. Add `--json` for names and types in source order. |
| `inspect SOURCE ENTRY` | Displays the declared type, checked normal form and any remaining variables or constants. |
| `interpret SOURCE ENTRY [NAT ...]` | Applies the checked numeric entry to concrete arguments and prints the resulting number. |
| `extract SOURCE ENTRY [-o FILE]` | Emits standalone Standard ML. The default destination is standard output. |
| `compile SOURCE ENTRY -o FILE` | Extracts the same SML and links a native executable with `polyc`. |

```sh
src=examples/bootstrap/extraction.odl
./obelisk check "$src" --json
./obelisk inspect "$src" certifiedAdd
./obelisk interpret "$src" certifiedAdd 4 9
./obelisk extract "$src" certifiedAdd -o certifiedAdd.sml
./obelisk compile "$src" certifiedAdd -o ./certifiedAdd
./certifiedAdd 4 9
```

The interpreter and executable both print `13`. The generated SML also exposes
`obeliskEntry` for calls from SML. The native executable needs the Poly/ML
runtime libraries and can run outside the prover checkout. File outputs are
replaced after a successful extraction or build. Existing scripts can still
use `compile SOURCE --entry ENTRY -o FILE` and the declaration-report form
`compile SOURCE --json`.

The [computation contract](COMPUTATION_CONTRACT.md#numeric-entries-and-extraction)
specifies the numeric interface, supported residual operations and resource limits.

## Arithmetic compiler written in ODL

Run from the set_theory_prover root:

```sh
bash tools/run_odl.sh examples/bootstrap/arithmetic_compiler.odl compiled
bash tools/run_odl.sh examples/bootstrap/arithmetic_compiler.odl interpreted
bash tools/run_odl.sh examples/bootstrap/arithmetic_compiler.odl compilation_example
```

The first two produce `5`. The third checks and returns the reflexivity proof
of their equality. Every declaration in the source is checked before execution;
choosing a different entry does not skip checking earlier or later declarations.
Errors and resource exhaustion return failure, not a successful check.

The compiler itself is written in ODL. Its source language has zero, successor
and addition, represented by a Church encoding of expression trees. It folds
that syntax into stack-transformer functions: push zero, increment the top, and
add the top two elements. It does not merely call the source interpreter and
wrap the answer. The source interpreter independently folds expressions to Nat.
The example contains an equality proof for one compilation, not a general
compiler-correctness theorem.

The target here is executable functions, not serialized bytecode or machine
code. Stack values are total Nat-indexed sequences with a zero-filled initial
stack. This prototype does not check underflow of arbitrary supplied target
programs. The newer instruction-list target below supplies an explicit stack
discipline; its general correctness argument is documented separately.

`program/mktd3/odl/odl_module.ML` is the SML stage-zero module loader. It expands earlier
closed definitions into later declarations with capture-avoiding substitution,
checks each declaration with the MKTD3 pedestal in an empty signature, and stores
checked bodies in an opaque module. It provides transparent type aliases and
nonrecursive functions. It rejects duplicate declarations, forward/recursive
references and invalid types/proofs. `ObeliskCompiler.compileString` delegates
to this same loader and reports its actual checked types, including universes. This deliberately simple expansion may
repeat work; module sharing and performance are deferred.

The runner depends on Poly/ML and the SML lexer, parser, type checker and
evaluator. The stage-zero runner and the numeric extraction backend are hosted in SML. The implicational fragment below
is implemented in ODL. No trusted component has been retired. The existing fuel limit bounds computation and may reject expensive
valid programs. No host filesystem operations are exposed inside ODL.
The ODL parser builds `NatRec` from `nat_rec`; its lexer rejects unsupported characters,
oversized literals and unterminated comments, and handles nested comments. These checks prevent
some mismatches between source and syntax tree; they are not an elaboration-correctness theorem.

The [self-hosting plan](../../want/SELF_HOSTING_PLAN.md) records the current milestones and
remaining model, language-coverage and compiler-correctness obligations.

## Instruction lists and a proof checker written in ODL

The newer instruction-list target and VM are in
`examples/bootstrap/instruction_compiler.odl`:

```sh
bash tools/run_odl.sh --emit-nats examples/bootstrap/instruction_compiler.odl bytecode
./obelisk inspect examples/bootstrap/instruction_compiler.odl compiledStack
```

The first command emits `[0, 1, 1, 0, 1, 1, 1, 2]`. The second shows `[5]` as
an explicit constructor list. Opcodes 0/1/2 push zero, increment, and add;
unknown opcodes and underflow produce a persistent failure state. Native List
has checked universe/constructor/structural-recursion rules. No general
inductive-declaration system or native code generator is claimed.

`examples/bootstrap/propositional_checker.odl` implements K, S and modus ponens
in ODL, validates prefix-encoded formulas, and compares the derived and requested
conclusions. It uses a Church proof-tree interface and is a pilot, not the full
MKTD1A pedestal or a sealed theorem API. The larger example uses an explicit budget:

```sh
OBELISK_ODL_FUEL=2000000 ./obelisk inspect examples/bootstrap/propositional_checker.odl accepted
```

It returns 1 for the identity proof; the `rejected`, `malformed`, and `badMP`
entries return 0. No result from an exhausted computation counts as acceptance.
Mathematical arguments and their limits are in
[BOOTSTRAP_CORRECTNESS.md](BOOTSTRAP_CORRECTNESS.md); runtime/normal-form details
are in [COMPUTATION_CONTRACT.md](COMPUTATION_CONTRACT.md).

The emitted representation can also be loaded back through the untrusted JSON
adapter and executed by the ODL VM:

```sh
bash tools/run_odl.sh --emit-nats examples/bootstrap/instruction_compiler.odl bytecode > /tmp/obelisk-bytecode.json
python3 tools/run_odl_bytecode.py /tmp/obelisk-bytecode.json
```

This returns `[5]`. The adapter rejects non-integer/negative JSON values and
implements no opcodes itself. It constructs an ODL list and requires a checked
proof that the VM returned success before emitting its stack. Invalid opcodes,
underflow and exhausted checks cause process failure. The round-trip and
rejection paths are covered by `tests/test_odl_bytecode.py`.

The bytecode adapter bounds input before building ODL source: at most 1 MiB,
1024 instructions, and integer values from 0 through 1024. This range is a
serialization limit, not the opcode set: values other than 0/1/2 still fail in
the ODL VM. An empty program succeeds with an empty stack. A 60-second process
timeout complements the pedestal's computation budget. Oversized or malformed
JSON, timeout, and fuel exhaustion all fail without an accepted stack. These
limits can reject otherwise valid programs; they are not a termination or
normalization theorem.

## Finite proof data and checked validity evidence

The current proof entry point uses fixed `Sum` and `Tree` data, with dependent
structural recursion. `typed_propositional_checker.odl` provides the readable
syntax and reference checker; `certified_equality.odl` supplies identity evidence
for successful comparisons; `certified_propositional_checker.odl` returns a proof
of the requested formula under **every** atom valuation on success.

```sh
python3 tools/run_odl_proof.py examples/bootstrap/identity_proof.json
python3 tools/run_odl_proof.py --certificate examples/bootstrap/identity_proof.json
```

The first emits `[1]`. The second displays the right-injection certificate,
whose payload reduces to `fn v => fn x => x` at type
`Pi (v : Nat -> Prop) -> v 0 -> v 0`. Both commands check all library declarations
and require a checked success assertion before reporting acceptance.

The JSON format is `{ "version": 1, "goal": formula, "proof": proof }`:

| Kind | Representation |
|---|---|
| Atom | `["atom", nonnegative_integer]` |
| Implication | `["imp", antecedent, consequent]` |
| K / MKTD1A A1 | `["K", A, B]` |
| S / MKTD1A A2 | `["S", A, B, C]` |
| Modus ponens | `["MP", minor_proof, major_proof]` |

The adapter only validates syntax and constructs ODL inputs. It implements no
inference rules and accepts no raw ODL, arbitrary axiom, or caller success flag.
Duplicate/extra JSON keys, booleans as integers, malformed nodes and unsupported
constructors fail. Limits are 1 MiB input, 1024 syntax nodes, depth 64, atom
indices at most 1024, and 60 seconds per invocation. Conversion has its own
budget, so a valid input within these structural limits can still exhaust
resources. Exhaustion is a failure, never an accepted proof.

Slices ai/aj/ak cover the trusted data rules, 60 comparisons with MKTD1A and the
generic proof-producing definitions. Python tests cover the serialized boundary.
This hosts the implicational fragment under SML; it neither replaces MKTD1A's
full pedestal nor compiles/checks the entire MKTD3 implementation itself.

## A compiler with a general checked correctness theorem

`certified_arithmetic_compiler.odl` uses finite literal/addition trees and a typed
Push/Add instruction list. It proves the execution/append law and the stack
invariant for **every** source tree and input stack. Load its equality prelude
before the compiler (the source loader processes declarations sequentially):

```sh
cat examples/bootstrap/certified_equality.odl examples/bootstrap/certified_arithmetic_compiler.odl > /tmp/obelisk-certified-compiler.odl
OBELISK_ODL_FUEL=2000000 ./obelisk inspect /tmp/obelisk-certified-compiler.odl sampleRun
OBELISK_ODL_FUEL=2000000 ./obelisk inspect /tmp/obelisk-certified-compiler.odl sampleCorrectness
```

The first result is successful stack `[9,17,23]`. The second is a reflexivity
proof obtained by applying the generic `compilerCorrect` theorem. The output
retains `[17,23]` beneath the value of `2 + (3 + 4)`. `sampleCode` displays the
explicit Push 2, Push 3, Push 4, Add, Add instruction sequence. This compiler
still compiles a small arithmetic language, not its own ODL implementation.
