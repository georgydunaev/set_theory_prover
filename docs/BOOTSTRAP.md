# Bootstrap prototype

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
programs. A future instruction-list target needs an explicit stack discipline
and a correctness statement preserving the rest of the input stack.

`program/odl_module.ML` is the SML stage-zero module loader. It expands earlier
closed definitions into later declarations with capture-avoiding substitution,
checks each declaration with the MKTD2 kernel in an empty signature, and stores
checked bodies in an opaque module. It provides transparent type aliases and
nonrecursive functions. It rejects duplicate declarations, forward/recursive
references and invalid types/proofs. This deliberately simple expansion may
repeat work; module sharing and performance are deferred.

The runner depends on Poly/ML and the SML lexer, parser, type checker and
evaluator. It is not yet a compiler for ODL, not a self-hosted MKTD2 checker,
and not an implementation of MKTD1 in ODL. No trusted component has been
retired. The existing fuel limit bounds computation and may reject expensive
valid programs. No host filesystem operations are exposed inside ODL.

Next milestones from [the self-hosting plan](SELF_HOSTING_PLAN.md): specify
finite data types and structural recursion, improve conversion, implement an
explicit target instruction representation/interpreter, and prove compiler
correctness for the chosen fragment. Then build a small propositional checker
in ODL before attempting full MKTD1 or MKTD2 self-checking. Church encodings
are useful for this small pilot, not a requirement to encode the entire kernel.

## Instruction lists and a checker written in ODL

The newer instruction-list target and VM are in
`examples/bootstrap/instruction_compiler.odl`:

```sh
bash tools/run_odl.sh --emit-nats examples/bootstrap/instruction_compiler.odl bytecode
bash tools/run_odl.sh --inspect examples/bootstrap/instruction_compiler.odl compiledStack
```

The first command emits `[0, 1, 1, 0, 1, 1, 1, 2]`. The second shows `[5]` as
an explicit constructor list. Opcodes 0/1/2 push zero, increment, and add;
unknown opcodes and underflow produce a persistent failure state. Native List
has checked universe/constructor/structural-recursion rules. No general
inductive-declaration system or native code generator is claimed.

`examples/bootstrap/propositional_checker.odl` implements K, S and modus ponens
in ODL, validates prefix-encoded formulas, and compares the derived and requested
conclusions. It uses a Church proof-tree interface and is a pilot, not the full
MKTD1 kernel or a sealed theorem API. The larger example uses an explicit budget:

```sh
OBELISK_ODL_FUEL=2000000 bash tools/run_odl.sh --inspect examples/bootstrap/propositional_checker.odl accepted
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
