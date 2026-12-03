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
