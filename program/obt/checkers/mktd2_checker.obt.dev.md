# mktd2_checker.obt: the proof checker of MKTD2 as a theory file

`python3 tools/check_mktd2_in_obt.py [DIR]` compiles the checker, writes the definitions, axioms and proofs of MKTD2 for it, and compares
what it prints with the same entries written from the records; about 35 seconds, of it 13 for the checker.
Test: `tests/test_mktd2_checker.py`. Format of the proofs, trust and choices: `mktd3_checker.obt.dev.md`.

MKTD2 is MKTD3 with the strict rules R1, R4, R5 and R7 of `docs/reference/rules/mktd2_rules.tex`. Both checkers run the machine of
`mktd3_proofs.obt`. It asks a function `admit` about each entry that the rules of MKTD3 accept. The MKTD3 checker answers always yes; this
one looks for the first strict rule that the entry breaks, and prints `error: R1: ...`. So a printed line is an entry of MKTD2, and it
relies only on printed lines: an entry that names something outside MKTD2 names nothing.

## Rules

Those of `strictViolationsIn`, `schemaPrefixIn` and `symbolTypeIn` in `program/mktd3/pedestal/dependent_typechecker.ML`, and of
`constantFault` in `program/mktd2/mktd2_classification.ML`:

- **a theorem**: its statement and its proof are strict or schemes;
- **an axiom**: its type is strict, a scheme, a type former or the type of a symbol;
- **a definition**: the same for its type, and what it defines is strict below the binders at its beginning.

Differences from the prover:

- The binders at the beginning of a definition are always its parameters. The prover makes this distinction by the way the definition was
  given. The definition of a function and that of a symbol with an argument are then judged alike.
- The first broken rule is named, without the type.

## The exception

The data types built from W, such as `NatW`, and the functions on them, are judged by their types alone; `mktd2_rules.tex` says so. In the text of a
proof they have the instruction `dataTerm` in place of `define`, and the checker prints that word. [WHY] The checker holds no list of the
excepted names. Whoever reads the output sees each use of the exception, as with axioms. The library has 41 of them.

## Evidence

The whole library of MKTD2, 1,010 entries with the first definitions. The nine entries of MKTD3 that the prover excludes are refused. On 500 random types, terms and
definitions (`tests/mktd2_checker_cases.ML`) the checker and the prover agree, also about the rule that is broken. What is
proved, and what is not: `mktd3_checker.obt.dev.md`, "What is proved".
