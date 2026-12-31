# mktd2_checker.obt: the proof checker of MKTD2 as a theory file

`python3 tools/check_mktd2_in_obt.py [DIR]` compiles the checker, writes the definitions, axioms and proofs of MKTD2 for it, and compares
what it prints with the same entries written from the records; about 35 seconds, of it 13 for the checker.
Test: `tests/test_mktd2_checker.py`. Format of the proofs, trust and choices: `mktd3_checker.obt.dev.md`.

MKTD2 is MKTD3 with the strict rules R1, R4, R5 and R7 of `docs/reference/rules/mktd2_rules.tex`. Both checkers run the machine of
`mktd3_proofs.obt`. It asks a function `admit` about each entry that the rules of MKTD3 accept. The MKTD3 checker answers always yes; this
one looks for the first strict rule that the entry breaks, and prints `error: R1: ...`. So a printed line is an entry of MKTD2, and it
relies only on printed lines: an entry that names something outside MKTD2 names nothing.

## What is proved

`mktd2_checker_correct.obt`, theorem `checker_correct`: each line that is printed is right by the rules of MKTD3, as in `mktd3_checker.obt.dev.md`,
"What is proved", and obeys the strict rules (`StrictEntry` in `mktd2_rules.obt`):

- `theorem`: the statement and the proof are schemes (`Scheme`);
- `axiom` and `dataTerm`: the type is a scheme, or the type of a type former or of a symbol (`EntryType`);
- `define`, `member` and `pairMember`: also, what is defined is strict below its parameters (`Defines`).

Check: `./obelisk check program/obt/checkers/mktd2_checker_correct.obt`, 3 seconds. `tests/test_mktd2_checker_correct.py` also makes mistakes in
the checker, one at a time, and sees that the proof then fails. The proof is in `mktd2_strict_correct.obt`.

What the theorem does not say, besides what is said there for MKTD3:

- That the rules in `mktd2_rules.obt` are those of `mktd2_rules.tex` or of the pedestal. They are written so that the two can be read side by side.
- That what the checker does not find is not there. Two rules ask that something is not so, and there they name the test of the checker:
  `isLargeSort c` (a type, computed, is no `LargeType n`; defined symbols are not unfolded) and `isStrict` (the type of a symbol that is a parameter
  is not strict itself).
- Where a rule asks for a type of a term with some property, it is content with any of its types by `HasType`. The checker asks this of
  the type that it infers.
- Anything about the definition of a `dataTerm` besides its type; see "The exception".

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
- A term that is deeper than a million (`depth`) is refused, and so is one with another number of parts than its rule expects.

## The exception

The data types built from W, such as `NatW`, and the functions on them, are judged by their types alone; `mktd2_rules.tex` says so. In the text of a
proof they have the instruction `dataTerm` in place of `define`, and the checker prints that word. [WHY] The checker holds no list of the
excepted names. Whoever reads the output sees each use of the exception, as with axioms. The library has 41 of them.

## Evidence

The whole library of MKTD2, 1,010 entries with the first definitions. The nine entries of MKTD3 that the prover excludes are refused. On 500 random types, terms and
definitions (`tests/mktd2_checker_cases.ML`) the checker and the prover agree, also about the rule that is broken. A
proof: see "What is proved".
