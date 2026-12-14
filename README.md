# set_theory_prover (Obelisk)

Obelisk is a proof assistant for **MKTD1 and MKTD3**, which formalize Morse–Kelley class theory with global choice and Tarski's axiom of
universes (the core), together with experimental extensions of the project's own, listed in
`docs/extensions.txt`. It is written in Standard ML (Poly/ML, kept portable to
CakeML). The project website, generated from this repository, is
<https://obeliskproofassistant.github.io>.

The repository also contains **NBGT**, a minimalistic proof checker for the finite axiomatization of
NBG class theory with Tarski's axiom (`program/nbgt/`). It is frozen: it is not developed further
unless the operator explicitly allows it. **BASE** (`program/base/`, also frozen) is a minimal
checker for Morse-Kelley class theory with Tarski's axiom: 14 axioms with metavariables, 4 rules, no
axiom schema. The proof assistants are, in order, NBGT, BASE, MKTD1, MKTD2, MKTD3 (`FACTBOOK.md` §1).

What the project aims at, and how to tell whether each aim is reached: `GOALS.txt` (in
general) and `GOALS_DETAILED.txt` (in detail).
The dated gap review is in `docs/GOAL_ASSESSMENT.txt`; proposed release acceptance
requirements are in `docs/REQUIREMENTS.txt`, with research in
`docs/PHENOMENA_RESEARCH.txt`.

The systems use different judgments (see `FACTBOOK.md` §1):
- **NBGT**: classical first-order logic with an abstract type of theorems. Kernel:
  `program/nbgt/nbgt_kernel.ML`.
- **BASE**: the same kind of logic with metavariables and class terms. Kernel:
  `program/base/base_kernel.ML`.
- **MKTD1**: a classical sequent calculus with explicit derivation trees. Kernel:
  `program/newchecker/`.
- **MKTD3**: a dependent type theory with propositions as types, made classical by postulates.
  Kernel: `program/mktd3/dependent_typechecker.ML` and `program/mktd3/dependent_eval.ML`.

## Tutorials

A short tutorial for each system, for readers with a programming background: install, a first
proof, a rejected proof, and the commands.
- `docs/tutorials/nbgt_tutorial.pdf`, `docs/tutorials/base_tutorial.pdf`: proofs as Standard ML
  programs that call a minimal kernel, run with `poly`.
- `docs/tutorials/mktd1_tutorial.pdf`: proofs as kernel-API programs in Standard ML, checked
  with `bash tools/mktd1_check.sh FILE.ML`.
- `docs/tutorials/mktd2_tutorial.pdf`: `.nbg` files under the strict rules, checked with
  `./obelisk compile --strict FILE.nbg`.
- `docs/tutorials/mktd3_tutorial.pdf`: proofs as typed terms in `.nbg` files, checked with
  `./obelisk compile FILE.nbg`.

Their examples are `examples/tutorial/`; `bash tools/build_tutorials.sh` runs them and
typesets the PDFs with the outputs the tools print.

## Verify

```bash
# From the root of the set_theory_prover checkout
bash tools/verify_kernels.sh          # several minutes: kernels, MKTD3 library and bootstrap regression slices
bash tools/verify_kernels.sh --full   # adds the full MKTD1 library and the slow regression suites
```

What is proved, and from which axioms, is reported only by generated output:
- `obeliskproofassistant.github.io/generated/theory_db.json`: MKTD1 entries with proof
  constructors, axioms used and definitions used.
- `docs/MKTD3_AXIOM_FOOTPRINT.txt`: which MKTD3 postulates each theorem rests on.

With the website checked out alongside this repository, look up an identifier
or former name together with the producer revision and local checkout revisions:

```sh
python3 tools/theorem_lookup.py --provenance thm_universal_class_is_class_universe
```

The lookup checks the report digests when the export includes a fingerprint.
To validate the reports against this checkout and its kernel pass receipt, run
`python3 tools/kernel_pass.py check-reports ../obeliskproofassistant.github.io/generated`.

### Run an extracted program

```sh
./obelisk interpret examples/bootstrap/extraction.odl certifiedAdd 4 9
./obelisk compile examples/bootstrap/extraction.odl certifiedAdd -o ./certifiedAdd
./certifiedAdd 4 9
```

Both commands that execute the program print `13`. The [extraction walkthrough](docs/bootstrap/BOOTSTRAP.md)
also shows how to export the standalone Standard ML source.

### Command-line proof checking

```bash
./obelisk theorem proofEqSym --normalize --json
./obelisk compile variants/variant2_higher_order/verified_proofs_of.nbg --json
./obelisk theorem thm_a01 --json
```

`check` and `verify` require the exact theorem name. `theorem` also accepts
abbreviations for indexed NBG theorems and reports the resolved name. For
MKTD3 records, JSON output includes the checked formula and the library's
classification as derived, definitional or axiomatic. With `--normalize`, the
checker also checks the normalized proof against the original statement.
For an NBG file, each theorem follows the stage declared in the file. Passing
`--stage` requires every theorem to use that stage. The JSON report includes
each theorem's declared stage.

The CLI elaborates `.nbg` proofs through `NBGKernelBridge` and checks their
declared statements with `DependentTypeChecker`, using the same elaborator as
the higher-order assistant. Formula aliases and earlier lemmas are resolved
before checking. A successful front-end inference alone does not produce a
CLI pass. Theorem normalization and quotation schemas also reach the kernel;
quotation parameters are universally closed for that check.

Foundation and the five regularity proofs, including `proofNoSelfMembership`,
elaborate from the existing class-induction postulate and classical
double-negation elimination, with no additional axiom.

The CLI index also includes candidates that the shared elaborator does not
yet support. For example, `proofOrdinalTrichotomy` refers to an unavailable
kernel axiom, and `examples/nbg_verified_programs.nbg` contains an undeclared
`if_dep` symbol. These requests fail with a diagnostic; their index
presence is not evidence of a kernel check. `status --json` reports
`theorems_indexed`, not a count of certified theorems. Checking a raw `.ML`
file runs that SML program; it does not by itself establish any mathematical
theorem.

For compilation checks and a portable combined source file:

```bash
python3 tools/run_ml_safe.py --check-all --timeout 120
```

The runner reports missing compilers, timeouts and incomplete loads as failures.
It prefers the Poly/ML executable selected by `PATH`, falling back to legacy
workspace and system locations when necessary.
The combined file embeds its surface example and checks it through the kernel;
it also rejects failed selected arithmetic checks. These checks do not
establish the soundness of the kernel itself.

## Conditional and partial definitions (MKTD1)

`GuardedDefinitions`, loaded by `newchecker/all.ML`, registers class-valued
conditional and partial definitions through the existing definition checker.
`define_conditional` takes `condition`, `when_true` and `when_false` callbacks;
`define_partial` takes `domain` and `value`. Both also take the ordinary definition
fields `name`, `params`, `extra_bound` and `lhs`. Callbacks are evaluated at
registration and their syntax is frozen. Arguments are object-level class expressions;
instantiation avoids variable capture and keeps domain formulas stable across calls.
List internal binders that need freshening in `extra_bound` and use the supplied
bound-variable list in your callbacks, as with ordinary definitions.

- `unfold_true` proves `condition → f(args) = true_branch`;
  `unfold_false` proves `¬condition → f(args) = false_branch`.
- `unfold_partial` proves `domain → f(args) = value`.
- `apply_true`, `apply_false` and `apply_partial` consume a kernel theorem of the
  required guard and return the equality in that theorem's context.
- `condition` and `domain` return the instantiated guard; `certificate` and
  `partial_certificate` expose the ordinary checked definition certificate.

Partial definitions use **explicit domains with totalized class values**: their
value outside the domain is `V`. This does not introduce undefined terms, and
`f(args) = V` does not imply that the arguments are outside the domain. `V` may
also be a valid value inside it. Branch proofs use existing conditional rules
and equality transitivity, without new axioms or unchecked postulates. This is
an SML library API; it does not add `.nbg` declaration syntax.

Run the executable example from `program/` after loading the library:

```sml
use "newchecker/all.ML";
use "../examples/guarded_definitions.ML";
```

## Layout

| Path | Contents |
|---|---|
| `program/nbgt/` | NBGT: kernel, a few theorems, display (frozen) |
| `program/base/` | BASE: kernel, a few theorems, display (frozen) |
| `program/newchecker/`, `program/types/` | MKTD1 kernel (sealed `Thm`) and its theory library (`types/foundations.ML` is the load chain, `types/entries.ML` the numbered index) |
| `program/mktd3/` | MKTD3 kernel (`dependent_*.ML`) and its theorem library (`library_*.ML`, loaded by `verified_theorems.ML`) |
| `program/nbg/` | the `.nbg` front end: proofs are elaborated into MKTD3 terms checked by `DependentTypeChecker` |
| `program/odl/` | ODL bootstrap (lexer, parser, module loader; paused) |
| `program/site/` | generators of the website's pages and `generated/` data |
| `program/experiments/` | experiments (TPTP, tableaux, resolution, LCF); not part of either kernel |
| `program/` (top level) | loaders (`newchecker.ML`, `all_obelisk_modules.ML`), `variant_bridge.ML`, `ansii_parser.ML`; role of every file: `docs/PROGRAM_FILES.md` |
| `tests/sml_slices/` | SML regression slices; `tests/*.py` are Python tests around the SML code |
| `tools/` | `verify_kernels.sh`, `mktd3_axiom_footprint.ML` and helper scripts |
| `variants/` | loader entry points for MKTD1 and MKTD3 sessions |
| `docs/` | design documents (see below); `docs/plans/` numbered plans, `docs/bootstrap/` ODL bootstrap |
| `external/` | externally authored texts kept as received (books, opinions) |

## Documentation

- `FACTBOOK.md`: what the entities are (normative).
- `NOTATION.txt`: concrete notation in LaTeX, Unicode and ASCII (published on the website).
- `docs/PRESENTATION_RULES.md`: how the website displays formulas and symbols.
- `docs/glossary.txt`, `docs/decisions.txt`: the glossary and the design decisions (sources of the site pages `glossary/<part>.html` and `decisions/<part>.html`, one for mathematics and one for each system, built by `program/site/glossary_page.ML`).
- `docs/MATHEMATICAL_POINTS_OF_VIEW.md`, `docs/DECLARATION_OF_PRINCIPLES.md`: design rationale.
- `PROJECT.dev.md`: workflow and commands for contributors and agents.
- `docs/REMOVED_DOCUMENTS.md`: what was removed and how to restore it.

Issues are tracked in the local GitLab (project id 3).
