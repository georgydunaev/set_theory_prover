# set_theory_prover (Obelisk)

Obelisk is a proof assistant for **MKTD1, MKTD2 and MKTD3**, which formalize Morse–Kelley class theory with global choice and Tarski's axiom of
universes (the core), together with experimental extensions of the project's own, listed in
`docs/reference/extensions.txt`. It is written in Standard ML (Poly/ML, kept portable to
CakeML). The project website, generated from this repository, is
<https://obeliskproofassistant.github.io>.

The repository also contains **NBGT**, a minimalistic proof checker for the finite axiomatization of
NBG class theory with Tarski's axiom (`program/nbgt/`). **BASE** (`program/base/`) is a minimal
checker for Morse-Kelley class theory with Tarski's axiom: 14 axioms with metavariables, 4 rules, no
axiom schema. The proof assistants are, in order, NBGT, MKTD1, MKTD2, MKTD3, BASE (`FACTBOOK.md` §1).
**ZFCT** is the set theory ZFC with Tarski's axiom; it has no kernel and is written down as a theory
file (`program/obt/zfct.obt`). **ROCQ** and **LEAN** are the type theories of the proof assistants Rocq
and Lean 4, written down in the same way (`program/obt/rocq.obt`, `program/obt/lean.obt`). **HoTT** is homotopy type
theory, with function extensionality proved from univalence (`program/obt/hott.obt`). **AnTT** is the cubical
type theory of Anthropic's proof assistant AnTT (`program/obt/antt.obt`).

What the project aims at, and how to tell whether each aim is reached: `GOALS.txt` (in
general) and `GOALS_DETAILED.txt` (in detail).
Proposed release acceptance
requirements are in `docs/want/REQUIREMENTS.txt`.

The systems use different judgments (see `FACTBOOK.md` §1):
- **NBGT**: classical first-order logic with an abstract type of theorems. Kernel:
  `program/nbgt/nbgt_kernel.ML`.
- **BASE**: the same kind of logic with metavariables and class terms. Kernel:
  `program/base/base_kernel.ML`.
- **MKTD1**: a classical sequent calculus with explicit derivation trees. Kernel:
  `program/mktd1/kernel/`.
- **MKTD3**: a dependent type theory with propositions as types, made classical by postulates.
  Kernel: `program/mktd3/kernel/dependent_typechecker.ML` and `program/mktd3/kernel/dependent_eval.ML`.

## Tutorials

A short tutorial for each system, for readers with a programming background: install, a first
proof, a rejected proof, and the commands.
- `docs/explain/tutorials/nbgt_tutorial.pdf`, `docs/explain/tutorials/base_tutorial.pdf`: proofs as Standard ML
  programs that call a minimal kernel, run with `poly`.
- `docs/explain/tutorials/mktd1_tutorial.pdf`: proofs as kernel-API programs in Standard ML, checked
  with `bash tools/mktd1_check.sh FILE.ML`.
- `docs/explain/tutorials/mktd2_tutorial.pdf`: `.mktd3` files under the strict rules, checked with
  `./obelisk compile --strict FILE.mktd3`.
- `program/obt/types.obt`: a theory file, which declares its types by their rules and proves theorems
  from them. Check it with `./obelisk compile FILE.obt`; show it with colours with
  `./obelisk view FILE.obt` (`--html PAGE.html` writes a page). `./obelisk obt FILE.mktd3 -o FILE.obt`
  writes the theorems of a `.mktd3` file in this form; `examples/obt/` is generated so. Tutorial:
  `docs/explain/tutorials/obt_tutorial.pdf`.
- `docs/explain/tutorials/mktd3_tutorial.pdf`: proofs as typed terms in `.mktd3` files, checked with
  `./obelisk compile FILE.mktd3`.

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
- `docs/generated/MKTD3_AXIOM_FOOTPRINT.txt`: which MKTD3 postulates each theorem rests on.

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

Both commands that execute the program print `13`. A theory file with a function `main` becomes an executable with
`./obelisk compile examples/obt/calculator.obt -o ./calculator`. The [extraction walkthrough](docs/reference/bootstrap/BOOTSTRAP.md)
also shows how to export the standalone Standard ML source.

### Command-line proof checking

```bash
./obelisk theorem proofEqSym --normalize --json
./obelisk compile program/mktd3/examples/verified_proofs_of.mktd3 --json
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

The CLI elaborates `.mktd3` proofs through `NBGKernelBridge` and checks their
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
kernel axiom, and `examples/nbg_verified_programs.mktd3` contains an undeclared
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

`GuardedDefinitions`, loaded by `mktd1/main/all.ML`, registers class-valued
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
an SML library API; it does not add `.mktd3` declaration syntax.

Run the executable example from `program/` after loading the library:

```sml
use "mktd1/main/all.ML";
use "../examples/guarded_definitions.ML";
```

## Layout

| Path | Contents |
|---|---|
| `program/` | the SML sources, one folder per system (`nbgt/`, `base/`, `mktd1/`, `mktd2/`, `mktd3/`), plus `shared/`, `bridge/`, `site/` (pages across systems) and `experiments/`; layout and which folder may load which: `program/README.md`; role of every file: `docs/generated/PROGRAM_FILES.md` |
| `tests/sml_slices/` | SML regression slices; `tests/*.py` are Python tests around the SML code |
| `tools/` | `verify_kernels.sh`, `mktd3_axiom_footprint.ML` and helper scripts |
| `docs/` | design documents (see below); `docs/want/plans/` numbered plans, `docs/bootstrap/` ODL bootstrap |
| `external/` | externally authored texts kept as received (books, opinions) |

## Documentation

- `FACTBOOK.md`: what the entities are (normative).
- `NOTATION.txt`: concrete notation in LaTeX, Unicode and ASCII (published on the website).
- `docs/want/PRESENTATION_RULES.md`: how the website displays formulas and symbols.
- `docs/reference/glossary.txt`, `docs/decided/decisions.txt`: the glossary and the design decisions (sources of the site pages `glossary/<part>.html` and `decisions/<part>.html`, one for mathematics and one for each system, built by `program/mktd1/site/glossary_page.ML`).
- `docs/explain/`: design rationale, papers and tutorials.
- `PROJECT.dev.md`: workflow and commands for contributors and agents.

Issues are tracked in the local GitLab (project id 3).
