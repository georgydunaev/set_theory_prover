# set_theory_prover (Obelisk)

To work on the code, begin with the one-page guide [`PROJECT.dev.md`](PROJECT.dev.md).

Obelisk is a proof assistant for **MKTD1A, MKTD2 and MKTD3**. These systems formalize Morse–Kelley class theory with global choice and Tarski's axiom of
universes (the core), together with experimental extensions of the project's own, listed in
`docs/reference/extensions.txt`. Obelisk is written in Standard ML and runs with Poly/ML. A linter
keeps the one-file bundle of MKTD3 within the part of the language that the verified compiler CakeML should accept, but CakeML has not compiled it yet. The project website, generated from this repository, is
<https://obeliskproofassistant.github.io>.

The repository also contains **NBGT**, a minimalistic proof checker for the finite axiomatization of
NBG class theory with Tarski's axiom (`program/nbgt/`). **BASE** (`program/base/`) is a minimal
checker for Morse–Kelley class theory with global choice and Tarski's axiom. Each of its axioms is a single formula, some with
metavariables; it has no axiom schema. **MKTDS** (`program/mktds/`) is the same class theory with schemes of axioms and
theorems, whose side conditions are proved in the theory itself. The proof assistants are, in order, NBGT, MKTDS, MKTD1A, MKTD2, MKTD3, BASE. Each
except MKTD2, which is a part of MKTD3, has its own *pedestal*: the small part that decides whether a proof is correct
(`FACTBOOK.md` §1).

**ZFCT** is the set theory ZFC with Tarski's axiom; it has no pedestal and is written down as a theory
file (`program/obt/zfct.obt`), which declares the rules by which it is checked. **ROCQ**, **LEAN3** and **LEAN4** are the type theories of the proof assistants Rocq,
Lean 3 and Lean 4, written down in the same way (`program/obt/rocq.obt`, `lean3.obt`, `lean4.obt`). **HoTT** is homotopy type
theory, with function extensionality proved from univalence (`program/obt/hott.obt`), and **DIHoTT** extends it with a directed interval (`program/obt/dihott.obt`). **AnTT** is the cubical
type theory of Anthropic's proof assistant AnTT (`program/obt/antt.obt`). **HiObTT** is higher observational type theory (`program/obt/hiobtt.obt`), and **CuAgda**
the cubical type theory of Cubical Agda (`program/obt/cuagda.obt`). **SimplexTT** is a directed type theory that a program of the project
made from the category of simplexes (`program/obt/simplextt.obt`, `docs/explain/THEORY_FACTORY.md`).
**ISABELLE** is the logic of the proof assistant Isabelle: the framework Pure with the object logic HOL (`program/obt/isabelle.obt`).
**Metamath** is the language Metamath with the axioms of its database `set.mm` (`program/obt/metamath.obt`).

`GOALS.txt` (in general) and `GOALS_DETAILED.txt` (in detail) say what the project aims at and how to tell
whether each aim is reached. The proposed requirements for accepting a release are in `docs/want/REQUIREMENTS.txt`.

The systems use different judgments (see `FACTBOOK.md` §1):
- **NBGT**: classical first-order logic with an abstract type of theorems. Pedestal:
  `program/nbgt/nbgt_pedestal.ML`.
- **MKTDS**: natural deduction with metavariables, schemes and definitions. Pedestal:
  `program/mktds/mktds_pedestal.ML`.
- **MKTD1A**: a classical sequent calculus with explicit derivation trees. Pedestal:
  `program/mktd1/pedestal/`.
- **MKTD3**: a dependent type theory with propositions as types, made classical by postulates.
  Pedestal: `program/mktd3/pedestal/`.
- **MKTD2**: the part of MKTD3 in which every type is a predicate on classes. It uses the MKTD3
  pedestal and a strict check (`program/mktd2/mktd2_classification.ML`).
- **BASE**: the same kind of logic as NBGT, with metavariables and class terms. Pedestal:
  `program/base/base_pedestal.ML`.

## Tutorials

A short tutorial for each system but MKTDS, for readers with a programming background: install, a first
proof, a rejected proof, and the commands.
- `docs/explain/tutorials/nbgt_tutorial.pdf`, `docs/explain/tutorials/base_tutorial.pdf`: proofs as Standard ML
  programs that call a minimal pedestal, run with `poly`.
- `docs/explain/tutorials/mktd1_proofs_tutorial.pdf`: the first proofs in MKTD1A, written in steps in a `.mktd1` file and
  checked with `./obelisk check FILE.mktd1`, or typed step by step into `./obelisk session`, which answers each step;
  no programming is needed. `mktd1_reader_sheet.pdf` in the same folder has the language on one page, with an exercise.
- `docs/explain/tutorials/mktd1_tutorial.pdf`: proofs as pedestal-API programs in Standard ML, checked
  with `bash tools/mktd1_check.sh FILE.ML`.
- `docs/explain/tutorials/mktd2_tutorial.pdf`: `.mktd3` files under the strict rules, checked with
  `./obelisk compile --strict FILE.mktd3`.
- `docs/explain/tutorials/mktd3_tutorial.pdf`: proofs as typed terms in `.mktd3` files, checked with
  `./obelisk compile FILE.mktd3`.
- `docs/explain/tutorials/obt_tutorial.pdf`: theory files, which declare their types by their rules and prove theorems
  from them, checked with `./obelisk compile FILE.obt`. `./obelisk view FILE.obt` shows a file with colours
  (`--html PAGE.html` writes a page), `./obelisk signatures FILE.obt` only its declarations. `./obelisk obt FILE.mktd3 -o FILE.obt`
  writes the theorems of a `.mktd3` file in this form; the files of `examples/obt/` that say so at their beginning are generated in this way. The standard library of theory
  files is `program/obt/std/`.

Programs in theory files have their own tutorial, `docs/explain/tutorials/compiler_tutorial.pdf`.

The examples of the tutorials are in `examples/tutorial/`; `bash tools/build_tutorials.sh` runs them and
typesets the PDFs with the outputs the tools print.

## Verify

```bash
# From the root of the set_theory_prover checkout
bash tools/verify_pedestals.sh             # about 15 minutes: pedestals, MKTD3 library and bootstrap regression slices
bash tools/verify_pedestals.sh --changed   # only the steps that read a file changed since they passed; needs strace
bash tools/verify_pedestals.sh --full --because "REASON"   # every step, also the full MKTD1A library, and the slow regression suites
```

What is proved, and from which axioms, is reported only by generated output:
- `obeliskproofassistant.github.io/generated/theory_db.json`: MKTD1A entries with proof
  constructors, axioms used and definitions used.
- `docs/generated/MKTD3_AXIOM_FOOTPRINT.txt`: which MKTD3 postulates each theorem rests on.

With the website checked out alongside this repository, this command looks up an identifier
and also shows the revision that produced the reports and the revisions of the local checkouts:

```sh
python3 tools/theorem_lookup.py --provenance thm_universal_class_is_class_universe
```

The lookup checks the report digests when the export includes a fingerprint.
To validate the reports against this checkout and its pedestal pass receipt, run
`python3 tools/pedestal_pass.py check-reports ../obeliskproofassistant.github.io/generated`. Do this after a full site
run; the receipt names the commit of that run.

### Run an extracted program

```sh
./obelisk interpret examples/bootstrap/extraction.odl certifiedAdd 4 9
./obelisk compile examples/bootstrap/extraction.odl certifiedAdd -o ./certifiedAdd
./certifiedAdd 4 9
```

Both commands that execute the program print `13`. A theory file with a function `main` becomes an executable with
`./obelisk compile examples/obt/calculator.obt -o ./calculator`; with `--target cakeml` the
verified compiler CakeML compiles it ([how](program/experiments/cakeml/cakeml.dev.md)). `examples/obt/parity.obt` is a program over an abstract
type of numbers with a theorem about all such programs ([explanation](docs/explain/ABSTRACT_PROGRAMS.md)), and `examples/obt/totals.obt` a
server that is proved to answer each request in time ([explanation](docs/explain/LATER.md)). The [extraction walkthrough](docs/reference/bootstrap/BOOTSTRAP.md)
also shows how to export the standalone Standard ML source.

### Check one file, or what has changed

`./obelisk check` without a file runs the checks that the changes since `main` need.

`./obelisk` works on one source file: `check`, `session`, `compile`, `run`, `extract`, `termination`, `view`, `obt`, and for ODL
`inspect` and `interpret` (`./obelisk --help`).

```bash
./obelisk check program/mktd3/examples/verified_proofs_of.mktd3 --json
```

A proof in pedestal-term notation is checked by the MKTD3 pedestal (`DependentTypeChecker`) as written. A proof
expression is first translated to a pedestal term (`ProofExpressionToPedestal`); then the pedestal checks that term against its declared
statement (names: FACTBOOK, "The parts of MKTD3"). A `.mktd3` file is of the theory MKTD3 (`theory MKTD3;`).
A `.obt` file is checked by the rules it declares or uses. A `.ML` file is only run: that establishes no
theorem by itself.

For compilation checks and a portable combined source file:

```bash
python3 tools/run_ml_safe.py --check-all --timeout 120
```

The runner reports missing compilers, timeouts and incomplete loads as failures.
It prefers the Poly/ML executable selected by `PATH`, falling back to known
workspace and system locations when necessary.
The combined file embeds its surface example and checks it through the pedestal;
it also rejects failed selected arithmetic checks. These checks do not
establish the soundness of the pedestal itself.

## Conditional and partial definitions (MKTD1A)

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
- `apply_true`, `apply_false` and `apply_partial` consume a pedestal theorem of the
  required guard and return the equality in that theorem's context.
- `condition` and `domain` return the instantiated guard; `certificate` and
  `partial_certificate` expose the ordinary checked definition certificate.

Partial definitions use **explicit domains with totalized class values**: their
value outside the domain is `V`, the class of all sets. This does not introduce undefined terms, and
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
| `program/` | the SML sources, one folder per system (`nbgt/`, `mktds/`, `base/`, `mktd1/`, `mktd2/`, `mktd3/`), plus `obt/` (theory files and their checker), `shared/`, `bridge/`, `site/` (pages across systems) and `experiments/`; layout and which folder may load which: `program/README.md`; role of every file: `docs/generated/PROGRAM_FILES.md` |
| `tests/sml_slices/` | SML regression slices; `tests/*.py` are Python tests around the SML code |
| `tools/` | programs that check, generate and publish: `docs/reference/COMMANDS.md` |
| `docs/` | design documents (see below); `docs/want/STATE.md` the state of the work, `docs/want/plans/` numbered plans, `docs/reference/bootstrap/` ODL bootstrap |
| `external/` | externally authored texts kept as received (books, opinions) |

## Documentation

- `FACTBOOK.md`: what the entities are (normative).
- `NOTATION.txt`: concrete notation in LaTeX, Unicode and ASCII (published on the website).
- `docs/want/PRESENTATION_RULES.md`: how the website displays formulas and symbols.
- `docs/reference/glossary.txt`, `docs/decided/decisions.txt`: the glossary and the design decisions (sources of the site pages `glossary/<part>.html` and `decisions/<part>.html`, one for mathematics and one for each system, built by `program/mktd1/site/glossary_page.ML`).
- `docs/explain/`: design rationale, papers and tutorials.

Issues are tracked on [GitHub](https://github.com/georgydunaev/set_theory_prover/issues).
