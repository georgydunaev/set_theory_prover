# Toward a proof assistant written in its own language

Decision: mktd3/self-hosting in `docs/decided/decisions.txt` (operator, 2026-12-18): the
programs are theory files (.obt). Tickets: GitLab project 3, label `self-hosting`.

## The route through theory files

1. A theory file of programs: the types they use and functions defined by computation rules
   (`examples/obt/programs.obt`). Done: `program/obt/obt_extract.ML` writes a checked file as
   an SML program (`obt_extract.ML.dev.md`).
2. The data of the type checker in a theory file: names as strings, terms, rules, blocks.
   Done: `program/obt/obt_type_checker.obt` with `occurs`, `same` and `subst`
   (`obt_type_checker.obt.dev.md`).
3. The type checker of theory files written in a theory file, in the order of
   `program/obt/obt_type_checker.ML`. Done: `program/obt/obt_type_checker.obt` (`obt_type_checker.obt.dev.md`).
4. Stage 1: the extracted program checks theory files and gives the same verdicts as
   `obt_type_checker.ML` on every `.obt` file directly in `program/obt`, `program/obt/std` and `examples/obt` (not on `texts/`). Stage 2: it checks its own file.
   Done: `tests/test_obt_type_checker_verdicts.py`. Fixpoint: the program extracted by the stage-1
   program from its own file is the same text. Done: the extractor is in the same theory file
   (`extract`), and `tests/test_obt_fixpoint.py` compares the texts. The runtime
   (`obt_runtime.ML`) and the SML compiler stay outside; step 6 replaces that compiler.
5. A translation with SML types instead of one universal value. It stays lazy, since nothing guarantees that a term has a normal form. Done:
   `program/obt/obt_extract_typed.ML` and `program/obt/obt_extract_typed.obt` (`obt_extract_typed.ML.dev.md`). It is the usual translation of programs (operator, 2026-12-31;
   from 2026-12-23 until then it stayed an experiment, because clarity counted more than speed). `obt_extract.ML` writes the programs that have no SML types.
   Times: `plans/PLAN_19_FASTER_PROGRAMS.md`.

6. CakeML, whose compiler is proved correct, as the target (#8523). Done: the type checker and the extractor, compiled by CakeML,
   check their own files and write themselves again, the same text. How, and what is still trusted:
   `program/experiments/cakeml/cakeml.dev.md`. `./obelisk compile FILE.obt -o PROGRAM --target cakeml` compiles any theory file that way; Poly/ML stays the default.
7. The proof checkers of the provers as theory files (Morty, 2026-12-30): next section.

8. Full self-hosting: what decides whether a proof is accepted, and what it states, is in theory files; the searches for proofs, the
   page generators and the tools stay as they are. Stages, of which Morty approved 0 to 3 (2026-12-31):
   - Stage 0. The self-hosted type checker finds rules through an index, and `./obelisk signatures FILE.obt` prints only the declarations of a file. Done.
   - Stage 1. It checks texts that use others: `program/obt/programs/check_after.obt` reads the used files as statements. Done:
     12 files of `texts/`, taken at random over all sizes, got the verdicts of `obt_type_checker.ML`, in 1 to 18 seconds each with the typed
     translation of step 5; 5 of them were also run with CakeML, in 2 to 22 seconds. Not all files were compared (`tools/check_with_obt.py`).
   - Stage 2. `tools/sml_to_obt.py` translates Standard ML programs to theory files with all types; its first lines say what it writes and what it
     refuses. Done, and tried on one checker, `nbgt/nbgt_pedestal.ML`: the type checker accepts the translation, which has 3 times the characters of
     the original, and it gives the same axioms, abbreviations and answers on random steps, right and wrong ones (`tests/test_sml_to_obt.py`). The
     translation is not kept as a file.
   - Stage 3, the readers and printers of statements. Done for NBGT: `nbgt/nbgt_reader.ML` and `nbgt/nbgt_print.ML` are translated without a change.
     The translation prints what the original prints, character by character: for all theorems of `nbgt/theorems.nbgt` with their proof steps, and for
     280 texts with one word changed, most of them refused with the same message. Not translated: the signs of the pages, and reading a file by its
     name.
     Done for the terms of MKTD3, the form in which its kernel prints statements and proofs: `mktd3/theories/theory_reader.ML` (changed in two places:
     it gives back no function that uses its position, and reads the characters from a vector) and `DependentSyntax.termToString`. Its 870 theorems come
     back character by character, 1.36 MB in 11 seconds; the test takes every ninth and 300 changed texts.
     Done for the statements of BASE: its reader is split, `base/base_syntax.ML` only parses. Translated with it are the definitions
     (`base_library.ML`), the expansion of a statement to a formula of the pedestal, and `base_print.ML` with the signs of the pages. The four files of
     the library give the same formulas and the same displayed statements in half a second, and 300 changed texts the same formulas or refusals. The
     parsed proofs are not compared, only the messages about their syntax.
     Not done, and why: the readers of `.mktd3` and `.mktd1` files also run proof searches, which keep references inside data and in lists of
     functions; the translator refuses this, and searches stay in Standard ML. Such a reader has to be split in two first, as that of BASE.
     Done for the statements of MKTDS too: `mktds/mktds_syntax.ML` reads definitions, schemes and theorems with their side conditions,
     `mktds/mktds_reader.ML` the proofs. The translation prints the same for the statements of all `.mktds` files, with definitions made for the test in
     place of those from Standard ML libraries, and for about 300 texts, most of them wrong.
     Stage 3 stops here (operator, 2027-01-01): the readers of `.mktd1` and `.mktd3` files and all proof searches stay in Standard ML.
   - Not begun: reading extracted programs back, and the program that writes out notation.
   The rules of the programs keep the types of all variables ([[mktd3/types-in-programs]]).

   Separate: a termination checker as an external tool (#8524). A second checker in Rust is not needed (operator, 2026-12-30).

## The proof checkers of the provers

Each prover gets a checker in `program/obt/checkers/`: a theory file that states the language, the axioms and the rules, and is a program
that reads recorded proofs and prints the theorems. The SML provers stay as they are, as the reference and as the place where proofs are
found. A checker is done when it accepts every recorded theorem of its system, prints the same statements as the prover, and
refuses broken proofs; a test with random proofs compares its verdicts with those of the prover, or with a model.

| System | State |
|---|---|
| BASE | done: `base_checker.obt` (`base_checker.obt.dev.md`), all axioms and theorems, 15 seconds; proved correct: `base_checker_correct.obt` |
| MKTD3 | done: `mktd3_checker.obt` (`mktd3_checker.obt.dev.md`), all definitions, axioms and theorems, 4 seconds; proved correct: `mktd3_checker_correct.obt` |
| MKTD1A | done: `mktd1a_checker.obt` (`mktd1a_checker.obt.dev.md`), all definitions, axioms and theorems, 3 minutes; proved correct: `mktd1a_checker_correct.obt` |
| NBGT | done: `nbgt_checker.obt` (`nbgt_checker.obt.dev.md`), all axioms and theorems, 1 second; proved correct: `nbgt_checker_correct.obt` |
| MKTD2 | done: `mktd2_checker.obt` (`mktd2_checker.obt.dev.md`), the machine of MKTD3 with the strict rules, all definitions, axioms and theorems, 13 seconds; proved correct, also for the strict rules: `mktd2_checker_correct.obt` |
| MKTDS | done: `mktds_checker.obt` (`mktds_checker.obt.dev.md`), all definitions, axioms, theorem schemes and theorems of the system, half a minute; the library of selector proofs in parts, about two hours; proved correct: `mktds_checker_correct.obt` |

All six checkers are proved correct. What each proof says and what it does not say: the `.dev.md` files.

### Not begun: that the program means what the theory file says

`checker_correct` is about the rules of the theory file. That the extracted program computes what they say has tests only
(`program/obt/obt_extract.ML.dev.md`). It is enough to prove: if the program gives a value for a closed term, then the term is equal to this value
by the rules. A guess from reading the extractor and the runtime, on 2026-12-31: 5,000 to 8,000 lines of theory file, against 2,200 lines for the
correctness proofs of BASE and NBGT together. The parts:

- a formal meaning of the target language, with memory cells (an argument is computed once and kept), functions and exceptions;
- the extractor split into one that builds the tree of the program and one that prints it;
- laws of substitution for terms whose bound variables have names;
- that each clause does what its rule says. The order of the clauses does not matter here, because each rule is an equation;
- about ten functions on numbers, bytes and strings that the runtime computes directly (`nativeKinds` in `obt_extract.ML`);
- that different names stay different in the text;
- that a term with a type keeps it while it computes. This is the most uncertain part: a theory file may contain any computation rules, so it may hold only
  for some files.

Still trusted after that: that this meaning is the one CakeML has. The proof of CakeML is in HOL4.

No short cut: the type checker does not compute a run of a checker itself. For a proof of one line by the checker of NBGT it gives up at its limit of 100,000 steps.

## The route through ODL (proposal of 2026-12-03)

The intended first target is the **MKTD1A proof checker implemented in MKTD3's
executable dependent language (ODL)**. This is a hosted checker. Implementing
MKTD3's own checker in ODL is a later self-hosting target. Implementing its
compiler in ODL and compiling that compiler with an earlier implementation is
compiler bootstrapping. These milestones are distinct; a compiler is not needed
to run the first hosted checker. An interpreter is the clearest initial runtime.

## What exists and what does not

- MKTD1A is implemented in SML, with a sealed theorem type and explicit proof
  constructors. Reflection, quotation and theory boundaries are essential parts
  of the eventual full target, not features silently omitted from its contract.
- MKTD3 has syntax, inference/checking, evaluation and an ODL parser in SML.
  Its .mktd3 mathematical front end is a separate elaboration route. ODL is the
  intended implementation language; .mktd3 index declarations are not already
  an executable implementation of the pedestal.
- The 2026-12-03 computation change makes literal NatRec work, exposes nat_rec
  in ODL, rejects malformed lexical input, and checks/runs the natural-number
  example. Primitive Nat is not yet identified with set-theoretic omega.
- The stage-zero ODLModule loader now implements transparent sequential modules
  by expanding earlier closed definitions and checking each result against an
  empty signature. tools/run_odl.sh executes a named entry. Recursive definitions
  and postulate declarations are rejected.

- Computational normalization beneath binders and fixed List, Sum and Tree types are now
  implemented. General inductive declarations and semantic/model obligations remain. A pedestal gate tests implementation behavior; it does not
  prove these obligations or consistency of the whole system.

## Stage 1: a dependable executable MKTD3 core

Keep Pi, Sigma, universes, Id, Nat, lambda/application, let and structural
recursion. Do not start with native code generation, optimization, general
recursion, reflection, filesystem effects or concurrency inside the pedestal.

1. Implemented: equality transport into Prop, with the reflexivity
   computation rule, before considering unrestricted J. Audit substitution,
   binder freshness, all AST traversals, parser/printer and export behavior.
   Derive class equality symmetry/transitivity/substitution and remove their
   postulates only after all users check against the derived terms. State the
   allowed elimination universe explicitly; do not add large elimination silently
   out of impredicative Prop.
2. Specify conversion precisely, then implement a small full normalizer
   (normalization by evaluation is a candidate, not an assumed requirement).
   Test beta beneath binders, capture, eta at appropriate types, dependent
   projections, numeral computation and definitions. Resource exhaustion is a
   distinct failure, never successful equality and never a false theorem.
3. Add finite algebraic data: Bool, Option/Result, lists, and AST constructors
   with structural recursion. Prefer an explicit checked inductive interface
   with strict positivity and universe rules; initially a fixed small signature
   is easier to audit. Avoid encoding the whole pedestal as opaque natural numbers
   merely to claim self-hosting. Strong data belongs in Type, not encoded Prop
   existentials from which witnesses cannot be extracted.
4. Add sequential, nonrecursive transparent definitions/modules. Separate the
   immutable signature (types and checked bodies) from lexical variables.
   Check a body before registration, reject cycles and duplicate names, and
   make evaluation and conversion use the same definition semantics. Do not
   introduce an unrestricted axiom-registration escape hatch.
5. Define the concrete ODL subset with parser/printer tests and explicit errors.
   Accept only supported syntax. Test source-to-AST meaning separately from
   checking the resulting AST. A theorem about the wrong translated statement
   is not an adequate front-end correctness result.

Acceptance: real ODL programs exercise data traversal and dependent recursion;
accepted and refused examples pass the gate; operational rules and model text
agree. The SML evaluator remains the stage-zero runtime. It provides AST values,
allocation and execution/resource accounting. File input/output stays in a thin
untrusted driver that supplies complete inputs and displays structured results.

## Stage 2: resolve the model obligations relevant to the target

Keep an explicit ledger of intended differences and unresolved claims. The hosted checker can proceed once the obligations for its executable subset are
settled. Track the obligations for the rest of the calculus separately.

- MKTD3: validate semantic postulates in the intended universe model, justify
  the chosen conversion and elimination rules, and preserve the distinction
  between Prop existentials and Type data. Reconcile genuine Sigma/Pi carriers
  with the set-theoretic interpretation before claiming a carrier bridge.
- MKTD1A: settle reflective evaluation/truth dependencies and admissible
  assignments; justify each admitted reflective schema. Keep the agreed
  object-level predicate and one-step explicit substitutions unless a concrete
  proof requires a change. The axioms are one table since 2026-12-31
  (plans/archive/PLAN_5_AXIOM_TABLE.md).
- Prove or precisely delimit the correspondence of the executable rules to
  these models. A stronger reference calculus does not automatically validate a
  partial implementation, and a hosted implementation does not prove its host
  sound. Internal verification must not be presented as an unconditional proof
  of the assistant's own consistency.

Relevant existing obligations:
reflective semantics (#8300),
MKTD3 postulates,
elaboration fidelity (#8280),
product carriers (#8296).

Acceptance: the exact subset selected for hosting has a documented semantic
contract and explicit assumptions. Full reflective MKTD1A is blocked on its
corresponding semantic obligations, even if a propositional pilot is ready.

## Stage 3: a small MKTD1A checker in ODL

The implicational pilot is implemented using fixed finite data. K and S map to
MKTD1A A1 and A2; MP uses the same minor/major order. A 60-case differential suite
checks accepted conclusions and rejected proof trees. The proof-producing ODL
variant returns an error or a proof of the requested formula under every atom
valuation. Its generic dependent type is checked with no postulates. This is a
hosted fragment, not completion of the full MKTD1A target or the model obligations
in Stage 2.

First target: formulas built from atoms and implication; proof syntax for the
selected existing propositional axiom schemas and modus ponens. Write down the
exact correspondence to existing MKTD1A constructors before coding. The result
must include the checked conclusion; callers compare it to their requested
conclusion. A bare boolean on a proof file is insufficient.

Use explicit algebraic ASTs and structural recursion. Introduce bound-variable
indices when adding quantifiers, with readable named pretty-printing at the
boundary. Do not add string-based substitution to the trusted core for
convenience. Errors are Result values; out-of-resources and malformed input are
separate outcomes. Only successful checking can construct a checked-result
value. If ODL cannot yet enforce an abstract theorem interface, keep this
checker experimental rather than pretending that a public constructor is sealed.

Acceptance: a corpus of accepted and deliberately rejected proofs is checked by
both implementations; every accepted conclusion matches; mutations of formulas,
rule names and premises fail. Differential tests are evidence, not the soundness
proof. Add the soundness argument/derivation for this exact subset separately.

Extend in reviewable increments: contexts and quantifiers; class terms and a
closed axiom signature; conservative definitions and side conditions; then
quotation/reflection with the model restrictions proved in Stage 2. Maintain a
coverage matrix. Unsupported constructors must fail explicitly. Do not claim
full MKTD1A compatibility while a constructor is missing or treated as an axiom.

## Stage 4: a second implementation of MKTD3 in ODL

Port syntax operations, type formation, conversion and checking after the hosted
MKTD1A pilot gives experience with the language. Run the ODL checker under the SML
interpreter and compare judgments, errors and resource outcomes. Keep SML as an
independent reference. Include malformed contexts, variable capture, universe
boundaries and definition cycles, not only the mathematical library.

Trust still includes the SML runtime executing the type checker. Merely storing an
ODL checker as a string and dispatching to an SML checker is not self-hosting.
The ODL implementation must actually traverse and check the proof/type data.

## Stage 5: optional compiler bootstrap

Only if compilation serves clarity or distribution, choose a tiny explicit
bytecode and interpreter before a native backend. Specify each instruction and
its correspondence to the ODL operational semantics. First use an SML compiler
(stage zero), then an ODL compiler (stage one), then compile that compiler with
stage one (stage two). Compare deterministic outputs where applicable and run
semantic tests; matching binaries alone do not prove compiler correctness.

The eventual trusted execution chain includes the chosen runtime/backend and
its implementation assumptions. Preserve an interpretable reference path.
Performance, proof erasure and aggressive optimization are deferred until there
is a compelling clarity or deployment need and a semantic justification.

## Next implementation decision

The implemented pilots are documented in [BOOTSTRAP.md](../reference/bootstrap/BOOTSTRAP.md): the
stage-zero runner, full computational normalization and inspection, fixed lists,
sums and trees, an instruction-list arithmetic mktd3/compiler/VM (including a finite-tree
variant with a checked general stack invariant), and finite-data ODL
checkers for K/S/MP proofs. The JSON proof boundary uses the proof-producing
checker. Its successful result carries a universally quantified validity proof;
caller-supplied success flags or arbitrary axiom constructors are not accepted.
The older Church/prefix checker remains an explicitly labeled prototype.

[COMPUTATION_CONTRACT.md](../reference/bootstrap/COMPUTATION_CONTRACT.md) separates computational
normalization from nonterminating mathematical definition exposure.
[BOOTSTRAP_CORRECTNESS.md](../reference/bootstrap/BOOTSTRAP_CORRECTNESS.md) distinguishes the checked
soundness contract of the certified fragment and the finite-tree compiler's
checked stack invariant from mathematical arguments for the older prototypes. Next: prove the pure core's metatheory and the
implementation correspondences, provide general readable inductive declarations,
and extend the coverage matrix before full hosting. No trusted SML component
has been retired, and this compiler has not compiled itself.
