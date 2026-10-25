# Obelisk Architectural Approaches Taxonomy

Per author instructions:
> *"There were some different approaches, do not mix them, better put them in different folders. Work only on the one that leaded to creation on the demo. It was the best one."*

This directory isolates the historical and exploratory proof assistant approaches developed during the project's evolution, cleanly separating them from the **winning architecture that produced the Obelisk Demonstration**.

---

## 1. The Winning Architecture: Foundational Demonstration Engine (`program/`)
- **Core Truth Source**:
  - `program/types/foundations.ML` (Georgy Dunaev, Jul 28 2026): Pure higher-order set/class foundations.
  - `program/types/entries.ML` & `program/types/demo.ML`: Formal logging and presentation of Propositional Logic, Predicate Logic, Set/Class Foundations, Tactics, and Metatheory.
  - `program/newchecker.ML` (Mar 13 2026): 12,137-line host sequent calculus engine and type system.
- **Obelisk Dependent Language & Verified Prover**:
  - `program/dependent_syntax.ML`, `dependent_lexer.ML`, `dependent_parser.ML`, `dependent_eval.ML`, `dependent_typechecker.ML`, `obelisk_compiler.ML`: SML-syntax value-dependent functional language ("compile to check").
  - `program/demo_types.ML`: All axioms, definitions, and theorems from the Obelisk Demonstration verified as types of objects.
  - `program/nat_prover.ML`: Constructive Natural Numbers Prover emitting proofs as programs with `NatRec`.
  - `program/verified_theorems.ML`: 40 formal mathematical theorems with certified Obelisk proof programs.
  - `program/all_obelisk_modules.ML`: Master PolyML compilation driver.

---

## 2. Isolated Approaches in this Directory
1. [`early_checker_prototype/`](./early_checker_prototype/):
   - First-generation classical Morse–Kelley sequent calculus engine (`checker.ML`, `debrujin.ML`, `copy_content.ML`).
   - **Important Note (Oct 25 User Directive — Problem 7):** The 4,941-line block in `checker.ML` (lines 233–5173) is **good, valuable working code** that had been temporarily commented out for simplicity of development while testing short scratch snippets (`Theory_sig` and `STLC`). It has now been restored (uncommented). In general, the largest commented-out chunks of code in `.ML` files (`checker.ML`, `DEPRECATED/computation-free.ML`, `types/PreChar.ML`, `newchecker.ML`) are good code temporarily commented out during development — never treat them as dead code or delete them.
2. [`lambda_calculus_strings/`](./lambda_calculus_strings/):
   - Untyped and simply-typed lambda calculus with string AST manipulation (`lang.ML`, `language.ML`, `lambda.ML`, `untyped_lam.ML`, `program.ML`, `QUOTE_SML_DEADEND.ML`, etc.).
   - Explicitly marked as dead-ends / obsolete prototypes prior to the dependent type system.
3. [`coq_rocq_transpiler/`](./coq_rocq_transpiler/):
   - Experimental Rocq / Coq translator definitions (`roqc/`).
4. [`types/outdated_drafts/`](../types/outdated_drafts/):
   - Early discarded type theory drafts (`outdated_1st_attempt.ML`, `newesttt.ML`, `epyt.ML`).
