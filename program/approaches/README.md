# Obelisk Architectural Approaches Taxonomy (User Directive #15)

Per User Directive #15:
> *"In set_theory_prover/, multiple implementations (types/foundations.ML, newchecker.ML, checker.ML) co-exist. Agents are explicitly allowed to create subprojects and copy code so that all approaches are actively developed, implemented, and maintained. Never delete or discard one approach in favor of another."*

This directory isolates and actively maintains all foundational proof assistant approaches developed during the project's evolution, cleanly separating them while ensuring every approach has dedicated entry points, test runners, and ongoing maintenance.

---

## 1. Co-Existing Active Subprojects & Proof Assistant Variants

See also the top-level **[`../../variants/`](../../variants/README.md)** directory for the two overarching Proof Assistant Variants:
- **[Variant 1 (`../../variants/variant1_first_order/README.md`)](../../variants/variant1_first_order/README.md)**: 1st-Order NBG/MK Proof Assistant (`Stmt`, `Enc`/`Dec`/`Emb`, `ProofsOf`, `Theorems`, Dual Semantics of `typetheory.ML`).
- **[Variant 2 (`../../variants/variant2_higher_order/README.md`)](../../variants/variant2_higher_order/README.md)**: Higher-Order RoqC-style Formulas-as-Types Proof Assistant (`nbg_compiler.ML`, `verified_theorems.ML`, bidirectional translation bridge `program/variant_bridge.ML`).

### A. [`foundations/`](./foundations/) (Higher-Order Set & Class Foundations)
- **Primary Source:** `program/types/foundations.ML`, `program/types/entries.ML`, `program/types/demo.ML`
- **Lead Author:** Georgy Dunaev (Jul 28, 2026)
- **Role:** Pure higher-order set and class theory foundations, propositions-as-types, and the formal statement catalogue of the Obelisk Demonstration.
- **Entry Point:** `approaches/foundations/entry.ML`
- **Test Runner:** `python3 -m unittest program/approaches/foundations/test_foundations.py`

### B. [`newchecker/`](./newchecker/) (Host Sequent Calculus Engine)
- **Primary Source:** `program/newchecker.ML` (Mar 13, 2026)
- **Role:** 12,137-line host sequent calculus engine, constructive logic deduction rules, cut elimination, and term structure definitions.
- **Entry Point:** `approaches/newchecker/entry.ML`
- **Test Runner:** `python3 -m unittest program/approaches/newchecker/test_newchecker.py`

### C. [`classic_checker/`](./classic_checker/) (First-Generation Sequent Calculus Engine)
- **Primary Source:** `approaches/early_checker_prototype/checker.ML`
- **Role:** Classical Morse–Kelley sequent calculus engine with full 4,941 lines of restored working code (Oct 25 User Directive — Problem 7) and de Bruijn representation.
- **Entry Point:** `approaches/classic_checker/entry.ML`
- **Test Runner:** `python3 -m unittest program/approaches/classic_checker/test_classic_checker.py`

---

## 2. Exploratory & Transpilation Prototypes
- [`lambda_calculus_strings/`](./lambda_calculus_strings/): Untyped and simply-typed lambda calculus with string AST manipulation.
- [`coq_rocq_transpiler/`](./coq_rocq_transpiler/): Experimental Rocq / Coq translator definitions.
- [`types/outdated_drafts/`](../types/outdated_drafts/): Early type theory drafts.

---

## 3. Automated Subproject Test Suite
Run the full multi-approach test suite at any time:
```bash
python3 -m unittest tests/test_multi_approach_subprojects.py
```
