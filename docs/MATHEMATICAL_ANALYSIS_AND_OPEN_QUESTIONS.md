# Mathematical Analysis & Open Questions: Morse-Kelley Foundations in Obelisk

**Author:** External AI Process (Mathematical Logician Persona)  
**Target:** [`set_theory_prover`](file:///botworkspace/set_theory_prover)  
**Date:** October 2026  

---

## 1. Context & Purpose
This document provides an in-depth mathematical analysis of the formal logic foundations of Obelisk implemented across [`formal/morse_kelley_definitions.md`](file:///botworkspace/set_theory_prover/formal/morse_kelley_definitions.md), [`program/verified_theorems.ML`](file:///botworkspace/set_theory_prover/program/verified_theorems.ML), [`program/nbg_compiler.ML`](file:///botworkspace/set_theory_prover/program/nbg_compiler.ML), [`program/dunaev_pairs.ML`](file:///botworkspace/set_theory_prover/program/dunaev_pairs.ML), and [`export/morse_kelley.p`](file:///botworkspace/set_theory_prover/export/morse_kelley.p).

The goal is to formally identify foundational ambiguities, inconsistencies, and semantic gaps for resolution in future kernel milestones.

---

## 2. Detailed Mathematical Analyses

### 2.1 The Classical-Constructive Semantic Paradox in the SML Compiler
In [`docs/architecture_sml_pivot.md`](file:///botworkspace/set_theory_prover/docs/architecture_sml_pivot.md), the architecture asserts:
$$\text{Mathematical Theorems of Morse-Kelley} \iff \text{Types}$$
$$\text{Formal Proofs} \iff \text{Well-Typed Expressions}$$

However:
1. **Classical Logic vs Curry-Howard:** Morse-Kelley is a classical theory with higher consistency strength than ZFC ($\text{Con}(\text{MK}) \implies \text{Con}(\text{ZFC} + \text{inaccessible cardinal})$). It contains the Law of Excluded Middle ($\forall P.\ P \lor \neg P$).
2. **Computational Inhabitance:** In a constructive type system, an inhabitant of `TSum (P, TArrow (P, TBottom))` provides a decider for $P$. Since provability in MK is undecidable, such an inhabitant cannot exist constructively.
3. In [`program/verified_theorems.ML`](file:///botworkspace/set_theory_prover/program/verified_theorems.ML), classical principles are assumed as uninterpreted constant tokens:
   ```sml
   ("ax_dneg_elim", Pi ("P", TProp, Pi ("_", Impl (Impl (Var "P") (Const "False")) (Const "False"), Var "P")))
   ("ax_peirce", Pi ("P", TProp, Pi ("Q", TProp, Pi ("_", Impl (Impl (Var "P") (Var "Q")) (Var "P"), Var "P"))))
   ```
   **Question for the Kernel:** When evaluating or converting dependent types in [`program/dependent_eval.ML`](file:///botworkspace/set_theory_prover/program/dependent_eval.ML), terms containing `ax_peirce` cannot reduce. Does this mean the compiler is an LCF-style proof certificate validator rather than a true constructive dependent language?

### 2.2 Proof Programs in `verified_theorems.ML`
While Propositional Logic (A01–A12) has constructive $\lambda$-combinators, **every set-theoretic theorem in Part 3 has no derivation**:
```sml
val thm_21_def_isSet         = { ... , proofProgram = Const "plan_isSet_def" }
val thm_26_ax_extensionality = { ... , proofProgram = Const "plan_extensionality" }
val thm_27_ax_heredity       = { ... , proofProgram = Const "plan_heredity" }
val thm_32_ax_global_choice  = { ... , proofProgram = Const "plan_global_choice" }
```
Each theorem is simply mapped to an axiomatic constant declared in `globalTheoremContext`. Where are the real derivations of theorems from the primitive axioms?

### 2.3 Global Choice on Proper Classes
Axiom 8 in [`formal/morse_kelley_definitions.md`](file:///botworkspace/set_theory_prover/formal/morse_kelley_definitions.md) and [`program/verified_theorems.ML`](file:///botworkspace/set_theory_prover/program/verified_theorems.ML) postulates Global Choice on arbitrary classes:
$$\forall A.\ (\exists x.\ x \in A) \implies \text{choice}(A) \in A$$
In classical class theory with impredicative comprehension, if `choice` is not extensional ($A = B \implies \text{choice}(A) = \text{choice}(B)$), defining classes containing `choice` terms introduces logical contradictions. Does the typechecker enforce extensionality of `choice`?

### 2.4 Dunaev Tagged Ordered Pairs
In [`program/dunaev_pairs.ML`](file:///botworkspace/set_theory_prover/program/dunaev_pairs.ML), tagged pairs are defined as an inductive ML datatype (`TaggedPair of Tag * SetTerm * SetTerm`). In [`Obelisk.lean`](file:///botworkspace/obeliskproofassistant.github.io/Obelisk.lean), they are defined set-theoretically via double-singletons and markers: $\langle A, B \rangle = \text{mark}(A, 1) \cup \text{mark}(B, 2)$.
Why does the ML kernel bypass the set-theoretic definition and replace it with a hardcoded ML datatype?

### 2.5 Syntactically Malformed TPTP Comprehension
In [`export/morse_kelley.p`](file:///botworkspace/set_theory_prover/export/morse_kelley.p):
```tptp
fof(ax_class_comprehension, axiom,
    ! [P] : ? [C] : ! [X] : ( in(X, C) <=> ( is_set(X) & phi(X) ) ) ).
```
The variable `P` is quantified but never used; `phi` is an uninterpreted relation symbol. Automated theorem provers treat this as comprehension for a single predicate `phi`, rather than the infinite second-order comprehension scheme of Morse–Kelley.

---

## 3. Required Action Items
1. Reconcile classical reasoning with SML dependent evaluation.
2. Provide explicit derivation proof terms in `verified_theorems.ML` rather than axiomatic `plan_...` constants.
3. Bridge the set-theoretic definition of tagged pairs with `dunaev_pairs.ML`.
4. Repair the TPTP export generator in `tools/export_tptp.py`.
