# Obelisk Proof Assistant — Multi-Approach Architecture & Subprojects Guide

> **Authoritative User Mandate (October 26, 2026 / Question #15):**  
> *"You are allowed to create subprojects and copy code, so all of set_theory_prover has various approaches, and all are implemented. Update information about it so you will definitely know it in the next sessions."*

---

## 1. Architectural Philosophy: Multi-Approach Co-Existence

In `set_theory_prover`, development does **not** pick a single exclusive implementation or freeze others. Instead, multiple parallel formalization and verification paradigms are co-developed as modular subprojects. Coding agents and human engineers are explicitly authorized to:
1. **Create subprojects and directories** for distinct approaches.
2. **Copy and adapt code** across modules without fear of duplication.
3. **Ensure all approaches are actively implemented, verified, and testable.**

---

## 2. The Three Core Implementations

### Approach A: Higher-Order Typed Class Foundations
* **Primary Source Files:** `program/types/foundations.ML`, `program/types/demo.ML`, `program/types/entries.ML`
* **Foundational Basis:** Higher-order intuitionistic/constructive type theory with universes ($U_0, U_1, U_2$), dependent function types ($\Pi$), dependent pairs ($\Sigma$), and class/conglomerate judgements.
* **Key Role:** Formalization of the main demo theorems (`formal/DEMO_THEOREMS_COMPLETE_PROOFS.md`), mathematical structures, category-theoretic foundations, and Dunaev Tagged Ordered Pairs.

### Approach B: High-Throughput Sequent Calculus Checker
* **Primary Source Files:** `program/newchecker.ML`, `program/lcf.ML`, `program/verified_theorems.ML`
* **Foundational Basis:** First-order and second-order sequent calculus $(\Gamma \vdash \Delta)$ with classical cut-elimination, substitution engine, and LCF-style trusted kernel.
* **Key Role:** Industrial-speed batch checking of 42+ certified theorems (`dist/obelisk_unfolded.ML`), tactic execution (`obelisk_tactics.py`), and automated theorem resolution.

### Approach C: Restored Morse-Kelley Classical Sequent Engine
* **Primary Source Files:** `program/approaches/early_checker_prototype/checker.ML`
* **Foundational Basis:** Pure Morse-Kelley (MK) impredicative class theory with primitive sequent inference rules and direct de Bruijn indexing.
* **Key Role:** Historical reference kernel with 5,176 lines of restored verified logic, proving foundational set existence and class comprehension lemmas.

---

## 3. Subprojects Organization & Guidelines for Coding Agents

* **Subprojects Folder:** When implementing new tactical approaches, intermediate representations, or transpilers, create dedicated subdirectories (e.g. `program/approaches/<subproject_name>/`).
* **Code Reuse:** You are permitted to copy logic (e.g., substitution algorithms, syntax term constructors, printer utilities) into new subprojects to keep them self-contained and independently testable.
* **Testing Invariant:** Every subproject must have an associated automated test suite in `tests/` that runs non-interactively via Poly/ML (`stdin=subprocess.DEVNULL`, finite timeout).
* **Zero Code Loss:** Never delete large commented-out blocks or alternative prototypes.
