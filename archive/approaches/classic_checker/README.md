# Classic Checker Subproject (User Directive #15)

## Overview
This subproject isolates and actively maintains the **First-Generation Morse–Kelley Sequent Calculus Engine** (`approaches/early_checker_prototype/checker.ML`).
Key capabilities:
- 5,173-line classical sequent calculus engine with full 4,941-line restored working code (Oct 25 User Directive — Problem 7).
- De Bruijn indices representation and capture-avoiding substitution (`debrujin.ML`).
- Proof derivation tactics, combinators, and demonstration routines (`main_DEMO`, `print_axioms`).

## Entry Point
To compile and test this approach under PolyML:
```bash
cd /botworkspace/set_theory_prover/program
echo "val _ = OS.Process.exit OS.Process.success;" | poly -q --use approaches/classic_checker/entry.ML
```

## Python Test Runner
```bash
python3 /botworkspace/set_theory_prover/program/approaches/classic_checker/test_classic_checker.py
```
