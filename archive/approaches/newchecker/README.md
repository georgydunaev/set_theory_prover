# NewChecker Subproject (User Directive #15)

## Overview
This subproject isolates and actively maintains the **NewChecker Sequent Calculus Architecture** (`program/newchecker.ML`, Mar 13, 2026).
Key capabilities:
- 12,137-line host sequent calculus engine and type system.
- Complete propositional and predicate logic inference rules.
- NBG/Morse-Kelley class and set comprehension mechanisms.
- Sequent transformation, cut elimination, and term structure definitions.

## Entry Point
To compile and test this approach under PolyML:
```bash
cd /botworkspace/set_theory_prover/program
echo "val _ = OS.Process.exit OS.Process.success;" | poly -q --use approaches/newchecker/entry.ML
```

## Python Test Runner
```bash
python3 /botworkspace/set_theory_prover/program/approaches/newchecker/test_newchecker.py
```
