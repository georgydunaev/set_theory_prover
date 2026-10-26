# Foundations Subproject (User Directive #15)

## Overview
This subproject isolates and actively maintains the **Higher-Order Set & Class Foundations** approach created by Georgy Dunaev (Jul 28, 2026).
It hosts the mathematical core of the Obelisk Demonstration:
- `program/types/foundations.ML`: Core higher-order set and class theory axioms and formal statements.
- `program/types/entries.ML`: Metadata, formal logs, and proof entry formatting.
- `program/types/demo.ML`: Formal logging and presentation of Propositional Logic, Predicate Logic, Set/Class Foundations, and Metatheory.

## Entry Point
To compile and test this approach under PolyML:
```bash
cd /botworkspace/set_theory_prover/program
echo "val _ = OS.Process.exit OS.Process.success;" | poly -q --use approaches/foundations/entry.ML
```

## Python Test Runner
```bash
python3 /botworkspace/set_theory_prover/program/approaches/foundations/test_foundations.py
```
