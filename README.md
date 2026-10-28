# Obelisk Set Theory Prover (`set_theory_prover`)

The formal logic engine, proof assistant kernel, and Morse–Kelley / NBG axiomatic set theory system for the Obelisk Proof Assistant.

## Dual CakeML & Poly/ML Compatibility Mandate (User Directive #16)
All ML code for the kernel, compilers, and foundations in `set_theory_prover/` must compile cleanly under both:
- **Poly/ML**: Version `v5.7.1` (installed baseline) and `v5.8+`
- **CakeML**: Version `v2000+` (CakeML 2.1+)

For full technical specifications, see [CAKEML_POLYML_GUIDE.md](file:///botworkspace/set_theory_prover/CAKEML_POLYML_GUIDE.md).

## Dual Notation Standard: Typing `(x : Class)` vs. Membership `(x ∈ Class)`
To accommodate both metalanguage/programming perspectives (where `Class` and `Theory` are types) and set-theoretic collection perspectives (where `Class` and `Theory` are conglomerates):
- **Typing Notation**: `∀(x : Class)`, `∀(A, B : Class)`, `(F : Theory)`
- **Membership Notation**: `∀(x ∈ Class)`, `∀(A, B ∈ Class)`, `(F ∈ Theory)`
- Both notations are first-class and switchable on web interfaces via the interactive dialect switch.

## Quick Start
```bash
# Full build, verification, and artifact compilation
bash /botworkspace/set_theory_prover/build.sh

# Run unit tests
python3 -m unittest discover -s /botworkspace/set_theory_prover/tests -p "test_*.py"
```
