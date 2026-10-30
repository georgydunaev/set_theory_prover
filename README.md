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

## Epistemic Status of the Theorem Catalog

`program/verified_theorems.ML` contains 65 theorem records. They are **not all
derived proofs**, and the kernel now says so explicitly (counts as of 2026-10-30):

| Kind | Count | Meaning |
|---|---:|---|
| Derived | 42 | Closed proof terms checked by `DependentTypeChecker`. |
| Definitional | 16 | Conservative definitions (`Set`, `Ord`, `EmptySet`, pairs, union, ...), represented by `plan_*` witnesses. |
| Axiomatic | 7 | Irreducible Morse–Kelley axioms (Extensionality, Heredity, Power, Regularity, Global Choice, Infinity, Tarski universes). |

`VerifiedTheorems.countProofKinds()` returns these counts, and the module refuses
to load if a new `plan_*` proof witness is not classified. Run the exhaustive
classification test with:

```bash
python3 -m unittest /botworkspace/set_theory_prover/tests/test_verified_theorems.py
```

## Dunaev Tagged Ordered Pairs

The general class-level pair is the Dunaev tagged pair, not the Kuratowski
encoding:

- `Pair(A, B) = [A, B]_D`, where
  `[A,B]_D = mark(A,1) ∪ mark(B,2)` and the tags `1`, `2` are fixed
  constants (not a bound variable).
- `Func(F)` is stated with `[x, y]_D` membership
- `NBGTactics.proofDunaevPairInjectivity` proves
  `[A,B]_D = [C,D]_D -> (A = C /\ B = D)`
- `examples/nbg_verified_programs.nbg` contains the surface proof
  `dunaev_pair_injective`

Kuratowski `OPair` remains available only as a set-level encoding helper.

The generated web manual includes all 17 surface theorems in its
**NBG Propositions-as-Types** appendix, and the publication PDFs contain the
same table.

## Trusted Checker

The `newchecker.ML` public path rejects the untrusted `PCheat_prf` placeholder:
`ThmWithPrf.cheat` raises, and `derive`, `check`, `slow_check`, and `checkPlus`
all refuse to validate a cheat proof. Only real derivations produce a `Thm`.

The CLI and WebREPL also enforce a closedness gate: a theorem statement with a
free class variable is rejected, preventing an open formula from being packed as
a `Set` witness.
