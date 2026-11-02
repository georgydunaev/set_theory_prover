# Obelisk Set Theory Prover (`set_theory_prover`)

The formal logic engine, proof assistant kernel, and Morse–Kelley / NBG axiomatic set theory system for the Obelisk Proof Assistant.

## Two Proof Assistant Variants & Bidirectional Translation Bridge

Obelisk maintains **two co-existing, interconnected proof assistant variants** in dedicated folders (`variants/`), bridged by an executable SML translation module (`program/variant_bridge.ML`). Both variants preserve 100% of all proofs, theorems, and compilers:

1. **[Variant 1: The 1st-Order NBG/MK Proof Assistant (`variants/variant1_first_order/`)](file:///botworkspace/set_theory_prover/variants/variant1_first_order/README.md)**
   - **Core**: Bare-bones 1st-order NBG/MK statements about classes (`newchecker.ML`, `types/typetheory.ML`, `types/foundations.ML`), enriched with types (`Fm`, `Ctx`, `Theory`, `Stmt`, `Prf`, `Class`, `Set`, `Bool`, `ProofsOf`, `Theorems`) to make statements general, abstract, and standard.
   - **Decoupled Brackets & Special Functional Symbols**:
     - Quotation `⟨...⟩` (`<|...|>`) and Antiquotation `⟦...⟧` (`[|...|]`) are strictly syntactic AST splice operators (so antiquoting a class variable `⟦X⟧` does **not** force `Set(⟦X⟧)` to be true, protecting proper classes like `V` and `On`).
     - **`Enc(s)`** (`CpEnc` in `typetheory.ML`), **`Dec(c, T)`** (`VDec`), and **`Emb(T)`** (`LTpEmb`) bridge syntactic types and 1st-order classes (`Set(Enc(s))` is always true because `Enc(s)` is a finite set code in $V_\omega \subset V$).
   - **Dual Semantics of `typetheory.ML`**:
     - *Syntactic Semantics*: Types as subcollections of encoded syntax objects (`Enc`/`Dec`, `ProofsOf`, `Theorems`).
     - *Semantic Predicate Semantics*: Types as Predicates on Classes (`LPredicate = Class → Bool` via `Emb`), where `Emb(Class) = λ(X:Class). ⊤` and `Emb(Set) = λ(X:Class). Set(X)`.
   - **7-Part Option B Theorem Anatomy**: Every theorem or axiom is characterized by `(fm_X, ctx_X, theory_X, thm_X : Stmt, prf_X : Prf, ProofsOf, Theorems)` with explicit parameters and computable side conditions.
   - **Run Variant 1**: `poly -q --use /botworkspace/set_theory_prover/variants/variant1_first_order/first_order_assistant.ML`

2. **[Variant 2: The Higher-Order Proof Assistant (`variants/variant2_higher_order/`)](file:///botworkspace/set_theory_prover/variants/variant2_higher_order/README.md)**
   - **Core**: RoqC-style / Curry–Howard / Formulas-as-Types dependent type theory (`nbg_compiler.ML`, `nbg_surface_compiler.ML`, `dependent_eval.ML`, `verified_theorems.ML`), where implications are function spaces, quantifiers are dependent products/sums (`Π`/`Σ`), and proofs are constructive λ-terms.
   - **Bidirectional Translation Bridge (`program/variant_bridge.ML`)**: `VariantBridge.translateExprV2ToV1Anatomy` and `VariantBridge.translateAnatomyV1ToV2` translate formulas, class terms, and proof programs between Variant 2 and Variant 1 while re-verifying types in the kernel.
   - **Run Variant 2**: `poly -q --use /botworkspace/set_theory_prover/variants/variant2_higher_order/higher_order_assistant.ML`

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
