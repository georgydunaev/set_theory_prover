# Obelisk Proof Assistant Variants (`variants/`)

Obelisk maintains **two co-existing, interconnected proof assistant variants** for Von Neumann–Bernays–Gödel (NBG) and Morse–Kelley (MK) Class Theory, bridged by an executable SML translation module (`../program/variant_bridge.ML`):

1. **[Variant 1: The 1st-Order NBG/MK Proof Assistant (`variant1_first_order/`)](variant1_first_order/README.md)**
   - **Core Philosophy**: Bare-bones 1st-order NBG/MK statements about classes, enriched with a type system (`Class`, `Set`, `Bool`, `Fm`, `Ctx`, `Theory`, `Stmt`, `Prf`, `ProofsOf`, `Theorems`).
   - **Decoupled Operators**:
     - Syntactic Quotation `⟨...⟩` (`<|...|>`) and Antiquotation `⟦...⟧` (`[|...|]`), kept strictly distinct from
     - Special Functional Symbols **`Enc(s)`** (`CpEnc`), **`Dec(c, T)`** (`VDec`), and **`Emb(T)`** (`LTpEmb`).
   - **Dual Semantics of `typetheory.ML`**:
     - *Syntactic Semantics*: Types as subcollections of encoded syntax objects (`Enc`/`Dec`, `ProofsOf`, `Theorems`).
     - *Semantic Predicate Semantics*: Types as Predicates on Classes (`LPredicate = Class → Bool` via `Emb`), allowing `(V : Class)` (`Emb(Class)(V) ≡ ⊤`) without needing a contradictory "class of all classes".
   - **7-Part Option B Theorem Anatomy**: Every theorem or axiom is characterized by `(fm_X, ctx_X, theory_X, thm_X : Stmt, prf_X : Prf, ProofsOf, Theorems)` with explicit parameters and computable side conditions.
   - **Entry Point**: `poly -q --use /botworkspace/set_theory_prover/variants/variant1_first_order/first_order_assistant.ML`

2. **[Variant 2: The Higher-Order Proof Assistant (`variant2_higher_order/`)](variant2_higher_order/README.md)**
   - **Core Philosophy**: Rocq-style / Curry–Howard / Formulas-as-Types dependent type theory (`nbg_compiler.ML`, `nbg_surface_compiler.ML`, `dependent_eval.ML`, `verified_theorems.ML`), where implications are function spaces, quantifiers are dependent products/sums (`Π`/`Σ`), and proofs are constructive λ-terms.
   - **Bidirectional Bridge to Variant 1**: `VariantBridge.translateExprV2ToV1Anatomy` and `VariantBridge.translateAnatomyV1ToV2` translate formulas, class terms, and proof programs between Variant 2 and Variant 1 while re-verifying types in the kernel.
   - **Entry Point**: `poly -q --use /botworkspace/set_theory_prover/variants/variant2_higher_order/higher_order_assistant.ML`
