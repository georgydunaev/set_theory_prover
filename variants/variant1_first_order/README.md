# Variant 1: The 1st-Order NBG/MK Proof Assistant (`Stmt`, `Enc`/`Dec`/`Emb`, `ProofsOf`, `Theorems`)

> **Location**: `/botworkspace/set_theory_prover/variants/variant1_first_order/`
> **Core Kernel Modules**:
> - `../../program/types/typetheory.ML` (Type-Theoretic Enrichment, `CpEnc`, `VDec`, `LTpEmb`, `LTpDef`, `ApStmt`, `ProofsOf`)
> - `../../program/types/foundations.ML` (Foundational Axioms & Definitions of NBG/MK Class Theory)
> - `../../program/newchecker.ML` (1st-Order Sequent Calculus, Quat Stabilization, Computable Side Conditions)
> - `../../program/checker.ML` (Minimal Hilbert Kernel)
> - `../../program/variant_bridge.ML` (Dual Semantics Engine, 7-Part Option B Anatomy & Bidirectional Bridge to Variant 2)
> - `first_order_assistant.ML` (Executable Entry Point for Variant 1)

---

## 1. Architectural Vision: Bare-Bones 1st-Order NBG Enriched with Types

At its foundation ("bare bones"), **Variant 1** is a **1st-order proof assistant for Von Neumann–Bernays–Gödel (NBG) and Morse–Kelley (MK) class theory**. Its primitive mathematical statements are 1st-order statements about classes:
- Class membership: `(x ∈ Y)` (in robust ASCII syntax: `(x \in Y)`),
- Class equality: `(X = Y)`,
- Being a set (an element of some class): `Set(x) ⇔ (∃(Y:Class), (x ∈ Y))`,
- Class comprehension: `{ x | φ(x) }` (predicative in NBG mode; impredicative in MK mode),
- Dunaev Tagged Ordered Pairs `[A, B]_D` (working uniformly for both sets and proper classes, unlike Kuratowski pairs which collapse on proper classes).

### Why Introduce Types on Top of a 1st-Order Theory?
Writing raw 1st-order formulas without any type structure quickly becomes verbose and error-prone when discussing metatheory, schemas, contexts, theories, and proof objects. Therefore, Variant 1 enriches the 1st-order foundation with a clean discipline of **types** (`Class`, `Set`, `Bool`, `Fm`, `Ctx`, `Theory`, `Stmt`, `Prf`, `ProofsOf`, `Theorems`) so that statements are general, abstract, standard, and machine-checkable.

Crucially, as progressively more expressive functional symbols (`Enc`, `Dec`, `Emb`, `ProofsOf`) are introduced on top of the 1st-order core, the system acquires higher-order capabilities while remaining grounded in 1st-order class theory. We refer to this variant as the **"1st-Order Proof Assistant"** to distinguish it from **Variant 2** (the RoqC-style Higher-Order Formulas-as-Types / Curry–Howard proof assistant).

---

## 2. Decoupling Quotation Brackets (`⟨...⟩` / `⟦...⟧`) from Special Functional Symbols (`Enc`, `Dec`, `Emb`)

One of the most important conceptual clarifications resolved in this architecture is **decoupling syntactic quotation/antiquotation brackets from semantic class encoding/decoding/embedding**.

Previously, the brackets `⟨...⟩` (`<|...|>`) and `⟦...⟧` (`[|...|]`) were overloaded to mean both:
1. Syntactic quotation and antiquotation of AST parameters inside formulas, **and**
2. Encoding/decoding between meta-level types (`Fm`, `Stmt`, `Prf`, `Type`) and 1st-order `Class` expressions.

### Why Overloading `⟦...⟧` Caused the `Set(⟦s⟧)` Contradiction
In `typetheory.ML`:
- `EAnti` (`⟦...⟧` / `[|...|]`, line 1345) is **syntactic antiquotation**: when a class variable `X : Class` is spliced inside a quoted formula `⟨ Set(⟦X⟧) ⟩`, `⟦X⟧` denotes the class `X` itself. Because `X` can be instantiated with a **proper class** (such as the universal class `V`, the ordinal class `On`, or the Russell class `R = { x | (x ∈ x) → ⊥ }`), `Set(⟦X⟧)` is **false** for proper classes!
- By contrast, in `typetheory.ML` line 565 (`CpEnc`) and line 1791 (`theorem_EncIsSet`), encoding a finite syntactic object `s : Stmt` (or `φ : Fm`, `p : Prf`) into the 1st-order universe produces a hereditarily finite set code in $V_\omega \subset V$. For this encoding operation, `Set(Enc(s))` **is** always true!

### The Decoupled Operators in Variant 1

| Operator | Robust ASCII | Unicode Display | Signature in `typetheory.ML` | Exact Mathematical Meaning |
| :--- | :--- | :--- | :--- | :--- |
| **Quotation** | `<\| ... \|>` | `⟨ ... ⟩` | `HQuote : Bool → Fm` (and on `Prf`) | Freezes a boolean proposition `(φ : Bool)` or proof term into a syntactic AST object of type `Fm` or `Prf`. |
| **Antiquotation** | `[\| x \|]` | `⟦ x ⟧` | `EAnti` | Splices a meta-parameter (`α : Fm` or `X : Class`) into a quoted syntax tree `⟨ ... ⟩`. Does **not** encode or force set-hood (`Set(⟦V⟧)` is false!). |
| **Encoding (`Enc`)** | `Enc(s)` | `Enc(s)` | `CpEnc : T → Class` (line 565) | Gödel-encodes / models a syntactic object `s : T` (where `T ∈ {Fm, Ctx, Theory, Stmt, Prf}`) as a 1st-order NBG `Class` (specifically a finite set code in $V_\omega$, so `Set(Enc(s))` holds). |
| **Decoding (`Dec`)** | `Dec(c, T)` | `Dec(c, T)` | `VDec : Class × Col → T` (line 453) | Unmodels/decodes a class `c : Class` back into collection `T` if `c` is a valid code of `T`, and returns the canonical default element of `T` otherwise. Satisfies `Dec(Enc(s), T) = s`. |
| **Embedding (`Emb`)** | `Emb(T)` | `Emb(T)` | `LTpEmb` / `TyTpEmb` (lines 819, 1003) | Embeds a type `T` as a semantic **Predicate on Classes** (`LPredicate = Class → Bool`), i.e., `λ(X:Class). φ_T(X)`. |

---

## 3. The Two Semantics of `typetheory.ML`: Syntactic vs. Semantic (Predicate)

A central insight of our investigation is that **the exact same code in `program/types/typetheory.ML` supports two dual, mathematically coherent semantics**, implemented side-by-side in `VariantBridge.DualSemantics` (`program/variant_bridge.ML`):

### 3.1 Semantics A: The Syntactic Semantics (`Enc` / `Dec` / Subcollections of Syntax Codes)
From the **syntactic point of view**, types (`Fm`, `Ctx`, `Theory`, `Stmt`, `Prf`, `Bool`) are finite syntactic collections (`Huge.Col` in `typetheory.ML`), and their inhabitants are encoded as 1st-order classes (codes in $V_\omega$) via `Enc`:
- A typing judgment `(s : Stmt)` corresponds in the 1st-order NBG model to class membership of its encoding:
  $$(\mathrm{Enc}(s) \in \mathrm{ClassOf}(\mathrm{Stmt}))$$
- Proof checking `(p : ProofsOf(s))` is a 1st-order membership statement between the encoded proof `Enc(p)` and the class `ProofsOf(Enc(s))`:
  $$(\mathrm{Enc}(p) \in \mathrm{ProofsOf}(\mathrm{Enc}(s)))$$
- Being a theorem (`s ∈ Theorems`) is the 1st-order existential formula:
  $$(\mathrm{Enc}(s) \in \mathrm{Theorems}) \;\Longleftrightarrow\; (\exists (p : \mathrm{Prf}),\; (\mathrm{Enc}(p) \in \mathrm{ProofsOf}(\mathrm{Enc}(s))))$$

### 3.2 Semantics B: The Semantic (Predicate) Semantics (`Emb` / Predicates on Classes)
From the **semantic point of view**, if every type had to be a single 1st-order class containing its elements, then typing a proper class `(V : Class)` or `(On : Class)` would require `V ∈ Class`, which is impossible in NBG/MK because a proper class cannot be an element of any class!

`typetheory.ML` solves this via `LTpDef` (line 459) and `LTpEmb` / `TyTpEmb` (lines 819, 1003): **semantically, a Type is a Predicate on Classes** (`LPredicate = Class → Bool`):
- **`Emb(Class)`** $= \lambda (X:\mathrm{Class}).\; \top$.
  Applying `Emb(Class)` to `V` gives `Emb(Class)(V) ≡ ⊤`, which is true for every class (both sets and proper classes) without ever needing a "class of all classes"!
- **`Emb(Set)`** $= \lambda (X:\mathrm{Class}).\; \mathrm{Set}(X)$.
  Applying `Emb(Set)` to `x` gives `Emb(Set)(x) ≡ Set(x) ⇔ (∃(Y:Class), (x ∈ Y))`.
- **`Emb(Theorems)`** $= \lambda (s:\mathrm{Class}).\; (\exists (p:\mathrm{Prf}),\; (\mathrm{Enc}(p) \in \mathrm{ProofsOf}(s)))$.
- **`Emb(ProofsOf(s))`** $= \lambda (p:\mathrm{Class}).\; (p \in \mathrm{ProofsOf}(\mathrm{Enc}(s)))$.

### 3.3 How the Two Semantics Are Interconnected (The Soundness / Adjunction Bridge)
The syntactic and semantic views are connected by an exact Galois / adjunction relationship verified in `VariantBridge.DualSemantics.verifyDualSemanticsBridge()`:
1. **Encoding-Embedding Commutation**: For every syntactic type `T` whose codes form a class `ClassOf(T)` and every inhabitant `x : T`:
   $$\mathrm{Emb}(T)(\mathrm{Enc}(x)) \;\Longleftrightarrow\; (\mathrm{Enc}(x) \in \mathrm{ClassOf}(T))$$
2. **Retraction Law**: Decoding an encoded syntax object recovers the exact object:
   $$\mathrm{Dec}(\mathrm{Enc}(x), T) = x$$
3. **Proper-Class Safety**: For `T = Class`, `Emb(Class)(X) ≡ ⊤` extends typing strictly beyond `V` to all proper classes (`V`, `On`, `{ x | (x ∈ x) → ⊥ }`), where `Set(X)` is false.

---

## 4. Unified Display Rules & Resolution of Specification Contradictions

During our analysis of the specification, we identified and resolved five subtle tensions so that all rules are 100% consistent across ML code and HTML pages:

1. **Always-Parenthesized Inline Typing `(t:T)`**:
   - Whenever a term `t` is written with its explicit type `T`, it is **always enclosed in parentheses**: `(t:T)`.
   - Example: `((A1_fm(α:Fm, β:Fm)):Fm) := (<| ((([|α|] -> ([|β|] -> [|α|])):Bool)) |>:Fm)`.
2. **Always-Parenthesized Membership `(x ∈ y)` / `(x \in y)`**:
   - Every binary membership formula is parenthesized and uses the mathematical symbol `∈` in Unicode display and `\in` in robust ASCII syntax: `(x ∈ x)` / `(x \in x)`, never bare `x in x`.
3. **Definitional Equality `:=` vs. Object-Theory Equality `=`**:
   - `:=` is **purely meta-syntactic display notation** for naming a definition (`(name:T) := (body:T)`). It is not a connective of the object theory.
   - `=` is the 1st-order class equality relation `(X = Y)` inside the theory.
4. **Option B for Statements (`Stmt`) vs. Formulas (`Fm`)**:
   - A bare formula `fm_X(params)` has type `Fm`.
   - A full theorem or axiom statement `thm_X(params)` has type `Stmt = Theory × Ctx × Fm` (`ApStmt` in `typetheory.ML` line 742):
     `((thm_X(params)):Stmt) := (theory_X, ctx_X(params), fm_X(params))`.
   - Why Option B wins: Whether a formula is a theorem depends on **which theory** (`\tau_MK` vs. `\tau_NBG`) and **which context of hypotheses** `ctx` are active! Packing `(theory, ctx, fm)` into `Stmt` makes `(Enc(thm_X(params)) ∈ Theorems)` completely self-contained and unambiguous.
5. **Explicit Parameters on All Schemas**:
   - Schematic formulas, contexts, statements, and proofs always display their parameters explicitly: `fm_A1(α:Fm, β:Fm)`, `thm_A1(α:Fm, β:Fm)`, `prf_A1(α:Fm, β:Fm)`. Closed (unschematic) theorems like `thm_russell_not_set` take zero parameters.

---

## 5. The 7-Part Anatomy of a Theorem / Axiom in Variant 1

Every axiom or theorem in Variant 1 is completely characterized by a uniform 7-part anatomy.

### Example 1: Closed Theorem (`thm_russell_not_set`)
```text
1) (fm_russell_not_set:Fm) := (<| ((Set({ x | ((x ∈ x) → ⊥) }) → ⊥):Bool) |>:Fm)    |    ⊤ [computable]
2) (ctx_russell_not_set:Ctx) := []
3) (theory_russell_not_set:Theory) := τ_MK
4) (thm_russell_not_set:Stmt) := (theory_russell_not_set, ctx_russell_not_set, fm_russell_not_set)
5) (prf_russell_not_set:Prf) := <| fn (hSetR : ProofsOf(Enc(<| Set({ x | ((x ∈ x) → ⊥) }) |>))) => ... |>
6a) (Enc(prf_russell_not_set) ∈ ProofsOf(Enc((τ_MK, [], <| (Set({ x | ((x ∈ x) → ⊥) }) → ⊥) |>))))
6b) (Enc(prf_russell_not_set) ∈ ProofsOf(Enc(thm_russell_not_set)))
7) (Enc(thm_russell_not_set) ∈ Theorems) ⇔ (∃(p:Prf), (Enc(p) ∈ ProofsOf(Enc(thm_russell_not_set))))
```

### Example 2: Parameterized Axiom Scheme (`ax_A1(α:Fm, β:Fm)`)
```text
1) (fm_A1((α:Fm), (β:Fm)):Fm) := (<| (([[α]] → ([[β]] → [[α]])):Bool) |>:Fm)    |    ⊤ [computable]
2) (ctx_A1((α:Fm), (β:Fm)):Ctx) := []
3) (theory_A1:Theory) := τ_MK
4) (ax_A1((α:Fm), (β:Fm)):Stmt) := (theory_A1, ctx_A1(α, β), fm_A1(α, β))
5) (prf_A1((α:Fm), (β:Fm)):Prf) := <| fn (hA : ProofsOf(Enc([[α]]))) => fn (hB : ProofsOf(Enc([[β]]))) => hA |>
6a) (Enc(prf_A1(α, β)) ∈ ProofsOf(Enc((τ_MK, [], <| ([[α]] → ([[β]] → [[α]])) |>))))
6b) (Enc(prf_A1(α, β)) ∈ ProofsOf(Enc(ax_A1(α, β))))
7) (Enc(ax_A1(α, β)) ∈ Theorems) ⇔ (∃(p:Prf), (Enc(p) ∈ ProofsOf(Enc(ax_A1(α, β)))))
```

---

## 6. Three Global Configuration Switches

Both the SML bridge (`VariantBridge.GlobalDisplayConfig`) and the HTML web catalog (`manual.html`, `metatheory.html`, `output.html`, `proofs.html`) provide three single-variable global configuration switches:

1. **Terminology Toggle (`terminology`)**:
   - **Mode A (`Formula` / `Formula Scheme`)**: Parameterless items are called *Formula / Definition / Axiom / Theorem*; parameterized items are called *Formula Scheme / Definition Scheme / Axiom Scheme / Theorem Scheme*.
   - **Mode B (`Unschematic Formula` / `Formula`)**: Parameterless items are called *Unschematic Formula / Unschematic Axiom / Unschematic Theorem*; parameterized items are called *Formula / Definition / Axiom / Theorem*.
2. **Object Theory Toggle (`objectTheory`)**:
   - **Default (`MK Class Theory`, `τ_MK`)**: Impredicative class comprehension `{ x | φ(x) }` where `φ(x)` may quantify over arbitrary classes `(∀(Y:Class), ...)`.
   - **Optional (`NBG Class Theory`, `τ_NBG`)**: Predicative class comprehension where `SCPredicative(φ)` is enforced (`evalSideCondition` verifies that all quantified variables inside `φ` have type `Set`). (Note: do not confuse "quantified variables" with **bound quantifiers** `∀(x ∈ Y), φ(x)` and `∃(x ∈ Y), φ(x)`, which are short forms for `∀(x:Class), (x ∈ Y) → φ(x)` and `∃(x:Class), (x ∈ Y) ∧ φ(x)` where `Class` is the default type.)
3. **Variant Presentation Toggle (`variant`)**:
   - Switches theorem displays between **Variant 1 (1st-Order NBG 7-Part Anatomy with `Stmt`, `Enc`, `ProofsOf`, `Theorems`)** and **Variant 2 (Higher-Order Formulas-as-Types / RoqC Proof Programs)**.

---

## 7. Running & Verifying Variant 1

To run the standalone Variant 1 verification suite in Poly/ML:
```bash
poly -q --use /botworkspace/set_theory_prover/variants/variant1_first_order/first_order_assistant.ML
```
Or run the unified Python test suite verifying both variants and their translation bridge:
```bash
python3 -m unittest /botworkspace/set_theory_prover/tests/test_two_variants_and_bridge.py
```
