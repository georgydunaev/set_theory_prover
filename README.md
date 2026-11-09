# Obelisk Set Theory Prover (`set_theory_prover`)

The formal logic engine, proof assistant kernel, and Morse–Kelley / NBG axiomatic set theory system for the Obelisk Proof Assistant.

## Mandatory Step 0 for AI Agents (Read Before Any Task)

Before touching or modifying any code, proofs, compilers, or web pages in `set_theory_prover` or `obeliskproofassistant.github.io`, agents **MUST explicitly consult `/botworkspace/catalog/` first**:

1. `/botworkspace/catalog/index.html` — AI Long-Term Memory Root Index
2. `/botworkspace/catalog/rules/set_theory_rules.html` — Morse–Kelley Class Theory Rules & Invariants
3. `/botworkspace/catalog/rules/index.html` — Hierarchical Rules Cache (Level 0–3 invariants)
4. `/botworkspace/catalog/user_directives.html` — Prioritized Cognitive Directives
5. `/botworkspace/FACTBOOK.md` — Immutable Fact Book & Mandatory Escalation Rules
6. `python3 /botworkspace/catalog/cognition.py status` — Cognitive Engine & Knowledge Graph Status

Visiting `/botworkspace/catalog/` first prevents context decay, guarantees attention shield calibration, and ensures all mathematical and architectural invariants are strictly honored.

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
   - **Core**: Rocq-style / Curry–Howard / Formulas-as-Types dependent type theory (`nbg_compiler.ML`, `nbg_surface_compiler.ML`, `dependent_eval.ML`, `verified_theorems.ML`), where implications are function spaces, quantifiers are dependent products/sums (`Π`/`Σ`), and proofs are constructive λ-terms.
   - **Bidirectional Translation Bridge (`program/variant_bridge.ML`)**: `VariantBridge.translateExprV2ToV1Anatomy` and `VariantBridge.translateAnatomyV1ToV2` translate formulas, class terms, and proof programs between Variant 2 and Variant 1 while re-verifying types in the kernel.
   - **Run Variant 2**: `poly -q --use /botworkspace/set_theory_prover/variants/variant2_higher_order/higher_order_assistant.ML`

## Dual CakeML & Poly/ML Compatibility Mandate (User Directive #16)
All ML code for the kernel, compilers, and foundations in `set_theory_prover/` must compile cleanly under both:
- **Poly/ML**: Version `v5.7.1` (installed baseline) and `v5.8+`
- **CakeML**: Version `v2000+` (CakeML 2.1+)

For full technical specifications, see [CAKEML_POLYML_GUIDE.md](file:///botworkspace/set_theory_prover/CAKEML_POLYML_GUIDE.md).

## Typing Notation Standard: `(A:Prop)` and `(x:Class)` vs. Object-Level Membership `(x ∈ Y)`
In **both variants** of the proof assistant (Variant 1: 1st-Order NBG/MK Kernel `newchecker.ML` / `foundations.ML`, and Variant 2: Higher-Order Formulas-as-Types `verified_theorems.ML` / `nbg_compiler.ML`):
- **Typing Judgments & Binder Annotations Always Use `:`**: `∀(A:Prop)`, `(λ(A:Prop). (λ(B:Prop). fst))`, `∀(x:Class)`, `∀(p:Bool)`, `∀(𝛗:Fm)`, `(F:Theory)`. Sorts and types (`Prop`, `Class`, `Bool`, `Type`, `Fm`, `Stmt`, `Ctx`, `Theory`, `Prf`) are meta-level / type-theoretic sorts, **never** written with `∈` (`(A ∈ Prop)` or `(x ∈ Class)` is forbidden).
- **Object-Level Class/Set Membership Uses `∈`**: `(x ∈ Y)`, `(x ∈ V)`, `(x ∈ On)`, `(x ∈ ω)` are object-level binary membership relations between classes/sets.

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

## Canonical Terminology & Semantic Setting

See [`TERMINOLOGY_AND_SEMANTICS.md`](TERMINOLOGY_AND_SEMANTICS.md) for the authoritative specification of Obelisk's semantic setting and terminology:

1. **Bound (Bounded) Quantifiers**:
   - $\forall (x \in Y),\ \varphi(x)$ is a short form for $\forall (x:\mathsf{Class}),\ (x \in Y) \rightarrow \varphi(x)$.
   - $\exists (x \in Y),\ \varphi(x)$ is a short form for $\exists (x:\mathsf{Class}),\ (x \in Y) \land \varphi(x)$.
   - Never use "bound quantifier" to mean a "quantified variable" or "quantifier binder".
2. **`Class` is the Default Type**:
   - `Class` (`OpClass` / `TClass`) is the default type in Obelisk, assumed whenever a quantifier or comprehension binder omits an explicit type ($\forall x,\ \varphi(x) :\equiv \forall (x:\mathsf{Class}),\ \varphi(x)$) and in bound quantifiers.
3. **Advanced Semantic Setting (Terms as Classes, Conglomerates = Predicates on Classes as Types)**:
   - Rather than the standard setting (terms as sets, classes as types), **terms are interpreted as classes**, and **types are interpreted as conglomerates**, used interchangeably with **predicates on the conglomerate of all classes** ($\mathsf{Class} \to \mathsf{Bool}$). In particular, the default type `Class` is the constant-true predicate on classes $\lambda (C:\mathsf{Class}).\ \top$.
4. **$\omega$ and Successor-Inductive (Peano-Inductive) Classes**:
   - In $\mathrm{Ind}(X)$ (Entry 3.55), "inductive" is used in its narrowest possible sense: **successor-inductive** (**Peano-inductive** / $0$-successor-closed: $\emptyset \in X \land \forall(a:\mathsf{Class}),\ (a \in X) \rightarrow ((a \cup \{a\}) \in X)$), as distinguished from transfinite $\in$-induction (Entry 3.70) or $\mathcal{P}$-induction.
   - By its definition $\forall(x:\mathsf{Class}),\ (x \in \omega) \leftrightarrow (\forall(Q:\mathsf{Class}),\ \mathrm{Ind}(Q) \rightarrow (x \in Q))$ (Entry 3.56), $\omega$ is not only the smallest successor-inductive ordinal, but also the **$\subseteq$-minimal (least) element among all successor-inductive classes in the subclass ($\subseteq$) order**, directly expressing simple countable mathematical (Peano) induction up to $\omega$.

---

## Formal Kernel & Web Roadmap: Review Tickets

### Theory Tickets

- **T1 · State precisely which theory the kernel implements (P1)**:
  - *Context*: Naming the kernel's exact theory, defining Stage I/II comprehension bounds, stating consistency strength relative to ZFC + inaccessible, and contrasting MKTD1 (1st-order) vs. MKTD2 (higher-order).
  - *Status*: Completed. Documented in `NOTATION.txt`, `TERMINOLOGY_AND_SEMANTICS.md`, and the "Theory at a Glance: MKTD" section in `obeliskproofassistant.github.io/about.html`.
- **T2 · Turn "Can an invalid statement pass? Never" into a precise soundness statement (P1)**:
  - *Context*: Relative consistency of axioms, correctness of the checker, no closed proof term of type $\\bot$, subject reduction, decidability of definitional equality, conservativity of definitions, and explicit Trusted Computing Base (TCB).
  - *Status*: Completed. Decoupled semantic completeness (`AxmSemanticCompletenessOfFullTheory` 3.73) and syntactic negation-completeness (`AxmNegationCompletenessOfFullTheory` 3.74) as kernel axioms; formalized exact relative soundness, subject reduction, normalization, and TCB specifications in `obeliskproofassistant.github.io/about.html`.
- **T3 · Explain how propositions-as-types works alongside classical axioms (P2)**:
  - *Context*: How postulated axioms appear in proof terms (constants), what type inhabitation means classically, proof irrelevance, and worked examples with postulates.
  - *Status*: Completed. Formalized in `obeliskproofassistant.github.io/about.html` and `set_theory_prover/docs/glossary.md` Section 3; classical postulates detailed as uninterpreted constants in $\Delta$.
- **T4 · Audit classification and naming of rules and axioms (P2)**:
  - *Context*: Audit implication vs. rule tags (2.02, 2.03), $\\exists$-intro vs. $\\exists$-elim, Generalisation hypothesis closedness, Primitive vs. Derived verification split, 3.07 proof link, 3.08 substitution direction, and 3.02 definition status.
  - *Status*: Completed. Updated `entries.ML` titles and comments for 2.02–2.06, 3.02 conservative definition status, 3.07 derivation link, and fixed the inverted container/element naming in 3.08 and 3.09; added multi-step machine-checked formal proof row for 3.07 in `html_generator.ML`.
- **T5 · Document the logical base and the side-condition vocabulary (P3)**:
  - *Context*: Completeness of A01–A13 + MP for classical propositional logic, redundancy analysis (e.g. converse of A09), and glossary definitions for FFI, NFV, LCEWIP, and Name vs. Variable.
  - *Status*: Completed. Added Section 5 (Classical Propositional Completeness & Axiom Redundancies) and Section 6 (Side-Condition Vocabulary: FFI, NFV, LCEWIP, Name vs Variable) in `set_theory_prover/docs/glossary.md`.
- **T6 · Unify notation across surfaces (P2)**:
  - *Context*: Canonical forms and alias mapping for Falsity (`Bot`, `F`, `\\bot`), Truth (`T`, `\\top`), and Sethood (`Set(X)`, `isSet(X)`, `X set`).
  - *Status*: Section 5 Delimiter Disambiguation Matrix in `NOTATION.txt` and `docs/glossary.md` completed.

### Web Presentation Tickets

- **W1 · Add a real landing page and clear navigation (P1)**:
  - "What is OPA, and who is it for" overview, persistent navigation bar, relation between Classic, Modern AI Portal, and Frozen Archive with deprecation policy.
- **W2 · Fix manual page weight (P1)**:
  - Lazy/collapsible notation rendering (Unicode default, lazy LaTeX/ANSII), per-section loading, and build-time optimization.
- **W3 · Make formulas readable (P2)**:
  - Replace raw antiquotation brackets with styled $\\alpha, \\beta, \\varphi$, copy buttons for each notation, and persistent display toggles.
- **W4 · Rebuild the home walkthrough table (P2)**:
  - Mobile-friendly derivation stepping through contexts $\\Delta$ and $\\Gamma$, standard inference notation for constructors (`ELam`, `EFn`, `ECompr`, `EFst`, `EApp`, `ESnd`), and prefilled REPL integration.
  - *Status*: Typing rules and non-absurdity worked example 2 added to `index.html`.
- **W5 · Add search, backlinks, and stable IDs (P2)**:
  - Entry and symbol search, "used by / depends on" backlinks, dependency view from theorem to axioms, permanent anchors, and published schema for `theory_db.json`.
- **W6 · Accessibility and responsiveness pass (P3)**:
  - MathML/ARIA formula labels, keyboard operation of toggles and Expand/Collapse All, dark mode, mobile layout for vertical field tables, build hash and date in footers, and full changelog.
  - *Status*: Build hash/date footers, source line links (`entries.ML:L<n>`), and `CHANGELOG.md` completed.
