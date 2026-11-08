# Glossary of Class-Theoretic Terminology & Notation Disambiguation

This document provides definitive formal definitions for key class-theoretic structures, contexts, and overloaded notations used throughout the Obelisk Proof Assistant (`MKTD1` and `MKTD2`).

---

## 1. Dunaev Tagged Ordered Pairs

- **Notation:** $(A, B)_D \equiv \operatorname{mark}(A, 1) \cup \operatorname{mark}(B, 2) = (\{1\} \times A) \cup (\{2\} \times B)$
- **Source Reference:** Georgy Dunaev, *"Morse-Kelley Class Theory with Tagged Ordered Pairs and Tarski-Grothendieck Universes"*, `set_theory_prover/program/types/foundations.ML` (catalog entries 3.76 `DefDunaevOrderedPair`, 3.77 `ThmDunaevFirstProjection`, 3.78 `ThmDunaevSecondProjection`).
- **Mathematical Rationale:**
  In classical Morse-Kelley class theory (MK), classes cannot belong to sets or classes ($X \notin Y$ for proper classes $X$). Standard Kuratowski pairs:
  $$\langle a, b \rangle_K \equiv \{\{a\}, \{a, b\}\}$$
  fail whenever $a$ or $b$ is a proper class (e.g. the universal class $V$ or the class of all ordinals $\mathrm{On}$), because forming $\{\{V\}\}$ would require $V \in \{V\}$, violating the sethood axiom. Dunaev tagged ordered pairing avoids this limitation by employing disjoint tagging via Cartesian products with singleton tags $\{1\}$ and $\{2\}$.
- **Fundamental Invariants:**
  1. **First Projection:** $\pi_1((A, B)_D) = A$ (`ThmDunaevFirstProjection`)
  2. **Second Projection:** $\pi_2((A, B)_D) = B$ (`ThmDunaevSecondProjection`)
  3. **Pair Injectivity:** $(A, B)_D = (C, D)_D \iff A = C \land B = D$ (`proofDunaevPairInjectivity`)
  4. **Universal Soundness:** Sound for arbitrary classes (sets and proper classes alike).

---

## 2. Dunaev Class-Lists

- **Notation:** $[]$ (empty class-list), $[X_1, \ldots, X_n]$ (finite sequence of classes).
- **Source Reference:** Georgy Dunaev, `set_theory_prover/program/types/foundations.ML` (catalog entry 3.39: `DefClassLists`).
- **Definition:** Inductively defined via iterated Dunaev tagged pairing with the empty class-list witness:
  $$[] \equiv \emptyset, \quad [X_1] \equiv (X_1, [])_D, \quad [X_1, X_2, \ldots, X_n] \equiv (X_1, [X_2, \ldots, X_n])_D$$
- **Purpose:** Represents finite sequences of proper classes, multi-argument function domains, sequent calculus hypothesis contexts $\Gamma$, and explicit substitution environments without requiring higher-universe conglomerates.

---

## 3. Context Environments: Signature $\Delta$ vs Proof Hypotheses $\Gamma$

In kernel typing and inhabitation judgements $\Delta; \Gamma \vdash e : T$:

- **Variable Signature Environment $\Delta$:**
  Tracks declared object-language variable identifiers and their sorts.
  - *Example:* $\Delta = \{ z : \mathrm{Class}, A : \mathrm{Type}, F : \mathrm{Class} \}$.
  - *Introduction Rule:* Introduced by universal/parametric binders, e.g. `ELam`:
    $$\frac{\Delta, z : \mathrm{Class}; \Gamma \vdash e : T}{\Delta; \Gamma \vdash \mathrm{Lam}\,(z:\mathrm{Class}) \Rightarrow e : \forall(z:\mathrm{Class}), T}$$
- **Proof Hypothesis Environment $\Gamma$:**
  Tracks assumed antecedent propositions / hypotheses available for logical deduction.
  - *Example:* $\Gamma = \{ h_{\mathrm{In}} : z \in \{x \mid \bot\}, h_{\mathrm{Sub}} : A \subseteq B \}$.
  - *Introduction Rule:* Introduced by implication binders, e.g. `EFn`:
    $$\frac{\Delta; \Gamma, h : P \vdash e : Q}{\Delta; \Gamma \vdash \mathrm{fn}\,(h:P) \Rightarrow e : P \to Q}$$

---

## 4. Disambiguation of Overloaded Delimiters and Symbols

| Glyph | Role 1 | Role 2 | Role 3 | Disambiguation Criterion |
|---|---|---|---|---|
| `⟦ ... ⟧` (U+27E6 / U+27E7) | Antiquotation term bracket (`EAnti` / `EEval`) in explicit substitution | External model evaluation $\llbracket \phi \rrbracket_{\mathcal{M}}$ | - | Antiquotation `⟦ e ⟧` is an internal AST expression constructor embedding a term back into a formula; semantic evaluation $\llbracket \phi \rrbracket_{\mathcal{M}}$ takes a model subscript and variable valuation. |
| `[ ... ]` (U+005B / U+005D) | Relational image $f[A] \equiv \{y \mid \exists x \in A, \langle x, y \rangle \in f\}$ | Dunaev class-list $[X_1, \ldots, X_n]$ | Premise judgement list $[J_1, \ldots, J_k] \vdash \phi$ | $f[A]$ follows a relation symbol $f$; class-lists contain comma-separated class expressions; premise lists contain sequent judgements. |
| `⟨ ... ⟩` (U+27E8 / U+27E9) | Object ordered pair $\langle a, b \rangle$ | Syntactic formula quotation $\langle \phi \rangle$ / `‹φ›` (`HQuote`) | - | $\langle a, b \rangle$ encloses 2 comma-separated terms; $\langle \phi \rangle$ encloses a single formula. |
| `Set(X)` vs `isSet(X)` | ASCII concrete syntax keyword in `.nbg` | Unicode/LaTeX predicate $\operatorname{isSet}(X) \equiv \exists Y, X \in Y$ | Sort `Set` | `Set(X)` is the surface parser keyword; $\operatorname{isSet}(X)$ is the object-language sethood predicate of sort $\mathrm{Class} \to \mathrm{Prop}$, avoiding confusion with the sub-sort `Set`. |

---

## 5. The Propositional Logical Base (A01–A13 + MP) & Classical Completeness

The propositional kernel consists of thirteen axiom schemas (`A01`–`A13`) together with the single primitive inference rule **Modus Ponens** (`RulModusPonens` / `MP`):

$$\frac{\Gamma \vdash \alpha \to \beta \quad \Gamma \vdash \alpha}{\Gamma \vdash \beta}$$

### Classical Propositional Completeness
This logical foundation forms a complete deductive system for classical propositional logic:
1. **Positive Implicational Logic & Deduction Theorem:**
   - `A01` (Weakening: $\alpha \to (\beta \to \alpha)$) and `A02` (Frege Distribution: $(\alpha \to (\beta \to \gamma)) \to ((\alpha \to \beta) \to (\alpha \to \gamma))$) generate positive implicational logic. By Herbrand's Deduction Theorem, $\Gamma, \alpha \vdash \beta$ if and only if $\Gamma \vdash \alpha \to \beta$.
2. **Conjunction and Disjunction:**
   - `A03`–`A05` govern conjunction pairing and left/right projections ($\alpha \land \beta \to \alpha$, $\alpha \land \beta \to \beta$, $\alpha \to (\beta \to \alpha \land \beta)$).
   - `A06`–`A08` govern disjunction left/right injections and case analysis ($(\alpha \to \gamma) \to ((\beta \to \gamma) \to (\alpha \lor \beta \to \gamma))$).
3. **Classical Negation & Falsum:**
   - `A09` (Negation Elimination: $\neg\alpha \to (\alpha \to \bot)$).
   - `A10` (Contraposition / Negation Introduction: $(\alpha \to \neg\beta) \to (\beta \to \neg\alpha)$).
   - `A11` (Principle of Explosion / Ex Falso Quodlibet: $\bot \to \alpha$).
   - `A12` (Law of Excluded Middle: $\alpha \lor \neg\alpha$).
   - `A13` (Verum: $\top$).

### Redundancy & Derivability Analysis
- **Converse of A09 ($(\alpha \to \bot) \to \neg\alpha$):**
  Postulating both directions of negation-falsum equivalence is redundant. The converse direction $(\alpha \to \bot) \to \neg\alpha$ is derivable in the system:
  1. Instantiating `A10` with $\beta := \top$ gives $((\alpha \to \neg\top) \to (\top \to \neg\alpha))$.
  2. With $\bot \equiv \neg\top$ (or chaining through Ex Falso `A11` and `A01`/`A02`), whenever $\Gamma \vdash \alpha \to \bot$, chaining yields $\Gamma \vdash \top \to \neg\alpha$, and applying `MP` with `A13` ($\top$) derives $\Gamma \vdash \neg\alpha$.
- **Double Negation Elimination ($\neg\neg\alpha \to \alpha$):**
  Follows immediately from Excluded Middle `A12` ($\alpha \lor \neg\alpha$) and disjunction elimination `A08`, where $\alpha \to \alpha$ is identity (derived from `A01` and `A02`) and $\neg\alpha \to (\neg\neg\alpha \to \alpha)$ follows from `A09` and Ex Falso `A11`.

---

## 6. Side-Condition Vocabulary & Variable Sorts

The metatheory evaluates explicit side conditions at Metalevel 1 before admitting kernel derivations:

1. **`FFI(t, x, φ)` — Free For Installation (Substitution Safety):**
   - *Formal Meaning:* The term $t$ is *free for substitution* into variable $x$ in formula $\varphi$.
   - *Condition:* No free variable occurring in $t$ becomes captured by any quantifier or binder ($\forall, \exists, \{ \cdot \mid \cdot \}, \lambda$) whose scope encloses an occurrence of $x$ in $\varphi$.
   - *Used In:* Universal Instantiation (`RulForallInstantiation` 2.02) and Existential Introduction (`RulExistsInstantiation` 2.03).
2. **`NFV(x, φ)` — Not a Free Variable ($x \notin \operatorname{FV}(\varphi)$):**
   - *Formal Meaning:* Variable identifier $x$ does not occur free in formula or expression $\varphi$.
   - *Condition:* $\forall v \in \operatorname{FV}(\varphi), v \neq x$.
   - *Used In:* Universal Abstraction (`RulForallAbstraction` 2.04: $B \to A \vdash B \to \forall x. A$ requires $\operatorname{NFV}(x, B)$) and Existential Elimination (`RulExistsAbstraction` 2.05: $A \to B \vdash (\exists x. A) \to B$ requires $\operatorname{NFV}(x, B)$).
3. **`LCEWIP` — Large Conglomerate Expression With Incomplete Parameters:**
   - *Formal Meaning:* The top-level conglomerate sort in `typetheory.ML`.
   - *Role:* In Morse-Kelley class theory, collections of proper classes cannot be classes themselves without paradox; they are classified as conglomerates. `LCEWIP` is the syntactic AST constructor reserving space for universe hierarchies, reflected metatheory judgements, and parameterized conglomerate signatures.
4. **`Name` vs `Variable`:**
   - **`Name`:** A pure syntactic token / string identifier (`Name of string`, e.g. `"x"`, `"y"`, `"A"`). Names are un-typed and carry no semantics on their own.
   - **`Variable`:** A typed object-language syntactic variable (`TyVariable_id of Name * Type`, e.g. `(Name "x", TClass)`). A `Variable` pairs an identifier with its sort constraint, enabling deterministic sort-checking in binders and substitution passes.
