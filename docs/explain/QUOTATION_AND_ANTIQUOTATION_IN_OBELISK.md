# Quotation, Antiquotation, and Semantic Valuation in the Obelisk Proof Assistant
## The Shift-to-Term Principle, Signature Reconciliation, and Classical Metatheory

**Author:** Georgy Dunaev  
**Project:** Obelisk Proof Assistant (`set_theory_prover`)  
**Foundational Theory:** Morse–Kelley (MK) & Von Neumann–Bernays–Gödel (NBG) Class Theory  
**Implementation:** Standard ML (Poly/ML), MKTD1A (`mktd1/main/all.ML`) & MKTD3 (`DependentTypeChecker`)  

---

## 1. Executive Summary & Foundational Distinctions

In metaprogramming and formal reflection, four conceptually distinct operations are often conflated if their domains and codomains are not written out explicitly. Following the book's `010_logic.tex` and `130_classes_as_types.tex` together with the index (`generated/theory_db.json`) and `program/mktd1/pedestal/typetheory.ML`, the **Obelisk Proof Assistant** keeps these maps strictly separate:

1. **Quotation (`‹e›`) and coding (`Enc`) are two operations.**
   The quotation `‹e›` is an expression that names the expression $e : A.\mathrm{Expression}$ (for example a formula
   $\varphi : \mathrm{Fm}$); it lies one metalevel above $e$ (`MKTD1A/symbols/quotation.html`). Coding is a function
   $\operatorname{Enc} : A.\mathrm{Expression} \to \mathrm{Class}$: $\operatorname{Enc}(e)$ is a hereditary set in
   $\operatorname{Code}_A \subseteq V$ (`MKTD1A/symbols/enc.html`). So `‹x ∈ y›` names a formula, and `Enc(‹x ∈ y›)` is a
   set, the code of that formula. Both act on **syntax**, not on arbitrary classes.
2. **Syntactic Decoding (`Dec_A : Class → A.Expression` on valid codes $\operatorname{Code}_A \subseteq V$):**
   Recovers the syntactic AST from a valid class code $c \in \operatorname{Code}_A$, satisfying the typed syntactic round-trip identity $\operatorname{Dec}_A(\operatorname{Enc}(e)) = e$ for every $e : A.\mathrm{Expression}$ (`MKTD1A/symbols/dec.html`).
3. **Antiquotation (`⟦u⟧`, constructor `EAnti`) and evaluation (`eval(u)`, constructor `EEval`):** The dual of quotation (NOTATION.txt).
   Quotation `‹φ›` (LaTeX `\langle\varphi\rangle`) goes one metalevel up; antiquotation `⟦u⟧`
   (U+27E6/U+27E7, `MKTD1A/symbols/antiquotation.html`) takes `u : A.Expression` one metalevel down.
   Inside a quotation template ‹… ⟦u⟧ …› it splices the syntax tree $u$ (e.g.
   $\operatorname{Dec}_A(c)$) (LaTeX $[\![ u ]\!]$). Evaluation is a different constructor with its own
   notation, `eval(u)` (`EEval`). White square brackets have no other meaning, and angle brackets
   denote only quotation; the ordered pair is `(a, b)` (FACTBOOK §7).
4. **Type-Indexed Expression Translation ($\mu_A$) vs. Assignment-Indexed Valuation ($\mu^{\mathrm{val}}_\rho$):**
   Reconciles the type-indexed translation $\mu_A : A.\mathrm{Expression} \to \mathrm{Class}.\mathrm{Expression}$ used in `130_classes_as_types.tex` and `axm_meta_generalisation` with the assignment-indexed valuation shorthand $\mu^{\mathrm{val}}_\rho : \mathrm{Class}.\mathrm{Expression} \to \mathrm{Class}$ used on the symbol pages (`MKTD1A/symbols/mu-interpretation.html`, `MKTD1A/symbols/eval.html`) via the explicit composite
   $$\operatorname{Eval}_{(A, \rho)}(c) \;=\; \operatorname{Val}_\rho\!\bigl(\mu_A(\operatorname{Dec}_A(c))\bigr).$$

---

## 2. The "Shift-to-Term" Architectural Principle

### 2.1 Why Semantic Classes Are Distinguished from Inductive Syntax Datatypes
In guarded class theories such as NBG and Morse–Kelley (`thm_class_comprehension`: $x \in \{z \mid \varphi(z)\} \iff \operatorname{Set}(x) \land \varphi(x)$):
- **The Russell Class Is a Legitimate Proper Class, Not a Contradiction:** Forming $R = \{x \mid x \notin x\}$ under guarded comprehension yields $x \in R \iff \operatorname{Set}(x) \land x \notin x$. By Regularity (`axm_regularity`), $R = V$, and the standard Russell argument simply proves the theorem $\neg\operatorname{Set}(R)$ ($\operatorname{Proper}(R)$), not a contradiction.
- **Why `Class` Cannot Be Replaced by a Naive Inductive Datatype:** Finite syntax datatypes (`Fm`, `Class.Expression`) are inductively generated and perfectly compatible with a class-theoretic semantics. What would be unsound is asserting that every semantic class $X : \mathrm{Class}$ is the denotation of a finite syntax tree (surjectivity of valuation) or granting an unguarded sethood/comprehension elimination principle that omits $\operatorname{Set}(x)$:
  1. **Cardinal / Diagonal Obstruction (`130_classes_as_types.tex`):** The inductive datatype of finite expressions is countable, whereas the conglomerate of semantic classes (even subclasses of $\omega$, corresponding to functions $\mathbb{N} \to \{0,1\}$) is uncountable. As proved by diagonalization in `130_classes_as_types.tex` (evaluating the $n$-th code at $n$ with a fixed default for non-codes and flipping the bit), no map from countable finite syntax can denote every semantic class in the fixed standard interpretation.
  2. **Non-Injectivity of Valuation on Syntax:** Distinct syntactic expressions can have identical semantic values: for example, the arithmetic expressions $0 + 0$ and $0$ satisfy $\operatorname{Val}_\rho(\text{‹}0 + 0\text{›}) = \operatorname{Val}_\rho(\text{‹}0\text{›}) = \emptyset$, yet they are distinct ASTs with distinct codes $\operatorname{Enc}(\text{‹}0 + 0\text{›}) \neq \operatorname{Enc}(\text{‹}0\text{›})$.

### 2.2 The Shift-to-Term Architecture (`program/mktd1/main/all.ML` & `130_classes_as_types.tex`)
To maintain a rigorous separation between finite syntax in ML memory and arbitrary semantic classes in the model, Obelisk employs the **Shift-to-Term** principle:
> *"If something has type `'a` in theory, then it should have type `'a expression` in the implementation."*

Under this architecture:
- **In the implementation (`program/mktd1/pedestal/typetheory.ML`):** Pedestal functions manipulate finite syntactic expressions $\varphi : \mathrm{Truth}.\mathrm{Expression}$ (`Fm`) and $t : \mathrm{Class}.\mathrm{Expression}$.
- **In the semantics (`010_logic.tex`, `130_classes_as_types.tex`):** Semantic valuation $\operatorname{Val}_\rho(\varphi) = [\![ \varphi ]\!]_\rho \in \mathrm{Bool}$ and $\operatorname{Val}_\rho(t) = [\![ t ]\!]_\rho : \mathrm{Class}$ interprets those finite expressions under an assignment $\rho : \mathrm{Variable} \to \mathrm{Class}$.

---

## 3. Exact Signatures of Quotation, Decoding, Translation, and Valuation

To prevent any ambiguity between the book (`010_logic.tex`, `130_classes_as_types.tex`), the index (`axm_meta_instantiation`, `axm_meta_generalisation`), and the symbol pages (`generated/symbols/*.html`), every reflection operator is equipped with its explicit domain, codomain, valid-code carrier, and parameters:

### 3.1 Syntactic Coding (`Enc`) and Decoding (`Dec_A`)
For each syntactic category $A.\mathrm{Expression}$ (such as $\mathrm{Class}.\mathrm{Expression}$, $\mathrm{Variable}.\mathrm{Expression}$, or $\mathrm{Truth}.\mathrm{Expression} = \mathrm{Fm}$):
- **Syntactic Coding (`Enc_A`):**
  $$\operatorname{Enc}_A : A.\mathrm{Expression} \longrightarrow \operatorname{Code}_A \subseteq V \subseteq \mathrm{Class}.$$
  `Enc_A` is injective on syntax: $\operatorname{Enc}_A(e_1) = \operatorname{Enc}_A(e_2) \implies e_1 = e_2$ as syntactic expressions. Because `Enc_A` takes an *already represented expression* $e : A.\mathrm{Expression}$ as input, coding $e$ requires no universal naming theorem for arbitrary semantic classes.
- **Valid-Code Domain ($\operatorname{Code}_A$) and Decoding (`Dec_A`):**
  $$\operatorname{Dec}_A : \mathrm{Class} \longrightarrow A.\mathrm{Expression}.$$
  Let $\operatorname{Code}_A = \operatorname{im}(\operatorname{Enc}_A) \subseteq V$ be the set of valid syntactic codes for category $A$.
  - **Syntax Round-Trip Identity (Unconditional on $A.\mathrm{Expression}$):**
    $$\forall e : A.\mathrm{Expression},\qquad \operatorname{Dec}_A(\operatorname{Enc}_A(e)) = e.$$
  - **Code Round-Trip Identity (Guarded by Valid-Code Domain $\operatorname{Code}_A$):**
    $$\forall c : \mathrm{Class},\qquad c \in \operatorname{Code}_A \implies \operatorname{Enc}_A(\operatorname{Dec}_A(c)) = c.$$
    *(For $c \notin \operatorname{Code}_A$, $\operatorname{Dec}_A(c)$ returns a fixed default syntactic variable/constant $e^{\mathrm{def}}_A$, so $\operatorname{Enc}_A(\operatorname{Dec}_A(c)) = c$ holds if and only if $c \in \operatorname{Code}_A$.)*

### 3.2 Antiquotation (`⟦u⟧`) and evaluation (`eval(u)`)
Quotation and antiquotation are written with different brackets (NOTATION.txt): quotation with angle
brackets (`‹φ›`, LaTeX `\langle\varphi\rangle`), antiquotation with white square brackets (`⟦u⟧`,
ASCII `[|u|]`).
1. **Splicing inside a quotation:** in $\text{‹}\dots[\![ u]\!]\dots\text{›}$ the subterm
   $u : A.\mathrm{Expression}$ (for example $u = \operatorname{Dec}_A(c)$ for a code variable $c$) is
   placed into the quoted AST:
   $$\text{‹}\forall x : \mathrm{Class}.\;[\![ \operatorname{Dec}_{\mathrm{Fm}}(c) ]\!]\text{›} \;:\; \mathrm{Fm}.$$
2. **Evaluation:** `eval(e)` (constructor `EEval`) evaluates `e` under the current assignment
   $\rho : \mathrm{Variable} \to \mathrm{Class}$; semantically it is $\operatorname{Val}_\rho(e)$, with
   $\operatorname{Val}_\rho : \mathrm{Class}.\mathrm{Expression} \to \mathrm{Class}$ and
   $\operatorname{Val}_\rho : \mathrm{Truth}.\mathrm{Expression} \to \mathrm{Bool}$.

### 3.3 Reconciling the Two Conventions for $\mu$ and $\operatorname{eval}$
Across the project documentation and symbol pages, the letter $\mu$ appears with two different subscript types. Both are mathematically sound once their signatures are distinguished:

| Notation | Subscript Parameter | Exact Signature | Role & Where Used |
| :--- | :--- | :--- | :--- |
| **$\mu_A$** (Type-Indexed Translation) | Type / Conglomerate $A : \mathrm{Type}$ (e.g. $A = \mathrm{Variable}$) | $\mu_A : A.\mathrm{Expression} \to \mathrm{Class}.\mathrm{Expression}$ | Syntactic coercion/translation from $A$-expressions into class expressions (`130_classes_as_types.tex`; `axm_meta_generalisation`: $\mu_{\mathrm{Variable}} : \mathrm{Variable}.\mathrm{Expression} \to \mathrm{Class}.\mathrm{Expression}$) |
| **$\operatorname{Val}_\rho$** (Semantic Valuation) | Assignment $\rho : \mathrm{Variable} \to \mathrm{Class}$ | $\operatorname{Val}_\rho : \mathrm{Class}.\mathrm{Expression} \to \mathrm{Class}$ | Tarski semantic evaluation of a class expression under assignment $\rho$ (`010_logic.tex`, `130_classes_as_types.tex`) |
| **$\mu^{\mathrm{val}}_\rho$** (Written $\mu_A$ on symbol pages with $A = \rho$) | Assignment $A = \rho : \mathrm{Variable} \to \mathrm{Class}$ | $\mu^{\mathrm{val}}_\rho : A.\mathrm{Expression} \to \mathrm{Class}$ | Combined valuation shorthand $\mu^{\mathrm{val}}_\rho(e) := \operatorname{Val}_\rho(\mu_A(e))$ (`MKTD1A/symbols/mu-interpretation.html`) |
| **$\operatorname{Eval}_{(A,\rho)}(c)$** (Written $\operatorname{eval}_A(c)$ on symbol pages) | Type $A : \mathrm{Type}$ and assignment $\rho : \mathrm{Variable} \to \mathrm{Class}$ | $\operatorname{Eval}_{(A,\rho)} : \mathrm{Class} \to \mathrm{Class}$ | Composite code evaluation: $\operatorname{Eval}_{(A,\rho)}(c) := \operatorname{Val}_\rho(\mu_A(\operatorname{Dec}_A(c))) = \mu^{\mathrm{val}}_\rho(\operatorname{Dec}_A(c))$ (`MKTD1A/symbols/eval.html`) |

With this composite written explicitly:
- For any expression $e : A.\mathrm{Expression}$, the semantic evaluation of its code $\operatorname{Enc}_A(e)$ satisfies the well-typed round-trip law:
  $$\operatorname{Eval}_{(A,\rho)}\!\bigl(\operatorname{Enc}_A(e)\bigr) \;=\; \operatorname{Val}_\rho\!\bigl(\mu_A(\operatorname{Dec}_A(\operatorname{Enc}_A(e)))\bigr) \;=\; \operatorname{Val}_\rho\!\bigl(\mu_A(e)\bigr) \;=\; \mu^{\mathrm{val}}_\rho(e).$$
- Conversely, two distinct expressions $e_1 \neq e_2$ with $\operatorname{Eval}_{(A,\rho)}(\operatorname{Enc}_A(e_1)) = \operatorname{Eval}_{(A,\rho)}(\operatorname{Enc}_A(e_2))$ (such as $0+0$ and $0$) are **not** forced to have equal codes $\operatorname{Enc}_A(e_1)$ and $\operatorname{Enc}_A(e_2)$, because $\operatorname{Val}_\rho$ is not injective.

---

## 4. Nested Quotation, SML Polymorphic Recursion, and Stratification

### 4.1 The SML Polymorphic Recursion Barrier
In `program/mktd1/pedestal/typetheory.ML` and `program/mktd1/library/small_explanation.txt`, if one attempts to parameterize expressions uniformly by a type variable `'a`:
```sml
datatype 'a expression =
    EyVar   of Variable
  | EQuote  of 'a
  | EAnti   of 'a expression expression
```
then a naive recursive evaluator `fun eval (EAnti ee) = eval (eval ee)` fails Damas–Milner type inference in Standard ML because the inner call requires type `'a expression expression -> 'a expression` while the outer call has type `'a expression -> 'a` (polymorphic recursion).

### 4.2 Finite Type Stratification vs. Arbitrary-Depth Code Trees
Obelisk resolves this in two complementary ways whose scopes should be clearly distinguished:
1. **Finite ML Stratification for Bounded-Depth Meta-Reasoning (`small_explanation.txt`):**
   In `program/mktd1/library/small_explanation.txt`, Georgy Dunaev observed that standard proof-assistant work operates across a fixed, bounded number of meta-levels:
   - **Level 1 (`Term` / `A.Expression`):** Object-language formulas and class expressions of MK/NBG.
   - **Level 2 (`TermTerm`):** Meta-level inference schemas (`axm_meta_instantiation`, `axm_meta_generalisation`) and sequent rules.
   - **Level 3 (`TermTermTerm`):** Tactics and external certificate exporters.
   Fixing a finite ML stratification (`Term`, `TermTerm`) eliminates polymorphic recursion for the bounded-depth fragment ($k \le 2$) used in everyday pedestal rules.
2. **First-Order Set Coding (`Enc_A : A.Expression → Class`) for Arbitrary Finite Depth:**
   Finite depth of each individual syntax tree does *not* imply a single uniform depth bound for an open-ended grammar closed under arbitrary nested quotation. Whenever expressions of arbitrary finite nesting depth must be represented uniformly (as in reflection and Gödel/Löb diagonalization, including `axm_meta_instantiation` and `thm_loeb`), Obelisk encodes syntax trees into the single first-order carrier `Class` via $\operatorname{Enc}_A : A.\mathrm{Expression} \to \operatorname{Code}_A \subseteq V_\omega \subseteq \mathrm{Class}$. Because hereditary sets in $V_\omega$ can have arbitrary finite rank while all inhabiting the same type `Class`, nested codes $\operatorname{Enc}(\text{‹}\dots\text{›}) : \mathrm{Class}$ require no infinite tower of ML type constructors.

---

## 5. Classical semantics, computation and checking

The classical mathematical signature and the executable pure ODL core coexist.
MKTD1A quotation and rule instantiation are checked against explicit syntactic
side conditions. MKTD3 also computes by beta reduction and structural recursion;
its checked programs can implement compilers and proof checkers.

Proof checking, normalization of a specified reduction relation, and canonicity
of closed data terms are separate claims. An inert constant can leave a neutral
normal form; it does not prevent every program containing classical declarations
from computing. The inert-extension argument applies to a calculus already
known to normalize for open terms. It is not a normalization theorem for the
whole current checker. Unrestricted mathematical definition exposure can repeat
even without choice or LEM; see [COMPUTATION_CONTRACT.md](../reference/bootstrap/COMPUTATION_CONTRACT.md).

Neither omitting code generation from the reporting facade nor using explicit
syntax makes dependent conversion polynomial-time. The current bounded
`DependentEval.convFuel` performs computational normalization and controlled
definition exposure. Exhaustion does not count as equality or acceptance.
[BOOTSTRAP.md](../reference/bootstrap/BOOTSTRAP.md) documents the executable path and its limits;
MKTD1A reflection is not thereby implemented in the hosted implicational pilot.

---

## 6. Concrete Example of Level-Explicit Verification

Consider `thm_ordinals_is_ordinal` (in `program/mktd3/theories/ordinals.mktd3`: $\operatorname{isOrdClass}(\mathrm{ON})$):
```sml
(* Level 1: Syntactic statement in Truth.Expression / Term *)
val stmt_O11 = Ord (Const "ON");

(* Level 1: Proof term certificate *)
val record_O11 = valOf (List.find (fn (r : LibraryBase.TheoremRecord) => #name r = "thm_ordinals_is_ordinal") VerifiedTheorems.allTheorems);
val proof_O11 = #proofProgram record_O11;

(* Static pedestal verification: checks proof_O11 : stmt_O11 *)
val () = check (VerifiedTheorems.citationContext record_O11) proof_O11 stmt_O11;
```
- **Syntactic level (`Level 1`):** `stmt_O11` is a finite AST formula; its class code is $\operatorname{Enc}_{\mathrm{Fm}}(\mathtt{stmt\_O11}) \in \operatorname{Code}_{\mathrm{Fm}} \subseteq V$.
- **Semantic level (`Level 0`):** Under any variable assignment $\rho$, its semantic valuation $[\![ \mathtt{stmt\_O11} ]\!]_\rho = \operatorname{Val}_\rho(\mathtt{stmt\_O11}) \in \mathrm{Bool}$ asserts that $\mathrm{ON}$ is transitive and all its members are transitive.
- **Verification:** `check (VerifiedTheorems.citationContext record_O11) proof_O11 stmt_O11` verifies the derivation statically without emitting bytecode.

---

## 7. Summary Table of Reflection & Interpretation Maps

| Operation | Notation | Input $\to$ Output Signature | Domain / Hygiene Condition |
| :--- | :--- | :--- | :--- |
| **Quotation** | $\text{‹}e\text{›}$ | the expression that names $e$ : $A.\mathrm{Expression}$ | Raises the metalevel by one |
| **Coding** | $\operatorname{Enc}_A(e)$ | $A.\mathrm{Expression} \to \operatorname{Code}_A \subseteq \mathrm{Class}$ | Defined on all finite AST expressions $e : A.\mathrm{Expression}$; injective on syntax |
| **Syntactic Decoding** | $\operatorname{Dec}_A(c)$ | $\mathrm{Class} \to A.\mathrm{Expression}$ | Left-inverse on $\forall e,\;\operatorname{Dec}_A(\operatorname{Enc}_A(e)) = e$; right-inverse on valid codes $c \in \operatorname{Code}_A$ |
| **Syntactic Antiquotation (Splicing)** | $\langle u \rangle$ (inside $\text{‹}\dots\text{›}$) | $A.\mathrm{Expression} \to A.\mathrm{Expression}$ | Splices expression $u$ (e.g. $\operatorname{Dec}_A(c)$) into a surrounding quoted AST template |
| **Type-Indexed Expression Translation** | $\mu_A(e)$ | $A.\mathrm{Expression} \to \mathrm{Class}.\mathrm{Expression}$ | Translates typed $A$-expressions into class expressions (`130_classes_as_types.tex` `axm_meta_generalisation`) |
| **Semantic Valuation** | $[\![ e ]\!]_\rho = \operatorname{Val}_\rho(e)$ | $\mathrm{Class}.\mathrm{Expression} \to \mathrm{Class}$ (or $\mathrm{Fm} \to \mathrm{Bool}$) | Evaluates syntax in the model under assignment $\rho : \mathrm{Variable} \to \mathrm{Class}$; not injective ($0+0 \neq 0$) |
| **Assignment-Indexed Valuation** | $\mu^{\mathrm{val}}_\rho(e)$ (written $\mu_A(e)$ with $A=\rho$) | $A.\mathrm{Expression} \to \mathrm{Class}$ | Shorthand for $\operatorname{Val}_\rho(\mu_A(e))$ (`MKTD1A/symbols/mu-interpretation.html`) |
| **Composite Code Evaluation** | $\operatorname{Eval}_{(A,\rho)}(c)$ (written $\operatorname{eval}_A(c)$) | $\mathrm{Class} \to \mathrm{Class}$ | $\operatorname{Val}_\rho(\mu_A(\operatorname{Dec}_A(c)))$; satisfies $\operatorname{Eval}_{(A,\rho)}(\operatorname{Enc}_A(e)) = \mu^{\mathrm{val}}_\rho(e)$ (`MKTD1A/symbols/eval.html`) |
