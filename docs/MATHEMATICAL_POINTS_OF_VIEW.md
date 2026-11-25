# Mathematical Points of View: How Distinct Type Systems, Languages, and Metalevels Model One Another Inside a Single Foundational System

> *"Loosely speaking, everything has a certain type, but it just depends on how we look at it—different type systems or levels or languages and so on. What is super cool about mathematics is that all of those systems can (and eventually should) be modelled within the very system we are developing. They just represent different views on what is what. And we are simply untangling and refining these different points of view."*

---

## 1. The Core Insight: Untangling Rather Than Collapsing

When mathematicians, logicians, and computer scientists write $x : A$, they may mean seven subtly different things depending on their **point of view**:
1. A class $x$ satisfying a class-membership or conglomerate property $A(x)$ in Morse-Kelley class theory (`MKTD1-theory`).
2. A semantic object classified by a higher-order predicate on classes (`Huge_Col`, where a "type" is a conglomerate $\mathrm{Class} \to \mathrm{Bool}$).
3. An element of an internalized set-theoretic model of dependent type theory ($p \in \Sigma(B)$, $f \in \Pi(B)$, $x \in U = V_{U \cap \mathrm{On}}$).
4. A proof term $p$ inhabiting a proposition-as-type $A$ in dependent type theory (`MKTD2-theory` / `MKTD2-system`).
5. A Standard ML value inside the proof assistant's metalanguage (`typetheory.ML`), where the Off-by-One Functorial Law holds: semantic `Class` is `Nonstored.t`, and SML manipulates syntactic expressions `Class.Expre` $\hookrightarrow$ `Class.Expression` $\hookrightarrow$ `Class.Expression.Expression`.
6. A topological wire-and-box syntax graph modulo bound-variable naming (`WireBoxSchema`, following Vereschagin & Shen).
7. A Gödel-coded set/class inside the object theory itself (`Enc(u)`, `Dec(c)`, `SubstVar(t, x, v)`), where the object theory models its own syntax, substitution, and derivability.

Confusion arises only when two points of view are silently conflated. **Mathematical clarity—and the power of the Obelisk Proof Assistant—comes from untangling each point of view cleanly and then constructing explicit, verified bridges (`variant_bridge.ML`, internal models, and reflection operators) showing how our foundational system models all of them.**

```
                      +-------------------------------------------------------+
                      |     View 5: SML Metalanguage Tower (typetheory.ML)    |
                      |  Nonstored.t -> .Expre -> .Expression -> .Expr.Expr   |
                      +-------------------------------------------------------+
                                     |                         |
                    generates &      |                         |  verified by
                    type-checks      v                         v
+-----------------------------------------+               +-----------------------------------------+
|     View 1: Pure Class Ontology         |               |   View 4: Propositions-as-Types         |
|           (MKTD1-theory)                | <===========> |           (MKTD2-theory)                |
|  Every object is a Class; sets are      | variant_bridge|  Formulas are Types (A : Type);         |
|  elements (x in Y); Dunaev pairs (A,B)  |               |  proofs are lambda-terms (p : A)        |
+-----------------------------------------+               +-----------------------------------------+
       |                        |                                            ^
       | predicates on classes  | internal set-theoretic models              | models Sigma, Pi,
       v                        v                                            | Universes inside MKTD1
+-----------------------------------------+               +-----------------------------------------+
|  View 2: Conglomerates-as-Types         |               | View 3: Internal Dependent Type Models  |
|    (Huge_Col : Class -> Bool)           |               |  Sigma(B), PiModel(B), V_alpha,         |
|  Class = \C.Top, Set = \C.(C set)       |               |  Grothendieck-Tarski U = V_{U inter On} |
+-----------------------------------------+               +-----------------------------------------+
       |                                                                     |
       +----------------------------------+----------------------------------+
                                          |
                                          v
                      +-------------------------------------------------------+
                      | View 6 & View 7: Combinatorial Syntax & Self-Model    |
                      |  WireBoxSchema (bound-variable-free graphs) &         |
                      |  Internalized Metatheory (Enc, Dec, SubstVar, T vs F) |
                      +-------------------------------------------------------+
```

---

## 2. View 1: The Pure Class-Ontological View (`MKTD1-theory` at Metalevel 0)

In **View 1**, the universe of discourse consists entirely of **Classes** (`Class`):
- **Everything at the object level is a `Class`**:
  - A **set** is not a separate syntactic sort; a set is simply a class that belongs to at least one class:
    $$X\;\mathrm{set} \iff \exists Y:\mathrm{Class},\; X \in Y \iff X \in V \quad (\texttt{\#DefIsSet})$$
  - A **proper class** is a class that is not an element of any class:
    $$K\;\mathrm{proper} \iff \neg(K\;\mathrm{set}) \iff K \notin V \quad (\texttt{\#DefIsProperClass})$$
- **Why Class Comprehension Must Never Restrict the Binder to `Set`**:
  - Because membership $z \in \{x : \mathrm{Class} \mid \varphi(x)\}$ automatically enforces that any element $z$ of a class is a set ($z \in V \land \varphi(z)$, `#RulClassComprehension`), the bound variable $x$ in $\{x : \mathrm{Class} \mid \varphi(x)\}$ ranges over `Class`.
- **Total Class Operations via Dunaev Tagged Ordered Pairs**:
  - In classical set theory, Kuratowski's pair $\{\{A\}, \{A, B\}\}$ breaks down on proper classes because $\{A\} = \emptyset$ whenever $A$ is a proper class.
  - In View 1, every class $A$ can be tagged via $\mathrm{mark}(A, n) = \{x \mid \exists a \in A,\; x = \{\{a\}, \{a, n\}\}\}$ (`#DefTaggingMark`), and the **Dunaev Ordered Pair**:
    $$(A, B) = \mathrm{mark}(A, 0) \cup \mathrm{mark}(B, 1) \quad (\texttt{\#DefDunaevOrderedPair})$$
    is injective on **all** classes $A, B$—whether sets or proper classes (`#ThmDunaevOpairInjective`)!
  - Consequently, families (`F family`), class-functions (`F class-function`), set-functions (`f function`), projections (`pr1`, `pr2`), and domain/image operations (`Dom(F)`, `F[A]`, `F(x)`) are defined uniformly on all classes.

---

## 3. View 2: The Conglomerate / Predicate-on-Classes View (`Huge_Col` / `LPredicate`)

What if we want to speak of "types of classes"—such as the type of all classes, the type of all sets, the type of all ordinals, or the type of all families—without abandoning View 1?
In **View 2**, formalized in `program/types/typetheory.ML` (`Huge_Col` / `Type_Base_0`), **a Type of classes is a Conglomerate—that is, a unary predicate on classes**:
$$T : \mathrm{Class} \to \mathrm{Bool}$$
- Under this point of view:
  - The default type `Class` (`TClass`) is the trivial universal conglomerate $\lambda X:\mathrm{Class}.\,\top$ (`typetheory.ML:750`: `"TClass => TpTop"`).
  - A typed quantifier $\forall(x : A)\varphi(x)$ is guarded by the conglomerate predicate $A(x)$:
    $$\forall(x : A)\varphi(x) \equiv \forall(x : \mathrm{Class})\big(A(x) \longrightarrow \varphi(x)\big)$$
    and when $A = \mathrm{Class}$, the guard $A(x) = \top$ vanishes canonically.
  - Sub-classifications such as `Ord(X)`, `Card(X)`, `(F family)`, `(f function)`, and `(U universe)` are simultaneously unary predicates in View 1 and refined conglomerate types in View 2.

---

## 4. View 3: Internalized Set-Theoretic Models of Dependent Type Theory (`Sigma`, `PiModel`, `V_α`, `U`)

Can rich dependent type theories (Martin-Löf dependent sums $\Sigma$, dependent products $\Pi$, natural numbers, cumulative universes) be constructed *inside* the class ontology of View 1?
In **View 3**, formalized in `program/types/entries.ML` and `program/types/foundations.ML`, dependent type constructions are modeled directly as classes built from families (`F family`):

| Type-Theoretic Concept | Internal Model Inside `MKTD1-theory` (`entries.ML` / `foundations.ML`) | Key Proved Theorems in Kernel |
| :--- | :--- | :--- |
| **Indexed Type Family** $x : A \vdash B(x)\;\mathrm{Type}$ | A class-family $B$ (`(B family)`, `#DefIsFamily`) with index domain $A = \mathrm{Dom}(B)$ and fiber $B(x) = \mathrm{valOf}(B, x)$ (`#DefValOf`). | `#ThmValOfUniqueElement`, `#ThmConcentratedValOfIn`, `#ThmFlatProperValOfEq` |
| **Dependent Sum Type** $\Sigma(x : A), B(x)$ | $\Sigma(B) = \{p : \mathrm{Class} \mid \exists x \in \mathrm{Dom}(B),\; \exists y \in B(x),\; p = (x, y)\}$ (`#DefSigmaModel`). | `#ThmSigmaModelMemberChar`, `#ThmSigmaModelPairIntro`, `#ThmSigmaModelProjections` |
| **Dependent Product Type** $\Pi(x : A), B(x)$ | $\Pi(B) = \{f : \mathrm{Class} \mid (f\;\mathrm{function}) \land (\mathrm{Dom}(f) = \mathrm{Dom}(B)) \land \forall x \in \mathrm{Dom}(B),\; f(x) \in B(x)\}$ (`#DefPiPredicateModel`). | `#ThmPiPredicateModelChar`, `#ThmPiPredicateModelApp`, `#ThmPiPredicateModelLambdaIntro` |
| **Natural Numbers Type** $\mathbb{N}$ | Minimal inductive ordinal $\omega = \bigcap\{X \mid \mathrm{Ind}(X)\}$ (`#DefFiniteOrdinalsOmega`) and general `NatModel(M)` (`#DefNaturalNumbersModel`). | `#ThmOmegaIsSet`, `#ThmMathematicalInductionOnOmega`, `#ThmOmegaSatisfiesNatModel` |
| **Cumulative Hierarchy** $V_\alpha$ | Transfinite recursion operator $\mathrm{TransfiniteRec}(G)$ (`#DefTransfiniteRecursionOperator`) applied to $\mathrm{VonNeumannStepG}$ (`#DefVonNeumannStepGenerator`). | `#ThmTransfiniteRecursionIsClassFunction`, `#ThmTransfiniteRecursionEquation`, `#ThmVonNeumannHierarchySatisfiesVStageLaws` |
| **Grothendieck-Tarski Type Universes** $\mathcal{U}$ | A class $U$ satisfying `Hereditary(U) ∧ Powerful(U) ∧ Pairful(U) ∧ IndexedUnionClosed(U)` (`#DefUniverse`). | `#ThmUniverseOrdinalIntersectionIsLimitOrdinal`, `#ThmUniverseEqVonNeumannStageInterOn` ($U = V_{U \cap \mathrm{On}}$) |

Notice the mathematical depth of `#ThmUniverseEqVonNeumannStageInterOn`: any class $U$ closed under the type-theoretic universe operations (transitivity, power sets, pairs, and family-indexed unions) is **provably identical** to the von Neumann stage $V_{U \cap \mathrm{On}}$ indexed by the limit ordinal $U \cap \mathrm{On}$!

---

## 5. View 4: The Constructive Curry-Howard Propositions-as-Types View (`MKTD2-system` / `MKTD2-theory`)

In **View 4**, implemented in `program/dependent_prover.ML`, `program/nbg_compiler.ML`, and `program/nbg_theorems.ML`:
- **Formulas Are Types (`Fm : Type`) and Proofs Are $\lambda$-Terms (`p : A`)**:
  - Instead of a sequent $\Gamma \vdash \varphi$ separated from its derivation tree, a theorem is a typing judgement $\Gamma \vdash p : A$.
  - Universal quantification $\forall(x : A)\varphi(x)$ and material implication $\varphi \longrightarrow \psi$ are unified as the dependent product $\Pi(x : A), B(x)$ (with non-dependent special case $A \to B$), introduced by $\lambda$-abstraction `Lam(x, A, body)` and eliminated by application `App(f, a)`.
  - Existential quantification $\exists(x : A)\varphi(x)$ and conjunction $\varphi \land \psi$ are unified as the dependent sum $\Sigma(x : A), B(x)$ (with non-dependent special case $A \times B$), introduced by `Pair(a, b)` and eliminated by projections `Fst(p)` and `Snd(p)`.
  - False formulas are uninhabited types isomorphic to the empty type $\mathbb{0}$ (`Void` / `Bot`).
- **How View 4 Connects to Views 1 and 3 (`program/variant_bridge.ML`)**:
  - Every proof term $p : A$ in `MKTD2-system` forgets down to a valid sequent derivation in `MKTD1-system`.
  - Conversely, the dependent type constructors $\Sigma(x:A), B(x)$ and $\Pi(x:A), B(x)$ of `MKTD2-system` are interpreted inside `MKTD1-theory` by the set-theoretic models $\Sigma(B)$ (`#DefSigmaModel`) and $\Pi(B)$ (`#DefPiPredicateModel`) of View 3.

---

## 6. View 5: The SML Metalanguage Functorial View (`typetheory.ML` Off-by-One Tower)

When we inspect the Standard ML source code of the kernel (`program/types/typetheory.ML`), we see a fifth point of view: **how a finite computer program in SML represents infinite mathematical classes without conflating ML values with platonic classes**.

1. **The Off-by-One Representation Principle (`Nonstored.t`)**:
   - In `typetheory.ML`, the base semantic types `Class_Base_0.t`, `Truth_Base_0.t`, `Stmt_Base_0.t`, `Theory_Base_0.t` are all uninhabited abstract tokens (`Nonstored.t`). You can never hold a semantic proper class like $V$ or $\mathrm{On}$ as a raw value in RAM.
2. **The Functorial Expression Tower (`MAKE` Functor)**:
   - Applying the `MAKE` functor (`typetheory.ML:800`) to a base specification `B` lifts its head pattern constructors (`B.Expre`, Stage 1b) into a full expression algebra (`B.Expression`, Stage 1c) closed under:
     - `EInject : B.Expre -> B.Expression` (head symbol injection),
     - `EVar : Variable -> B.Expression` (object/meta variable leaf),
     - `ELet : (UCol * UCol * 'a * 'b LBound_id) -> B.Expression` (explicit capture-avoiding substitution),
     - `EIf : Truth.Expression * B.Expression * B.Expression -> B.Expression` (conditional),
     - `EEval : B.Expression.Expression -> B.Expression` (evaluation of a reflected Level-2 expression).
   - Applying `MAKE` a second time yields `B.Expression.Expression` (Stage 2), where Level-1 expressions are themselves quoted (`EQuote` / `HQuote` / `HLT`) as data for metatheoretic operations (`FV`, `IFV`, `FFI`, `NFV`).

---

## 7. View 6: The Combinatorial Wire-and-Box View (Vereschagin & Shen `WireBoxSchema`)

Why do logicians say that $\forall x(x \in A \implies x \in B)$ and $\forall y(y \in A \implies y \in B)$ are the *same* formula, even though the strings `"x"` and `"y"` differ?
In **View 6**, following N. K. Vereschagin and A. Shen (*Mathematical Logic and Set Theory*) and formalized in `ai_playground/symbol_ontology.ML`:
- Bound variable names are merely temporary coordinate labels for **wires** connecting a **binder box** ($\forall, \exists, \kappa, \iota, \tau, \lambda$) to the input ports of predicates and operators inside its scope.
- When bound variable names are erased (`erase_bound_names_to_wires` in `ai_playground/symbol_ontology.ML`), every expression canonically projects to a name-free combinatorial object (`WireBoxSchema`) using canonical de Bruijn wire indices (`Wire(depth)`), while free variables remain labeled external ports (`FreePort("A")`, `FreePort("B")`).
- Two expressions are $\alpha$-equivalent (`alpha_eq_fm` in `04_subst.ML`) if and only if they have the exact same `WireBoxSchema`!
- Furthermore, the capture-avoidance condition `Fm.FFI(t, x, φ)` has a geometric meaning in View 6: plugging the syntax graph of $t$ into the free port $x$ of $\varphi$ is valid iff no free port of $t$ gets soldered onto an internal binder wire of $\varphi$.

---

## 8. View 7: The Self-Referential Internalized Metatheory View (`Enc`, `Dec`, `SubstVar`, $\mathcal{T}$ vs. $\mathcal{F}$)

Finally, in **View 7**, the circle closes completely: **the metatheory (View 5 and View 6) is embedded back inside the object class theory (View 1)!**
- Expressions can be named inside the theory by the coding symbol $\mathrm{Enc}(o)$ (`CpEnc`), a metalevel symbol excluded from $\mathrm{Fm}_0$. The catalogue has no axioms about coding yet (no round-trip law $\mathrm{Dec}(\mathrm{Enc}(u)) = u$).
- The operator $\mathrm{SubstVar}(t, x, v)$ (`#DefReducedVarSubst`) is the class conditional
  $$\mathrm{SubstVar}(t, x, v) = \mathrm{IF}\; v = x \;\mathrm{THEN}\; t \;\mathrm{ELSE}\; v \;\mathrm{FI}$$
  on arbitrary classes, with its hit, miss, self and diagonal laws proved in the kernel (`#ThmReducedVarSubstLaws`). It is intended as the atomic case of substitution applied to *codes* of variables; that link (through $\mathrm{Enc}$) is not formalised, so $\mathrm{SubstVar}$ is not itself syntactic substitution (FACTBOOK §4: substitution acts on expressions, not on classes).
- The theories $\mathcal{T}, \mathcal{F}, \mathcal{E}, \mathcal{W} : \mathrm{Theory}$ and the derivability relation $(\mathcal{W}, \Gamma \vdash \varphi)$ (`TpHolds`) are objects of reasoning. Löb's theorem (`#ThmLoeb`) and Gödel's second incompleteness theorem (`#ThmSecondIncompleteness`) are *stated* and postulated, not derived (FACTBOOK §3). The Metalevel `0` (`Fm_0`) vs. Metalevel `+1` stratification keeps them away from comprehension and definitions.
