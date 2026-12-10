# Mathematical Points of View: How Distinct Type Systems, Languages, and Metalevels Model One Another Inside a Single Foundational System

> *"Loosely speaking, everything has a certain type, but it just depends on how we look at it—different type systems or levels or languages and so on. What is super cool about mathematics is that all of those systems can (and eventually should) be modelled within the very system we are developing. They just represent different views on what is what. And we are simply untangling and refining these different points of view."*

---

## 1. The Core Insight: Untangling Rather Than Collapsing

When mathematicians, logicians, and computer scientists write $x : A$, they may mean seven subtly different things depending on their **point of view**:
1. A class $x$ satisfying a class-membership or conglomerate property $A(x)$ in Morse-Kelley class theory (`MKTD1-theory`).
2. A semantic object classified by a higher-order predicate on classes (`Huge_Col`, where a "type" is a conglomerate $\mathrm{Class} \to \mathrm{Bool}$).
3. An element of an internalized set-theoretic model of dependent type theory ($p \in \Sigma(B)$, $f \in \Pi(B)$, $x \in U = V_{U \cap \mathrm{On}}$).
4. A proof term $p$ inhabiting a proposition-as-type $A$ in dependent type theory (`MKTD3-theory` / `MKTD3-system`).
5. A Standard ML value inside the proof assistant's metalanguage (`typetheory.ML`), where the Off-by-One Functorial Law holds: semantic `Class` is `Nonstored.t`, and SML manipulates syntactic expressions `Class.Expre` $\hookrightarrow$ `Class.Expression` $\hookrightarrow$ `Class.Expression.Expression`.
6. A topological wire-and-box syntax graph modulo bound-variable naming (`WireBoxSchema`, following Vereschagin & Shen).
7. A Gödel-coded set/class inside the object theory itself (`Enc(u)`, `Dec(c)`, `SubstVar(t, x, v)`), where the object theory models its own syntax, substitution, and derivability.

Confusion arises only when two points of view are silently conflated. **Mathematical clarity—and the power of the Obelisk Proof Assistant—comes from untangling each point of view cleanly and then constructing explicit bridges between them: internal models (View 3), reflection operators (View 7), and the statement translation of `variant_bridge.ML`, which checks correspondence of statements but transfers no proofs (FACTBOOK §1).**

```
                      +-------------------------------------------------------+
                      |     View 5: SML Metalanguage Tower (typetheory.ML)    |
                      |  Nonstored.t -> .Expre -> .Expression -> .Expr.Expr   |
                      +-------------------------------------------------------+
                                     |                         |
                    generates &      |                         |  checked by
                    type-checks      v                         v
+-----------------------------------------+               +-----------------------------------------+
|     View 1: Pure Class Ontology         |               |   View 4: Propositions-as-Types         |
|           (MKTD1-theory)                | <===========> |           (MKTD3-theory)                |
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

## 2. View 1: The Pure Class-Ontological View (`MKTD1-theory`, object-level formulas)

In **View 1**, the universe of discourse consists entirely of **Classes** (`Class`):
- **Everything at the object level is a `Class`**:
  - A **set** is not a separate syntactic sort; a set is simply a class that belongs to at least one class:
    $$X\;\mathrm{set} \iff \exists Y:\mathrm{Class},\; X \in Y \iff X \in V \quad (\texttt{\#def_is_set})$$
  - A **proper class** is a class that is not an element of any class:
    $$K\;\mathrm{proper} \iff \neg(K\;\mathrm{set}) \iff K \notin V \quad (\texttt{\#def_is_proper_class})$$
- **Why Class Comprehension Must Never Restrict the Binder to `Set`**:
  - Because membership $z \in \{x : \mathrm{Class} \mid \varphi(x)\}$ automatically enforces that any element $z$ of a class is a set ($z \in V \land \varphi(z)$, `#axm_class_comprehension`), the bound variable $x$ in $\{x : \mathrm{Class} \mid \varphi(x)\}$ ranges over `Class`.
- **Total Class Operations via Dunaev Tagged Ordered Pairs**:
  - In classical set theory, Kuratowski's pair $\{\{A\}, \{A, B\}\}$ breaks down on proper classes because $\{A\} = \emptyset$ whenever $A$ is a proper class.
  - In View 1, every class $A$ is tagged via $\mathrm{mark}(A, n) = \{\{0, n\}\} \cup \{\{\{\{\{a\}\}\}, n\} \mid a \in A\}$ (entry 3.57 `def_class_lists`), and the **Dunaev Ordered Pair** is
    $$(A, B) = \mathrm{mark}(A, 1) \cup \mathrm{mark}(B, 2) \quad (\text{entry 3.81 `def_dunaev_ordered_pair` } \texttt{def_dunaev_ordered_pair})$$
    It is injective on **all** classes $A, B$, sets or proper classes (`thm_dunaev_opair_injective` in `program/types/universe_definitions.ML`, from entries 3.82 `thm_dunaev_first_projection` and 3.83 `thm_dunaev_second_projection`).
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
| **Indexed Type Family** $x : A \vdash B(x)\;\mathrm{Type}$ | A family $B$ (3.33 `def_family`) with index domain $\mathrm{Dom}(B)$ and fibre $B(x)$ (3.27 `def_value_at_arg`). | 3.39 `thm_family_evaluation` |
| **Dependent Sum Type** $\Sigma(x : A), B(x)$ | $\Sigma(B) = \{s \mid \exists a\,\exists b\,(s = (a, b) \land a \in \mathrm{Dom}(B) \land b \in B(a))\}$ | 3.40 `thm_sigma_model` |
| **Dependent Product Type** $\Pi(x : A), B(x)$ | Set functions $f$ with $\mathrm{Dom}(f) = \mathrm{Dom}(B)$ and $\mathrm{FamIn}(f, B, \mathrm{Dom}(B))$ | `def_dependent_product`, `thm_dependent_product_characterization` |
| **Natural Numbers Type** $\mathbb{N}$ | $\omega$, the least inductive class (3.60 `def_inductive_class`, 3.61 `def_omega`) | 3.64 `thm_omega_inductive`, 3.70 `thm_omega_cardinal` |
| **Cumulative Hierarchy** $V_\alpha$ | Transfinite recursion (3.103 `def_transfinite_recursion_graph`) with the von Neumann step (3.104 `def_von_neumann_step_generator`) | 3.106 `thm_transfinite_recursion_equation`, 3.108 `thm_von_neumann_hierarchy_by_transfinite_recursion` |
| **Universes** $\mathcal{U}$ | 3.73 `def_class_universe` and `def_universe` | 3.93 `thm_universe_inter_on_is_limit_ordinal`, 3.96 `thm_universe_eq_von_neumann_stage_inter_on` |

Entry 3.96 `thm_universe_eq_von_neumann_stage_inter_on` (proved in `MKTD1-system`) states, under its displayed hypotheses on the von Neumann stage and rank graphs, that a class-universe $U$ closed under unions equals the stage $V_{U \cap \mathrm{On}}$. The exact statement is on its index page.

---

## 5. View 4: The Propositions-as-Types View (`MKTD3-system` / `MKTD3-theory`, classical)

In **View 4**, checked by the MKTD3 kernel (`program/dependent_typechecker.ML` and `program/dependent_eval.ML`); `.nbg` programs are elaborated into kernel terms by the untrusted front end `program/nbg_compiler.ML` (FACTBOOK §1):
- **Formulas Are Types (`Fm : Type`) and Proofs Are $\lambda$-Terms (`p : A`)**:
  - Instead of a sequent $\Gamma \vdash \varphi$ separated from its derivation tree, a theorem is a typing judgement $\Gamma \vdash p : A$.
  - Universal quantification $\forall(x : A)\varphi(x)$ and material implication $\varphi \longrightarrow \psi$ are unified as the dependent product $\Pi(x : A), B(x)$ (with non-dependent special case $A \to B$), introduced by $\lambda$-abstraction `Lam(x, A, body)` and eliminated by application `App(f, a)`.
  - Conjunction $\varphi \land \psi$ is the non-dependent sum $A \times B$ (a special case of $\Sigma$). The existential $\exists(x : A)\varphi(x)$ is the impredicative proposition $\Pi C{:}\mathrm{Prop}.\,(\Pi x{:}A.\,\varphi(x) \to C) \to C$ (`DependentEval.existsP`); $\Sigma$ is used for data (FACTBOOK §1).
  - False formulas are uninhabited types isomorphic to the empty type $\mathbb{0}$ (`Void` / `Bot`).
- **How View 4 Connects to Views 1 and 3 (`program/variant_bridge.ML`)**:
  - `program/variant_bridge.ML` translates statements between `MKTD1-system` and `MKTD3-system` and checks that they correspond; it does not transfer proofs (FACTBOOK §1).
  - Separately, the MKTD1 index contains set-theoretic models of $\Sigma$ and $\Pi$: entries `def_dependent_sum` (`thm_sigma_model`) and `def_dependent_product` (`thm_dependent_product_characterization`) (proved in `MKTD1-system`).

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
- Expressions can be named inside the theory by the coding symbol $\mathrm{Enc}(o)$ (`CpEnc`), a reflective symbol (stratum above 0, FACTBOOK §6) excluded from $\mathrm{Fm}_0$. The index has no axioms about coding yet (no round-trip law $\mathrm{Dec}(\mathrm{Enc}(u)) = u$).
- The operator $\mathrm{SubstVar}(t, x, v)$ (`#def_reduced_var_subst`) is the class conditional
  $$\mathrm{SubstVar}(t, x, v) = \mathrm{IF}\; v = x \;\mathrm{THEN}\; t \;\mathrm{ELSE}\; v \;\mathrm{FI}$$
  on arbitrary classes, with its hit, miss, self and diagonal laws proved in the kernel (`#thm_reduced_var_subst_laws`). It is intended as the atomic case of substitution applied to *codes* of variables; that link (through $\mathrm{Enc}$) is not formalised, so $\mathrm{SubstVar}$ is not itself syntactic substitution (FACTBOOK §4: substitution acts on expressions, not on classes).
- The theories $\mathcal{T}, \mathcal{F}, \mathcal{E}, \mathcal{W} : \mathrm{Theory}$ and the derivability relation $(\mathcal{W}, \Gamma \vdash \varphi)$ (`TpHolds`) are objects of reasoning. Löb's theorem (`#thm_loeb`) and Gödel's second incompleteness theorem (`#thm_second_incompleteness`) are *stated* and postulated, not derived (FACTBOOK §3). The distinction of strata (object-level formulas `Fm₀` versus reflective formulas; all of them have metalevel 1, FACTBOOK §6) keeps them away from comprehension and definitions.
