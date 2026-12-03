# Declaration of Principles: Mathematical Foundations, Kernel Architecture, and Naming Laws

> **Provenance & Scope**: Authoritative architectural declaration for `set_theory_prover` (`MKTD1-system` and `MKTD2-system`), `foundations`, and `obeliskproofassistant.github.io`. Formulated by synthesizing the formal SML kernel (`program/types/typetheory.ML`, `program/newchecker/`), Vereschagin & Shen's *Mathematical Logic and Set Theory*, and the recurring mathematical and engineering principles established across 164 operator directives.

---

## 0. The Supreme Meta-Principle: Principles Over Ad-Hoc Solutions

For this project, **creating and perfecting the declaration of principles takes strict priority over fast-and-bad ad-hoc implementations**—especially in the proof assistant kernel, the formal grammar, and the naming of constructors and entities.

1. **Why Ad-Hoc Hacks Fail in Formal Systems**:
   - An ad-hoc string replacement, untyped display hack, or conflated shortcut may appear to solve one surface symptom in 30 seconds, but it silently corrupts the ontological boundary between syntax and semantics, breaks downstream metatheory, and confuses future human and AI workers.
2. **What Makes a Principle Mathematically Good**:
   - **In mathematics, good principles are those that simplify things without oversimplifying—so they unify genuinely isomorphic concepts while decoupling concepts whose conflation makes the system contradictory or semantically incoherent.**
3. **Strict Non-Deletion Guarantee**:
   - Perfecting principles never means deleting meaningful work, proved theorems, definitions, or the 26 historical commented-out SML development blocks. Both `MKTD1-system` and `MKTD2-system` are preserved and refined side by side.

---

## Principle 1: Simplify Without Oversimplifying (The Non-Contradiction Boundary)

Mathematical beauty arises when one general concept replaces a dozen special cases—*up to the exact boundary where further collapsing produces a paradox*. Every major architectural boundary in `MKTD1-system` and `MKTD2-system` exists to prevent a specific classical paradox or metatheoretic contradiction:

| Where We Simplify (Sound Unification) | Where We Decouple (Preventing Oversimplification & Contradiction) | Mathematical & Kernel Reason |
| :--- | :--- | :--- |
| **Constants as 0-ary Functional / Predicate Symbols**: $\emptyset, V, \mathrm{On}, \omega$ are 0-ary functional symbols; $\top, \bot$ are 0-ary predicate symbols. | **Symbols vs. Expressions vs. Semantic Objects**: The symbol $\emptyset$ (`CpEmptySet`), the syntactic expression `CEmptySet : Class.Expression`, and the semantic class $\emptyset : \mathrm{Class}$ (`Nonstored.t`) remain distinct. | Allows uniform arity-indexed AST traversal while preserving the Off-by-One metalevel boundary (SML stores expressions, not semantic classes). |
| **Predicates on Classes = Conglomerates = Types (`Huge_Col`)**: A type of classes $T$ is simply a predicate $T : \mathrm{Class} \to \mathrm{Bool}$ (`LPredicate`). | **Sets (`x set`) vs. Proper Classes (`K proper`) vs. Conglomerates (`Huge_Col`)**: Class comprehension $\{x : \mathrm{Class} \mid \varphi(x)\}$ only admits set elements ($z \in \{x \mid \varphi(x)\} \iff \mathrm{Set}(z) \land \varphi(z)$). | Prevents **Russell's Paradox** ($R = \{x \mid x \notin x\}$ is a proper class, so $R \notin R$ without contradiction) while keeping default variable sort `Class`. |
| **Universal Ordered Pairing Across All Classes**: Dunaev Tagged Ordered Pairs $(A, B) = \mathrm{mark}(A, 1) \cup \mathrm{mark}(B, 2)$ (entry 3.76 `DefDunaevOrderedPair`). | **Dunaev Class Pairs `(A, B)` vs. Kuratowski Set Pairs `opairK(a, b)`**: Never use `{{A}, {A, B}}` on arbitrary classes. | Kuratowski pairing collapses to $(\emptyset, \emptyset)$ when $A$ or $B$ is a proper class ($A \notin V \implies \{A\} = \emptyset$). Dunaev pairing is injective on **all** classes (`thm_dunaev_opair_injective`). |
| **Uniform First-Order Sequent Calculus (`MKTD1-framework`)**: All inferences operate uniformly on sequents $\Gamma \vdash \varphi$. | **Metalevel `0` Object Formulas ($\mathrm{Fm}_0$) vs. Metalevel `+1` Reflection (`TpHolds`, `FFI`, `IFV`)**: Enforced by the kernel guard `is_object_level_fm0` on `PComprAx_prf` (`05_rules.ML`). | Prevents **Tarski's Undefinability Paradox** and diagonal liar classes $\{x \mid \neg(\mathcal{F}, [] \vdash \varphi(x))\}$. Only $\mathrm{Fm}_0$ formulas may form classes via comprehension. |
| **Internal Metatheory & Provability**: Reflecting syntax via Gödel-Dunaev coding (`Enc`, `Dec`, `SubstVar(t, x, v)`) inside the theory. | **Recursively Enumerable Object Theory $\mathcal{T}$ (`IpTau`) vs. Non-R.E. Theory of the Intended Model $\mathcal{F}$ (`IpFau`) vs. Elementary Metatheory $\mathcal{E}$ (`IpEau`)**: Never collapse $\mathcal{T}$ and $\mathcal{F}$. | By **Gödel's First & Second Incompleteness** and **Löb's Theorem** (`#ThmLoeb`, `#ThmSecondIncompleteness`), r.e. $\mathcal{T}$ cannot be negation-complete or prove $\mathrm{Con}(\mathcal{T})$; $\mathcal{F}$ is a non-r.e. semantic completion on $\mathrm{Fm}_0$. |
| **Completeness of the Full Theory $\mathcal{F}$**: Connecting truth and derivability in $\mathcal{F}$ for object-level $\mathrm{Fm}_0$. | **Semantic Completeness (`3.73`, $\varphi \implies (\mathcal{F}, [] \vdash \varphi)$) vs. Syntactic Negation-Completeness (`3.74`, $(\mathcal{F}, [] \vdash \varphi) \lor (\mathcal{F}, [] \vdash \neg\varphi)$)**. | Semantic completeness links object truth to $\mathcal{F}$-derivability; negation-completeness is a purely syntactic property of $\mathcal{F}$. |
| **Extensional Class Equality (`A = B`)**: Two classes are equal iff they have the same elements ($\forall Y(Y \in A \iff Y \in B)$). | **Unrestricted Right-Membership Equality ($\forall Y(Y \in A \iff Y \in B)$) vs. Set-Restricted Left-Membership Equality ($\forall A, B \in V.\, A = B \iff \forall Z(A \in Z \iff B \in Z)$)**. | Proper classes are never elements ($\neg(K \in Z)$), so unrestricted left-membership $\forall Z(A \in Z \iff B \in Z)$ would falsely equate all proper classes (`V = On`). |

---

## Principle 2: Five-Way Ontological & Metalevel Decoupling

Never confuse a mathematical object with its symbol, its AST constructor, its syntactic expression, or its reflected code. The kernel in `program/types/typetheory.ML` enforces a strict 5-stage ontological stratification:

1. **Level 0 — Semantic Mathematical Object (`Nonstored.t` in SML)**:
   - Examples: a semantic class $X \in \mathrm{Class}$, a truth value $b \in \mathrm{Bool}$, a conglomerate $T \in \mathrm{Huge\_Col}$.
   - **Invariant (Fact 1)**: Semantic objects do **not** exist inside SML memory (`type t = Nonstored.t` in `typetheory.ML`). A semantic `Class` has no syntactic structure and **cannot** be "free" or "bound".
2. **Stage 1a — Formal Symbol & Polytype Pattern Constructor (`Class_p`, `Truth_p`, `Stmt_p`, `Theory_p`)**:
   - Examples: the constant symbol $\emptyset$ (`CpEmptySet`), the unary operator symbol $\mathcal{P}$ (`CpPower`), the quantifier symbol $\forall$ (`TpFora`), the membership predicate symbol $\in$ (`TpIn`).
   - Represents the *specific grammatical symbol or head formation pattern* parameterized by child expression slots.
3. **Stage 1b — Head-Injected Half-Expression (`Class.Expre`, `Truth.Expre`, `Stmt.Expre`)**:
   - Constructed by injecting a pattern constructor via `HC`, `HP`, `HA`, `HI`, `HLO`, `HLT`:
     - `CHEmptySet = HC CpEmptySet : Class.Expre`
     - `CHPower K = HC (CpPower K) : Class.Expre`
     - `HPImpl (phi, psi) = HP (TpImpl (phi, psi)) : Truth.Expre`
   - **Why `.Expre` Exists**: A `.Expre` value is guaranteed to have a concrete symbol head—it cannot be a bare variable (`EVar`), an explicit `let`-substitution (`ELet`), an `if`-conditional (`EIf`), or an evaluation node (`EEval`).
4. **Stage 1c — Full Level-1 Syntactic Expression (`Class.Expression`, `Truth.Expression = Fm`, `Stmt.Expression = Stmt`)**:
   - Constructed by applying the `MAKE` functor (`typetheory.ML:800–835`) over `.Expre` via `EInject` (`CEInject` / `EInject`):
     - `CEmptySet_Class_Expression : Class.Expression`
     - `CPower_Class_Class_Expression : Class.Expression -> Class.Expression`
     - `FImpl_Truth_Truth_Truth_Expression : Truth.Expression * Truth.Expression -> Truth.Expression`
   - Adds syntactic variables (`EVar`), capture-avoiding `let`-substitution (`ELet` / `ESubst`), conditionals (`EIf`), and valuation (`EEval`). Under an environment valuation $\mu$, a `Class.Expression` evaluates to a semantic `Class`, and a `Truth.Expression` (`Fm`) evaluates to a semantic `Bool`.
5. **Stage 2 — Reflected Level-2 Syntactic Term (`Large.Term.Expression` / `HLT` / `Class.Expression.Expression`)**:
   - Constructed by reifying/quoting a Level-1 expression (`HQuote` / `HLT`, `<Stem>Term` / `<Stem>_Expression`).
   - **Invariant (Fact 6)**: Metatheoretic variable-inspection operators (`FV`, `IFV`, `FFI`, `NFV`) operate on reflected syntactic expressions (`A.Expression` / `Large.Term.Expression`), never on semantic classes (`Class`).

---

## Principle 3: Deterministic SML AST Constructor Naming Formula

To eliminate ad-hoc or inconsistent constructor aliases across `typetheory.ML`, `01_core_ast.ML`, `02_globvars.ML`, and `05_rules.ML`, every AST constructor follows a deterministic, type-reflective naming formula across the four syntactic stages:

### 1. Stage 1a: Polytype Pattern Constructors (`<SortPrefix>p<Stem>`)
- `Cp<Stem>` in `datatype Class_p`:
  - Nullary: `CpEmptySet`, `CpUnivClass`, `CpOrdinals`, `CpOmega`, `CpVStageGraph`, `CpSetRankGraph`, `CpZero`, `CpOne`, `CpTwo`
  - Unary: `CpPower`, `CpUnion`, `CpInter`, `CpDom`, `CpSingleton`, `CpCard`, `CpPr1`, `CpPr2`, `CpTransfiniteRec`, `CpVonNeumannStepG`
  - Binary: `CpBinUnion`, `CpBinInter`, `CpUPair`, `CpOPair`, `CpOPairKuratowski`, `CpMark`, `CpValOf`, `CpImage`, `CpRestrict`
  - Ternary: `CpCond`, `CpSubstVar`
  - Binders (`Fm_TyBound_t`): `CpKappa`, `CpEps`; defined class binders `CpBinder` (ι is `CpBinder "Description"`)
  - Family Models: `CpSigma`, `CpPi`
- `Tp<Stem>` in `datatype Truth_p`:
  - Nullary: `TpTop`, `TpBot`
  - Unary Connective: `TpNeg`
  - Binary Connectives: `TpImpl`, `TpIff`, `TpAnd`, `TpOr`
  - Class Predicates: `TpIn`, `TpEq`, `TpSub`, `TpIsSet`, `TpIsProper`, `TpTransitive`, `TpOrdinal`, `TpInductive`, `TpIsSingleton`, `TpSetValued`, `TpConcentrated`, `TpFlatProper`, `TpFamily`, `TpClassFunc`, `TpInjective`, `TpFunction`, `TpSemiSingleton`, `TpSemiSub`, `TpCardLeq`, `TpCardLt`, `TpCardinal`, `TpHereditary`, `TpPowerful`, `TpPairful`, `TpTight`, `TpUniverse`, `TpNatModel`, `TpLimitOrd`, `TpIndexedUnionClosed`, `TpVStageLaws`, `TpSetRankLaws`, `TpTransfiniteApprox`
  - Quantifier Binders (`Fm_TyBound_t`): `TpFora`, `TpExis`; defined formula binders `TpBinder` (`AtMostOne`, `ExistsUnique`)
  - Metatheoretic / Hygiene: `TpHolds`, `TpFFI`, `TpIFV`, `TpCtxIFV`, `TpNFV`
- Other Base Sorts:
  - `ApStmt` in `Stmt_p`; `IpTau`, `IpFau`, `IpEau`, `IpQau` in `Theory_p`; `OpConstructor` in `Large_O_p`; `U<Sort>` in `UCol`; `P<RuleName>_prf` in `Prf_p`.

### 2. Stage 1b: Head-Injected `.Expre` Constructors (`CH<Stem>` and `HP<Stem>`)
- Every `Cp<Stem>` induces `CH<Stem> = HC o Cp<Stem>` producing `Class.Expre` (`01_core_ast.ML`).
- Every `Tp<Stem>` induces `HP<Stem> = HP o Tp<Stem>` producing `Truth.Expre` (`02_globvars.ML`).

### 3. Stage 1c: Full Level-1 `.Expression` Constructors (`C<Stem>` / `F<Stem>` and Type-Postfixed Canonical Names)
- **Short Canonical Alias**:
  - `C<Stem> = CEInject o CH<Stem>` producing `Class.Expression` (`01_core_ast.ML`).
  - `EP<Stem> = EInject o HP<Stem>` and `F<Stem> = Fm_id o EP<Stem>` producing `Truth.Expression` / `Fm` (`02_globvars.ML`).
- **Explicit Type-Reflective Canonical Constructor**:
  - Formula: `<SortPrefix><Stem>[_<ArgType1>_..._<ArgTypeN>]_<ResultSort>_Expression`
  - Examples for `Class.Expression`:
    - `CEmptySet_Class_Expression : Class.Expression`
    - `CPower_Class_Class_Expression : Class.Expression -> Class.Expression`
    - `CBinUnion_Class_Class_Class_Expression : Class.Expression * Class.Expression -> Class.Expression`
    - `CCond_Truth_Class_Class_Class_Expression : Truth.Expression * Class.Expression * Class.Expression -> Class.Expression`
    - `CKappa_FmLBound_Class_Expression : Fm_LBound_t -> Class.Expression`
  - Examples for `Truth.Expression`:
    - `FTop_Truth_Expression : Truth.Expression`
    - `FNeg_Truth_Truth_Expression : Truth.Expression -> Truth.Expression`
    - `FImpl_Truth_Truth_Truth_Expression : Truth.Expression * Truth.Expression -> Truth.Expression`
    - `FIn_Class_Class_Truth_Expression : Class.Expression * Class.Expression -> Truth.Expression`
    - `FIsSet_Class_Truth_Expression : Class.Expression -> Truth.Expression`
    - `FFora_FmTyBound_Truth_Expression : Fm_TyBound_t -> Truth.Expression`

### 4. Stage 2: Reflected Level-2 Term Constructors (`<Stem>Term` / `<Stem>_Expression`)
- Examples: `ImplTerm`, `NegTerm`, `AndTerm`, `OrTerm`, `IffTerm`, `ForaTerm`, `ExisTerm`, `VFm`, `VClass_Expr`.

---

## Principle 4: Higher-Order Binders, Variable Positions, and 3-Argument Hygiene

1. **Three Pairwise-Disjoint Variable Positions (`VarPosition` in `ai_playground/symbol_ontology.ML`)**:
   - **Binder (`VarPos_Binder`)**: The variable slot $x$ inside $\forall(x:A)$, $\exists(x:A)$, $\{x:\mathrm{Class}\mid\dots\}$, $\iota(x:\mathrm{Class})$, $\tau(x:\mathrm{Class})$, $\lambda(x:A)$, or $\mathrm{let}\;x = t\;\mathrm{in}\dots$. A binder is **not** a variable occurrence—it is the wiring hub (`TyBound_id (TyVariable_id (x, A), body)` / `LBound_id (LVariable_id x, body)`) that introduces the scope.
   - **Bound Variable Occurrence (`VarPos_Occurrence BoundVarOccurrence`)**: An expression leaf `EVar x` inside the scope of a matching binder $x$. Bound occurrences together with their binder admit capture-avoiding $\alpha$-renaming (`alpha_eq_fm`), but cannot be instantiated independently.
   - **Free Variable Occurrence (`VarPos_Occurrence FreeVarOccurrence`)**: An expression leaf `EVar x` not captured by any enclosing binder. Free occurrences are subject to substitution (`subst_var_fm`) and universal generalization.
2. **Isabelle/HOL4 Higher-Order Binder Architecture (`Fm_TyBound_t` and `Fm_LBound_t`)**:
   - Just as Isabelle/Pure represents $\forall x.\,\varphi(x)$ by applying a constant `All :: ('a => prop) => prop` to an abstraction $\lambda x.\,\varphi(x)$, our kernel in `typetheory.ML` represents every binder in two steps:
     1. Build the bound abstraction node `Fm_TyBound_id (TyBound_id (TyVariable_id (x, A), phi)) : Fm_TyBound_t` (or `Fm_LBound_id (LBound_id (LVariable_id x, phi)) : Fm_LBound_t`).
     2. Apply the binder constructor `FFora_FmTyBound_Truth_Expression : Fm_TyBound_t -> Truth.Expression` (or `CKappa_FmLBound_Class_Expression : Fm_LBound_t -> Class.Expression`).
3. **Mandatory 3-Argument Substitution & Hygiene**:
   - All substitution and hygiene operations explicitly name all three roles (`{ with_what = t, instead_of = x, where_in = phi }`):
     - Metatheoretic side condition: `Fm.FFI(t, x, φ)` ("term $t$ is free for variable $x$ in formula $\varphi$").
     - Its class-level counterpart on codes of variables: `SubstVar(t, x, v)` = IF v = x THEN t ELSE v FI (`#DefReducedVarSubst`; the link to syntax through `Enc` is not formalised).

---

## Principle 5: Judgements vs. Object Formulas & The Four-Arrow Disambiguation Law

1. **Syntactic Typing Judgements Are Not Propositional Formulas**:
   - Never write a fake propositional sequent like $\top \longrightarrow (\emptyset : \mathrm{Class.Expression})$ to express that $\emptyset$ is a well-formed class expression.
   - A **Formation Rule (`Form*`)** is a metatheoretic AST typing judgement at Metalevel `+1` / `+2`, stating that applying a typed SML constructor (`CEmptySet_Class_Expression :: Class.Expression`, `CPower_Class_Class_Expression :: Class.Expression ⟹ Class.Expression`) to well-typed sub-expressions yields a well-typed AST node whose display projection (`dStr`) is the object notation (`↦ 𝒫(K)`).
2. **Strict Four-Arrow Disambiguation**:
   - **`—→` (`-->`, `\longrightarrow`)**: Object-level material implication connective (`TpImpl` / `FImpl_Truth_Truth_Truth_Expression`) between two formulas in `Fm`.
   - **`→` (`->`, `\rightarrow`)**: Function-space type constructor (`TArrow` / `Pi`) in `MKTD2-system`.
   - **`⟹` (`==>`, `{\color{#c084fc}{\Longrightarrow}}`)**: Meta-level genuine functional constructor / higher-order operator arrow in SML AST signatures (`Class.Expression ⟹ Class.Expression`, `Fm_TyBound_t ⟹ Truth.Expression`), accompanied by `::` (`∷`, meta-level typing) and `↦` (`|->`, display projection).
   - **Relational Set-Function Notation `f : A → B`**: In `MKTD1-theory`, a set-function $f$ is a class of Dunaev ordered pairs (`(f function)`), **not** a meta-level SML function. Writing $f : A \to B$ in set-theoretic prose is strictly a relational shorthand for the conjunction `(f function) ∧ (Dom(f) = A) ∧ (f[A] ⊆ B)`.
