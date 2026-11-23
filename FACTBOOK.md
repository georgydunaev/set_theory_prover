# OBELISK AUTHORITATIVE FACT BOOK (`FACTBOOK.md`)

> **AUTHORITATIVE FACT BOOK & MANDATORY QUESTION-ESCALATION POLICY**
> 1. **This Fact Book (`FACTBOOK.md`) is the authoritative registry of core system and mathematical facts. All facts carry descriptive semantic names (`Fact [<SemanticName>]`) rather than bare numbers. Agents may update `FACTBOOK.md` when reasonable to reflect explicit user directives, taxonomy alignments, and verified system evolution, without weakening or contradicting established facts.**
> 2. **Whenever any prompt, ticket, test, or instruction demands something that conflicts with any fact recorded in this Fact Book, the agent MUST STOP and escalate the conflict as a question to the user rather than silently implementing the contradicting change.**
> 3. **Implement changes only when certain they conform to this Fact Book.**

---

## Fact [SemanticObjectsNotFreeOrBound]: Semantic Objects (`Class`, `Bool`, `Type`) Cannot Be Free or Bound
- A **`Class`** (or `Bool`, or `Type`) is a semantic / model-theoretic object, **not** a syntactic variable or expression.
- Therefore, **a `Class` cannot be free or bound**.
- Expressions such as `"Bound or free Class / Variable x"`, `"Bound Class x"`, or `"Free Class x"` are category errors and must **never** appear in documentation, tooltips, or symbol pages.
- Only **variables** (waiting to be substituted or bound within syntactic expressions) have free, bound, or binder occurrences.

---

## Fact [VariableSortDistinction]: Strict Distinction Between Variable Sorts
There is a strict, non-interchangeable distinction between:
1. **`variable`** (`Variable` / `Name`): A syntactic identifier / variable-name token itself.
2. **`class`** (`Class`): A semantic collection in the domain of discourse (default type `Class`, predicated by conglomerates).
3. **`class variable`** (`x : Class`): A variable ranging over semantic classes (bound by `∀(x:Class)`, `{x | φ}`, etc., or occurring free/bound inside a formula or class expression).
4. **`variable-name variable` / `variable variable`** (`v : Variable` / `x : Name`): A metavariable in the `+1` meta-theory ranging over syntactic variable names (e.g., `x` in `FFI(t, x, 𝛗)` or `NFV(X, x, 𝛃)`).
5. **`class expression variable` / `class variable variable`** (`t : Class.Expression` / `k : Class.Expression`): A metavariable ranging over syntactic class expressions (`Class.Expression`).
6. **`formula variable`** (`𝛂, 𝛃, 𝛄, 𝛗, 𝛙, 𝛘 : Fm`): A metavariable ranging over syntactic formulas (`Fm = Bool.Expression`).
7. **`type variable`** (`A, B, X : Type`): A metavariable ranging over conglomerate types (`Type = Prop = (Class → Bool)`).
8. **`context variable`** (`Γ, G : Ctx`): A metavariable ranging over typing/hypothesis contexts (`Ctx`).

---

## Fact [BindersNotVariableOccurrences]: Binders of Variables vs. Occurrences of Variables (Bound vs. Free)
1. **A Binder of a Variable Is NOT an Occurrence of That Variable**:
   - The variable written at a binding site itself — e.g., the single `x` in `#DefEmptySet` `(∅ = {x | ⊥})`, or `x` immediately after `∀`, `∃`, `!`, `∃!`, `ι`, `τ`, `ε`, `{`, `λ`, `Π`, `Σ`, or `let` before `|`, `:`, `.`, or `=` — is **a binder of the variable, NOT an occurrence of the variable** (even though it visually looks like a bound variable).
   - Only uses of a variable inside an expression or formula are **occurrences** (either a **bound occurrence** governed by an enclosing binder, or a **free occurrence**).
   - Moreover, a binder works in the opposite way to a free occurrence: whereas changing a free variable alters what open parameter the expression refers to, accurately α-renaming a binder together with all bound occurrences in its scope to another fresh variable (respecting capture-avoidance / `FFI` / `NFV`) **preserves the exact meaning of the formula or expression**.
2. **Visual appearance of binders**: Binders must visually look like bound variables (rendered in the bound-variable color, light yellow `BOUND_OBJ_VAR_COLOR` / `ansi-light-yellow`).
3. **Hover tooltip of binders**: When the cursor hovers over a binder, the tooltip text (`title="..."`) must be identical to that of a bound variable of the same sort, with the string `" (binder)"` concatenated to the end:
   - Binder of class variable `x` (as in `#DefEmptySet` `(∅ = {x | ⊥})`): `"Bound class variable x (binder)"`
   - Bound occurrence of class variable `x` inside the scope: `"Bound class variable x"`
   - Free occurrence of class variable `x`: `"Free class variable x"`

---

## Fact [FormulaVsSideConditionMetalevel]: Metalevels of Formulas (`0`) vs. Side Conditions (`1`) and Yellow Metalevel Badges
1. **Different Metalevels**: A formula has a different metalevel than its side condition (and typing judgements):
   - The **formula** itself lives in the **"`+0` prefixes meta-" theory** (metalevel **`0`**).
   - Its **side condition** (and typing/hygiene judgements such as `FFI(...)`, `NFV(...)`, `(t : X)`, `(x : Variable)`) lives in the **"`+1` prefix meta-" theory** (metalevel **`1`**).
2. **Yellow Metalevel Number Badge**: Every printed formula (and every printed side condition / judgement) must have a small yellow metalevel number (`0` for the formula in `+0` theory, `1` for its side condition in `+1` theory) displayed next to it as a visual hint of its metalevel.

---

## Fact [ProofTermVsSchemeOfTypes]: `"Proof Term"` on Personal Pages vs. Obelisk `"Scheme of Types"` on List Pages
1. **`Proof Term` row (Personal Pages Only)**: In `MKTD1-system` (`newchecker.ML` / `html_generator.ML`), proof terms and `Prf_p` / kernel AST constructor signatures (`PA1_prf (Γ, A, B)`, composite `PMP_prf (...)`, etc.) are displayed in the `"Proof Term"` row on individual standalone personal pages (`generated/proofs/<Name>.html`), and are omitted from list pages (`generated/manual.html`, `generated/variant1.html`, where neither `"Proof Term"` nor `"SML Kernel AST"` rows are rendered).
   - Specifically, `PA1_prf .. PA13_prf` are constructors of `Prf_p` in `program/types/typetheory.ML` and `program/newchecker.ML`; in SML, applying `PA1_prf` to its arguments constructs a value of type `Prf`.
2. **`Scheme of Types` rows**: The explicitly typed formula `(⟦[𝛂@Fm.Expression]⟧—→(⟦[𝛃@Fm.Expression]⟧—→⟦[𝛂@Fm.Expression]⟧))` is a **"Scheme of Types"** of the Obelisk programming language being created, which can be proven/inhabited by that constant (in Obelisk, `A1` with arguments creates a polymorphic object of that type scheme). It is displayed in its own dedicated `"Scheme of Types"` rows (Unicode, LaTeX, ANSII), never conflated with the SML proof constructor.

---

## Fact [DedicatedPersonalSymbolPages]: Dedicated Personal Symbol Pages per Symbol
- Different symbols must have **different personal symbol pages** (`generated/symbols/*.html`), with only two exceptions:
  1. **Dual symbols**, such as paired parentheses, brackets, and multi-token delimiters (`( )`, `[ ]`, `{ | }`, `‹ ›`, `⟦ ⟧`, `⦃ ⦄`, `⦇ ⦈`, `⟨ ⟩`, `let .. in`, `IF .. THEN .. ELSE .. FI`).
  2. **Alphabet letters used as variables** (grouped under `symbols/variables.html` for Latin variables and `symbols/formula-metavariables.html` for Greek formula metavariables).
- All other distinct symbols, constants, sorts, binders, and predicates (such as `FV`, `FFI`, `NFV`, `Fresh`, `Variable`, `Expression`, `Name`, `Bool`, `Prop`, `Prf`, `Term` (`Term.Expression`, formerly `LCEWIP`), `[]`, `,`, `.`, `/`, `Model`, `0`, `1`, `2`, `3`, `𝘛`, `𝘍`, `𝘌`, `𝘘`, `𝘞`, `values`, `τ`, `ε`, `=`, `≡`) must each have their own distinct symbol page.

---

## Fact [PureSMLGeneration]: Pure SML Generation (`generated/` vs. `frozen/`)
- All HTML, LaTeX, Unicode, and symbol pages in `obeliskproofassistant.github.io/generated/` must be generated exclusively by running the Standard ML scripts in `set_theory_prover/program/` (`html_generator.ML`, `symbol_pages.ML`, `nbg_html_generator.ML`, `export_theory_db.ML`).
- Never hand-edit or Python-post-process files in `generated/`, and never use CSS/JS toggles to fake or swap formula tokens.

---

## Fact [TypeQualifiedHygienePredicates]: Type-Qualified `FV`, `FFI`, and Binary `IFV` (`Fm.IFV(x, 𝛙)`, `Ctx.IFV(v, Γ)`, `Fm.FFI`)
1. **Type-Qualified `FV` (`Fm.FV`, `Ctx.FV`, `ClassTerm.FV`)**: Instead of bare `"FV"`, free-variable operators are qualified by the syntactic sort of their argument: `Fm.FV` when the argument is a formula (`Fm`), `Ctx.FV` when the argument is a context (`Ctx`), `ClassTerm.FV` when the argument is a class term (`Class.Expression`), etc.
2. **Type-Qualified `FFI` (`Fm.FFI`, `ClassTerm.FFI`, `Ctx.FFI`)**: Similarly, `FFI` is qualified by the syntactic sort of its **3rd (last) argument** (the target expression into which substitution takes place): when the 3rd argument out of its three arguments is a formula, it is `Fm.FFI((t:X.Expression), x, 𝛗)`.
3. **Binary `IFV` (`Fm.IFV(x, 𝛙)`, `Ctx.IFV(v, Γ)`) Instead of `x ∈ Fm.FV(𝛙)`**: Rather than using set-membership `x ∈ Fm.FV(𝛙)` or `Enc(⦃v⦄) ∈ Ctx.FV(Γ)`, use the 2-argument syntactic predicate `Fm.IFV(v, 𝛙)` and `Ctx.IFV(v, Γ)` (`TpIFV` / `TpCtxIFV`), while keeping the previous `CpFV` / `CpCtxFV` algorithms commented out (never deleted) in the ML source.

---

## Fact [UniversalClassIsUniverse]: Theorem `#ThmUniversalClassIsUniverse` ("The class of all sets is a universe")
- Entry `#ThmUniversalClassIsUniverse` (`#label-the-class-of-all-sets-is-a-universe`, formula `(V universe)`) is a **Theorem** (`YThm`) formally proven in `program/types/universe_definitions.ML` (loaded into `foundations.ML`) (`v_universe_thm_proof : unit -> Thm`, verified at load time by both `Thm.checkPipeline` and `Thm.slow_check`) from `#DefGrothendieckUniverse` and the axioms/definitions for `ω ∈ V`, `V transitive`, `V Hereditary`, `V Powerful`, `V Tight`, and `V Pairful`.
- Its backup axiom form (`PVUniverseAx_prf` / `VUniverseAx` / `v_universe_axm_backup_entry`) is also retained in the kernel just in case.

---

## Fact [OpaqueConservativeDefinitionStore]: Safe Opaque Definition Store (HOL4-Inspired) & Universe Separation
1. **Conservative Definition Store (`KERNEL_DEFINITIONS`)**: Definitions are registered via opaque structure `KernelDefinitions :> KERNEL_DEFINITIONS` in `program/newchecker/06_definitions.ML`, which safely validates side conditions (no unbound RHS variables, no circularity, parameter matching) and emits theorems `(DefName params ⊢ lhs ⇔ rhs)`. In `Prf_p`, this is represented uniformly by `| PKernelDef_prf of string * 'LVariable list` (while preserving previous `P*Def_prf` constructors commented out).
2. **Universe Definitions Separation**: All universe-related definitions (1-level deep from `DefGrothendieckUniverse` and `ThmUniversalClassIsUniverse`) are separated into `program/types/universe_definitions.ML` and `program/hol_universe_definitions.ML`, safely registered via the opaque definition store, with previous inline definitions preserved commented out in `program/types/foundations.ML`.

---

## Fact [ArchiveImmutabilityVsRefreshablePDFs]: Immutability of Historical Archives/Binaries vs. Refreshable Site Manuscript PDFs
- **Historical Archives and Compiled Binaries**: Never edit, patch, overwrite, truncate, or mutate historical archives, reference books (`set_theory_prover/books/Vereschagin_*.pdf`), `frozen/*.pdf` snapshots, or compiled binary tarballs in `/botworkspace/archive/`.
- **Refreshable LaTeX & SML-Generated Site PDFs**: Active LaTeX-compiled manuscript PDFs and SML-generated PDFs hosted on the sites (such as `obeliskproofassistant.github.io/foundations.pdf` compiled from `/hostramdisk/foundations/main.tex` and `generated/output.pdf` generated by `set_theory_prover`) **must be kept fresh and recompiled from source** when upstream LaTeX or SML sources evolve.

---

## Fact [NoArrowsAndLaconicLinkNames]: No Arrows in Names, Titles, or Links & Laconic Link Names
- Never add directional arrows (`→`, `←`, `↓`, `↑`, `&rarr;`, `&larr;`, `&darr;`, `&uarr;`) to names, titles, buttons, or links; it causes visual clutter and confusion.
- Never embed entity definitions inside link names (e.g. use clean identifiers `MKTD1` and `MKTD2`, never `Variant 1 (MKTD1: 1st-Order Kernel)`).

---

## Fact [NoEmojisRule]: Absolute Prohibition of Emojis (With Explicit `.dev.md` Cross-Site Link Exception)
- **Never use emojis anywhere unless asked specifically by the user or explicitly exempted in an adjacent `<file>.dev.md` companion file.**
- Do not use emojis in UI buttons, navigation bars, headers, links, badges, documentation, or assistant responses.
- **Explicit Preserved Exception (`‼️` on Cross-Site Links)**: The red double exclamation mark symbol (`‼️`, U+203C) near the cross-site links from `obeliskproofassistant.github.io/about.html` to `georgydunaev.github.io` and from `georgydunaev.github.io/aboutme.html` to `obeliskproofassistant.github.io` is explicitly preserved by user mandate and documented in `about.html.dev.md` and `aboutme.html.dev.md`.
- **Clarification**: Mathematical and logical symbols in the syntax, terms, formulas, and expressions (e.g. `∀`, `∃`, `∈`, `⊆`, `∪`, `∩`, `λ`, `Π`, `Σ`, `⊢`, `⇒`, `∧`, `∨`, `¬`, `⊥`, `⊤`, `↔`, `★`, `⟦`, `⟧`, `⟨`, `⟩`, `[`, `]`, `(`, `)`, etc.) are formal mathematical syntax, NOT emojis, and must never be altered, removed, or confused with emojis.

---

## Fact [DualNatureOfMKTD1AndMKTD2]: Dual Nature of MKTD1 and MKTD2 (Assistant Variants & Distinct Foundational Theories)
- **`MKTD1` and `MKTD2` are not only two proof assistant variants, but two same-named theories that are fundamentally different in their nature**:
  - Across all three levels (logical frameworks, proof assistant systems/provers, and theories), ONLY the explicit `MKTD1` and `MKTD2` nomenclature is used:
    1. **Logical Frameworks**: `MKTD1-framework`, `MKTD2-framework`
    2. **Proof Assistant Versions / Systems / Provers**: `MKTD1-prover` / `MKTD1-system`, `MKTD2-prover` / `MKTD2-system`
    3. **Theories**: `MKTD1-theory`, `MKTD2-theory`
  - Informal or vague terms like `"first_order"` are strictly prohibited.
  1. **`MKTD1` (Theory 1 / System 1 / Framework 1)**: The **MKTD1 Axiomatic Sequent Calculus Theory** of Morse-Kelley + Tarski + Dunaev.
     - Primitive judgment: classical sequent derivability `Γ ⊢ φ` (`Stmt = Ctx ⊢ Fm`).
     - Distinct stratified sorts: `Class.Expression` (terms), `Truth.Expression` (formulas), `Stmt.Expression` (sequents), and `Prf` (derivations).
     - Classical deductive model of provability; theorems are sequents accompanied by explicit derivation trees.
     - Implemented in `program/newchecker/` (`all.ML`) and `program/types/foundations.ML`.
  2. **`MKTD2` (Theory 2 / System 2 / Framework 2)**: The **Constructive Dependent Type Theory / Formulas-as-Types Theory** of Morse-Kelley + Tarski + Dunaev.
     - Primitive judgment: typing / program inhabitation `p : A`.
     - Intensional Martin-Löf / Curry-Howard foundation: formulas *are* types (`Fm : Type`), proofs *are* constructive λ-terms, connectives/quantifiers are type formers ($\Pi, \Sigma, \times, +$).
     - Provability incorporates computational normalization and definitional conversion ($\beta\eta$-equivalence).
     - Implemented in `program/nbg_compiler.ML`, `program/dependent_eval.ML`, and `program/verified_theorems.ML`.
- Both theories share the common domain of Morse-Kelley class theory with Tarski universes and Dunaev pairs (`MKTD`), interconnected by the bidirectional translator `program/variant_bridge.ML`.

---

## Fact [UniverseEqualsVKappa]: Canonical Cumulative Hierarchy Characterization of Grothendieck-Tarski Universes (`U = V_{U ∩ On}`)
- In `MKTD1-system` (`program/types/universe_definitions.ML` Section 11, 45 machine-verified theorems, and catalog entries `DefLimitOrdinal`..`ThmUniverseEqVonNeumannStageInterOn` in `program/types/entries.ML`) and in `foundations/150_ordinals.tex` (`thm:universeEqVKappa`), every Grothendieck-Tarski universe `U` equals the von Neumann cumulative stage `V_{U ∩ On}`:
  1. **Definitions**: `DefLimitOrdinal`, `DefIndexedUnionClosed`, `DefVonNeumannStageLaws`, `DefVonNeumannStageGraph`, `DefSetRankLaws`, and `DefSetRankGraph`, all registered via the opaque `KernelDefinitions :> KERNEL_DEFINITIONS` store.
  2. **Theorems**:
     - `#ThmUniverseInterOnIsOrdinal`: `(U universe) ⊢ ((U ∩ On) ∈ On)`
     - `#ThmUniverseUnionClosedFromIndexedUnion`: `((U trans) ∧ (U indexedUnionClosed)) ⊢ (U tight)`
     - `#ThmUniverseInterOnIsLimitOrdinal`: `(U universe) ⊢ ((U ∩ On) limitOrdinal)`
     - `#ThmVonNeumannStageSubUniverse`: `(U universe) ⊢ (V_{U ∩ On} ⊆ U)`
     - `#ThmUniverseSubVonNeumannStage`: `(U universe) ⊢ (U ⊆ V_{U ∩ On})`
     - `#ThmUniverseEqVonNeumannStageInterOn`: `(U universe) ⊢ (U = V_{U ∩ On})`

---

## Fact [DecoupledCompletenessAndClassEquality]: Decoupled Semantic Completeness vs. Syntactic Negation-Completeness & Decoupled Class Equality + Dunaev Kleene Star (`foundations/060_axioms.tex`)
1. **Decoupled Completeness Axioms for the Full Theory `𝘍`**:
   - `#AxmSoundnessOfFullTheory` (`PSound_prf`): `(∀(𝛗:Fm)((𝘍, [] ⊢ 𝛗) ⟹ eval_M(𝛗)))` (postulated at the metalevel due to Tarski undefinability and Löb's theorem).
   - `#AxmSemanticCompletenessOfFullTheory` (`POmnisSem_prf`): `(∀(𝛗:Fm)(eval_M(𝛗) ⟹ (𝘍, [] ⊢ 𝛗)))` (semantic adequacy / model-theoretic omniscience relative to `M`).
   - `#AxmNegationCompletenessOfFullTheory` (`POmnisNeg_prf`): `(∀(𝛗:Fm)(¬(𝘍, [] ⊢ ¬𝛗) ⟹ (𝘍, [] ⊢ 𝛗)))` (syntactic negation-completeness / Lindenbaum maximality).
2. **Decoupled Class Equality & Dunaev Kleene Star (`foundations/060_axioms.tex`)**:
   - Unrestricted extensional class equality uses elements on the right of `∈`: `∀A, ∀B, ((A = B) ⟺ (∀Y, Y ∈ A ⟺ Y ∈ B))`.
   - Leibniz membership-profile equality on the left of `∈` is restricted to sets (`A, B ∈ V`): `∀A ∈ V, ∀B ∈ V, ((A = B) ⟺ (∀Y, A ∈ Y ⟺ B ∈ Y))`.
   - Iterated right-nested Dunaev `n`-tuples with empty-set termination tag enjoy strict length disjointness (`X^{×_D m} ∩ X^{×_D k} = ∅` for `0 ≤ m < k`, `thm:dunaev_kleene_star_disjointness`), so the Kleene star `X* = ⋃_{n ∈ ω} X^{×_D n}` is formed by direct union without extra length tags.

---

## Fact [TransfiniteRecursionOnOrdinals]: NBG / MKTD Transfinite Recursion on `On` and Application to the Von Neumann Cumulative Hierarchy `V_α`
- **Preservation of `EpsIndAx`**: `EpsIndAx` in `program/newchecker/05_rules.ML` (`EpsIndAx_Stmt_Expression (K:Class.Expression) = Stmt_Expression Fau (Ctx_EQuote (XCtx [])) (Fm_EQuote (Impl (Sub (Power K) K) (Sub Sets K)))`) MUST be kept exactly as written. Transfinite $\in$-induction proofs instantiate `EpsIndAx K` directly (`(𝒫(K) ⊆ K) ⟹ (V ⊆ K)`).
- In `MKTD1-system` (`program/types/universe_definitions.ML` Section 12, 22 machine-verified theorems and 4 conservative `PKernelDef_prf` definitions, catalog entries `DefDomainRestriction`..`ThmVonNeumannHierarchyByTransfiniteRecursion` in `program/types/entries.ML`), in `MKTD2-system` (`program/verified_theorems.ML` records `226`–`232` and `program/variant_bridge.ML`), and in `foundations/150_ordinals.tex` (`thm:nbgTransfiniteRecursionOn`), the global NBG Transfinite Recursion Theorem on `On` and its specialization to `V_α` are formalized as follows:
  1. **Conservative Definitions**:
     - `#DefDomainRestriction` (`Restrict`, `symbols/restrict-op.html`): `Restrict(F, A) = { z : Class | (z ∈ F) ∧ (pr1(z) ∈ A) }`
     - `#DefTransfiniteApproximation` (`TransfiniteApprox`, `symbols/transfinite-approx-pred.html`): `TransfiniteApprox(G, g) ⟺ (g function) ∧ (Dom(g) ∈ On) ∧ ∀(B:Class)∀(X:Class)(((B ∈ Dom(g)) ∧ (X = Restrict(g, B))) ⟹ (g(B) = G(X)))`
     - `#DefTransfiniteRecursionGraph` (`TransfiniteRec`, `symbols/transfinite-rec-op.html`): `TransfiniteRec(G) = ⋃ { g : Class | TransfiniteApprox(G, g) }`
     - `#DefVonNeumannStepGenerator` (`VonNeumannStepG`, `symbols/von-neumann-step-g-op.html`): `VonNeumannStepG(f) = ⋃ { Y : Class | ∃(B:Class)((B ∈ Dom(f)) ∧ (Y = 𝒫(f(B)))) }`
  2. **Machine-Checked 4-Step Proof & Application**:
     - `#ThmTransfiniteApproxCoherence` (Step 1 — Coherence via `EpsIndAx`): Proved by transfinite $\in$-induction (`EpsIndAx`) on $K_1 = \{ B : \mathrm{Class} \mid B \in \mathrm{Dom}(g) \cap \mathrm{Dom}(h) \to g(B) = h(B) \}$ using transitivity of $\mathrm{Dom}(g) \cap \mathrm{Dom}(h)$ (`thm_bininter_transitive`) and extensional restriction equality (`thm_restrict_eq_from_below`), concluding $\mathrm{Restrict}(g, A) = \mathrm{Restrict}(h, A)$ and $g(A) = G(\mathrm{Restrict}(g, A)) = h(A)$ for all $A \in \mathrm{Dom}(g) \cap \mathrm{Dom}(h)$.
     - `#ThmTransfiniteRecursionEquation` (Steps 2 & 3 — Approximation Sethood, Union Inclusion & Global Equation): Every `G`-approximation `g` satisfies `(g set) ∧ (g ⊆ TransfiniteRec(G))` (justifying predicative comprehension of `𝒜(G) = { g | TransfiniteApprox(G, g) }` in NBG), and `F(A) = G(Restrict(F, A))` holds for all `A ∈ On`.
     - `#ThmTransfiniteRecursionUniqueness` (Step 4 — Uniqueness via `EpsIndAx`): Proved by transfinite $\in$-induction (`EpsIndAx`) on $K_4 = \{ B : \mathrm{Class} \mid B \in \mathrm{On} \to F(B) = H(B) \}$ using transitivity of $\mathrm{On}$ (`thm_on_is_transitive`) and `thm_restrict_eq_from_below`, concluding $\mathrm{Restrict}(F, A) = \mathrm{Restrict}(H, A)$ and $F(A) = H(A)$ for all $A \in \mathrm{On}$.
     - `#ThmVonNeumannHierarchyByTransfiniteRecursion` (Application to `V_α` via `thm_power_cong`): `VonNeumannStepG(f) = ∅` when `Dom(f) = ∅` (yielding `V_0 = ∅`), and unfolding `DefVonNeumannStepGenerator` via powerclass congruence (`thm_power_cong`) proves `VonNeumannStepG(f) = ⋃ { Y : Class | ∃(B:Class)((B ∈ A) ∧ (Y = 𝒫(V_B))) }` and `V_A = ⋃ { Y : Class | ∃(B:Class)((B ∈ A) ∧ (Y = 𝒫(V_B))) }`.

---

## Fact [ReducedObjectLevelSubstitution]: Internalizing Metatheory into `MKTD1-theory` & Dependent Family Bridges in `MKTD2-system`
- **Reduced 3-Argument Object-Level Substitution (`#DefReducedVarSubst`, `#ThmReducedVarSubstLaws`)**:
  - Every substitution operator takes 3 explicit arguments: (1) *what is being substituted* (`t`), (2) *instead of what* (`x`), and (3) *where* (`v`).
  - In `MKTD1-theory` (`program/types/universe_definitions.ML` Section 13), `SubstVar(t, x, v) = { u : Class | ((v = x ∧ u ∈ t) ∨ (¬(v = x) ∧ u ∈ v)) }` is conservatively defined via `DefReducedVarSubst` (`PKernelDef_prf`), and its hit, miss, self-substitution idempotence (`SubstVar(x, x, v) = v`), and diagonal evaluation (`SubstVar(a, x, x) = a`) laws are machine-checked in `thm_reduced_var_subst_laws`, `thm_reduced_var_subst_idempotent_self`, and `thm_reduced_var_subst_chain_same_var` (mirrored in `MKTD2-system` as `thm_233`, `thm_235`, `thm_236`).
- **Dependent Sum & Product Family Class Model Bridges (`thm_231`, `thm_232` in `program/verified_theorems.ML`, `thm_3_39_pi_predicate_model` in `program/types/universe_definitions.ML`)**:
  - In `MKTD2-system`, dependent sum types ($\Sigma$) and dependent product types ($\Pi$) correspond to the set-theoretic family models `#DefSigmaModel` (`Sigma(B)`) and `#DefPiPredicateModel` (`PiModel(B)`) defined in `foundations`, allowing `MKTD2-system` proof objects to be constructed directly from class-membership proofs (`OPair(x, y) ∈ Sigma(B)` and `f ∈ PiModel(B)`).

- **Fact 15 [DeclarationOfPrinciplesAndConstructorNaming] (Declaration of Principles, Four-Stage SML AST Constructor Naming Formula, and Four-Arrow Disambiguation)**:
  - **Principles Over Ad-Hoc Hacks**: Creating and perfecting the formal Declaration of Principles (`set_theory_prover/docs/DECLARATION_OF_PRINCIPLES.md`) takes priority over ad-hoc workarounds. Good mathematical principles simplify via sound unification while decoupling concepts whose conflation causes contradiction (`Fm_0` vs. Metalevel `+1` `TpHolds` for Tarski's liar paradox; `Class` vs. `Huge_Col` for Russell's paradox; Dunaev pairs `(A, B)` vs. Kuratowski set pairs `opairK(a, b)`; r.e. $\mathcal{T}$ vs. non-r.e. Henkin completion $\mathcal{F}$; semantic completeness `3.73` vs. syntactic negation-completeness `3.74`; unrestricted right-extensional class equality vs. set-restricted left-membership equality).
  - **Deterministic Four-Stage SML AST Constructor Naming Formula**:
    1. *Stage 1a (Polytype Pattern)*: `Cp<Stem>` in `Class_p`, `Tp<Stem>` in `Truth_p`, `ApStmt` in `Stmt_p`, `Ip<Stem>` in `Theory_p`.
    2. *Stage 1b (Head-Injected Half-Expression)*: `CH<Stem> = HC o Cp<Stem> : Class.Expre` (`01_core_ast.ML`) and `HP<Stem> = HP o Tp<Stem> : Truth.Expre` (`02_globvars.ML`).
    3. *Stage 1c (Full Level-1 Expression)*: `C<Stem> = CEInject o CH<Stem>` and canonical type-postfixed `C<Stem>[_<ArgTypes>]_Class_Expression : Class.Expression`; `EP<Stem> = EInject o HP<Stem>`, `F<Stem> = Fm_id o EP<Stem>`, and canonical type-postfixed `F<Stem>[_<ArgTypes>]_Truth_Expression : Truth.Expression`.
    4. *Stage 2 (Reflected Level-2 Term)*: `<Stem>Term` / `HQuote` / `HLT` in `Large.Term.Expression` / `Fm.Expression`.
  - **Four-Arrow Disambiguation**: (1) `—→` (`-->`, `\longrightarrow`, object formula implication `TpImpl`), (2) `→` (`->`, `\rightarrow`, `MKTD2-system` function type `TArrow`), (3) `⟹` (`==>`, meta-level functional AST constructor arrow in formation rules, used with meta-typing `∷` / `::` and display projection `↦` / `|->`), and (4) relational set-function shorthand `f : A → B` meaning `(f function) ∧ (Dom(f) = A) ∧ (f[A] ⊆ B)`.

- **Fact 16 [MathematicalPointsOfViewAndInternalModels] (The Seven Mathematical Points of View Modeled Inside the System)**:
  - As documented in `set_theory_prover/docs/MATHEMATICAL_POINTS_OF_VIEW.md` and `obeliskproofassistant.github.io/points_of_view.html`, seven distinct views on "what has what type" co-exist and model one another within our system:
    1. *View 1 (Pure Class Ontology, `MKTD1-theory`)*: Every object is a `Class`; sets are elements of classes (`x set ⟺ x ∈ V`); pairs are Dunaev tagged classes `(A, B)`.
    2. *View 2 (Conglomerates-as-Types, `Huge_Col`)*: A type of classes is a predicate $T : \mathrm{Class} \to \mathrm{Bool}$ (`LPredicate`), with default `TClass = λX.⊤`.
    3. *View 3 (Internalized Set-Theoretic Dependent Type Models)*: Dependent sums `Sigma(B)` (`#DefSigmaModel`), dependent products `PiModel(B)` (`#DefPiPredicateModel`), natural numbers `ω` (`#DefFiniteOrdinalsOmega`), cumulative hierarchy stages $V_\alpha$ via `TransfiniteRec(G)` (`#DefTransfiniteRecursionOperator`), and Grothendieck-Tarski universes satisfying $U = V_{U \cap \mathrm{On}}$ (`#ThmUniverseEqVonNeumannStageInterOn`).
    4. *View 4 (Curry-Howard Propositions-as-Types, `MKTD2-theory`)*: Formulas are types (`Fm : Type`) and proofs are $\lambda$-terms (`p : A`), bridged to View 1 and View 3 via `program/variant_bridge.ML`.
    5. *View 5 (SML Metalanguage Functorial Tower, `typetheory.ML`)*: Semantic `Class` is `Nonstored.t`; SML stores `.Expre` $\hookrightarrow$ `.Expression` $\hookrightarrow$ `.Expression.Expression` via the `MAKE` functor.
    6. *View 6 (Wire-and-Box Combinatorial Syntax, Vereschagin & Shen `WireBoxSchema`)*: Bound variables erased to canonical de Bruijn wires in `ai_playground/symbol_ontology.ML`.
    7. *View 7 (Internalized Metatheory & Self-Reflection)*: Gödel coding (`Enc`, `Dec`), object-level variable substitution `SubstVar(t, x, v)` (`#DefReducedVarSubst`), and internal derivability proving `#ThmLoeb` and `#ThmSecondIncompleteness`.

