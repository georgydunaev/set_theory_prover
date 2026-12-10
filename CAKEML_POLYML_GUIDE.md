# Dual CakeML & Poly/ML Compatibility Guide (`set_theory_prover`)

> **Architectural Standard**: All foundational logic, AST structures, proof checkers, and compilers in `set_theory_prover/` must be written in the portable Standard ML subset that compiles without error under both **CakeML** and **Poly/ML**.

---

## 1. Targeted Compiler Versions

| Compiler | Verified Version | Role | Key Constraints |
|:---|:---|:---|:---|
| **Poly/ML** | **v5.7.1** (installed) / **v5.8+** | Interactive REPL, developer workflow, rapid proof evaluation, and native HTML manual generation | High performance, full Basis Library, handles pragmas via session runners. |
| **CakeML** | **v2000+** (CakeML 2.1+) | End-to-end verified machine-code bootstrapping and formal proof certification | Pure functional SML'97 subset, monolithic source compilation, strict ASCII source encoding. |

---

## 2. The Shared SML'97 Dialect Rules

To ensure 100% cross-compilation between CakeML and Poly/ML, adhere to the following invariants:

### Rule 1: Zero Raw Non-ASCII Literal Bytes in Source Files
- Poly/ML 5.7.1 and CakeML both enforce strict 7-bit ASCII source encoding for string and character literals.
- **FORBIDDEN**: Direct UTF-8 byte literals in string constants (e.g. `val check = "✓";` or `val in_sym = "∈";` will fail with unprintable character errors).
- **REQUIRED**:
  - Write ASCII decimal escapes (e.g. `"\226\136\136"`) only in `program/libs/unicodedefs.ML`, which names
    every glyph (`g_element_of`, `g_for_all`, `g_esc`, ...). Every other file joins names into its strings:
    glyph names, or role names from `program/libs/notation.ML` (`s_in`, `s_derives`, ...). Checked by
    `tests/test_unicode_in_source.py` (quick gate).
  - Use standard HTML entities (`&isin;`, `&forall;`, `&exist;`, `&mdash;`, `&#8866;`) for web presentation.

### Rule 2: Isolation of Compiler-Specific Pragmas
- **FORBIDDEN** in library modules: `PolyML.use`, `PolyML.print_depth`, `PolyML.Compiler.*`, `PolyML.NameSpace.*`.
- **REQUIRED**:
  - Keep compiler-specific directives exclusively in outer session wrappers (`interactive.ML`, `botharness.py`).
  - Kernel and library code must consist solely of standard SML'97 declarations (`datatype`, `type`, `val`, `fun`, `structure`, `signature`, `functor`, `exception`).

### Rule 3: Monolithic Source Unfolding for CakeML (`generated/export/obelisk_unfolded.ML`)
- CakeML compilers process self-contained source units without relying on filesystem-dependent `use` directives.
- `program/site/export_certificates_and_bundles.ML` concatenates the modules of `ordered_unfolded_modules` into the site's `generated/export/obelisk_unfolded.ML`; the regeneration run (`tools/regen_site_detached.sh`) runs it.
- Both CakeML and Poly/ML compile the bundle without external dependencies.

### Rule 4: Disciplined Basis Library Subset
- Restrict standard library calls to the pure, verified CakeML subset:
  - `Int`: arithmetic, comparison, `toString`.
  - `String`: `concat`, `concatWith`, `explode`, `implode`, `sub`, `size`, `isPrefix`.
  - `List`: `map`, `filter`, `foldl`, `foldr`, `exists`, `all`, `rev`, `length`, `@`.
  - `Option`: `isSome`, `valOf`, `getOpt`, `map`.
  - `TextIO`: `openOut`, `output`, `closeOut`, `stdOut`, `stdErr` (for I/O modules only; kernel remains purely functional).
- Avoid compiler-specific Basis extensions or unchecked imperative pointer equality (`=`).

### Rule 5: Pure Functional Invariance
- The core kernel (`Truth.Expression`, `Checker`, `NBGCompiler`) must evaluate purely functionally without global mutable state or unchecked reference cycles.
- Proof checking is a deterministic function: `val verify : Theory * ProofTerm -> Thm option`.

---

## 3. The Dual Interpretation Standard & Epistemic Rule

When analyzing formulas, side-conditions, and types, never rely on superficial notation. Consult `program/types/typetheory.ML`. Distinguish clearly between the two foundational interpretations:

### Interpretation 1: Meaning IN MODEL INSIDE NBG (Semantic Universe)
- **Mathematical Universe**: Represents truth in a model $\mathcal{M} = (V, \mathcal{C}, \in)$ of Morse-Kelley (MK) or Von Neumann-Bernays-Gödel (NBG) set theory.
- **Domain of Discourse**: All entities in the domain of discourse are classes ($X, Y \subseteq V$). Sets are those classes that belong to another class: $\mathrm{isSet}(X) \iff \exists Y.\, X \in Y \iff X \in V$.
- **Quantification**:
  - Class quantification: $\forall X$, $\exists X$ (or $\forall X \subseteq V$).
  - Set quantification: $\forall (x \in V)$, $\exists (x \in V)$ (or $\forall x.\, \mathrm{isSet}(x) \implies \dots$).
- **Strict Avoidance of Category Errors**:
  - There is NO class of all classes (Russell's paradox). Writing $X \in \mathsf{Class}$ is mathematically ill-formed.
  - Theories $\mathcal{W}$ and contexts $\Gamma$ are metatheoretic deduction structures ($\mathcal{T} \vdash \phi$), NEVER elements of a set. Writing $\mathcal{W} \in \mathsf{Theory}$ or $\Gamma \in \mathsf{Ctx}$ is strictly forbidden.
  - Variables are object-language syntactic symbols, not sets in the universe: writing $x \in \mathsf{Variable}$ is forbidden.

### Interpretation 2: CHECKABLE OR EXECUTABLE CODE IN CakeML and PolyML (Metalanguage SML'97 AST)
- **Metalanguage Types**: In SML, types classify abstract syntax trees (ASTs) manipulated by the proof assistant kernel.
- **The "Off-by-One" Level Rule**:
  - It is impossible for Standard ML to have a type of all classes, or a type of all sets (they are too large).
  - In `typetheory.ML` (lines 470–486, 1020–1035, 2900–2960):
    - `Class_Base_0.type t = Nonstored.t` (uninhabited / nonstored).
    - `Theory_t = Nonstored.t` (not possible to implement as a stored object).
    - What SML stores are **expressions**: `Class_Expre` (constructed via `Class_p`), `Fm_Expre`, `Theory_Expre`, `Ctx`.
  - Thus, an SML typing judgment $t : \mathsf{Class\_Expre}$ classifies a syntactic term representing a class expression, NOT a class itself.
- **Decidable Side Conditions as Executable SML Code**:
  - If a side condition is decidable (e.g., "$x$ not free in $\phi$", "variable $v_1 \ne v_2$", "term $t$ free for $x$ in $\phi$"), it is implemented as a **computable, testable boolean function** in SML:
    - `Truth.Expression.isFree : Variable_t * Truth_Expre -> bool`
    - `Truth.Expression.isFreeFor : Large_Term_Expre * Variable_t * Truth_Expre -> bool`
    - `Variable.eq : Variable_t * Variable_t -> bool`
    - `DependentIfTypeCheck : ... -> bool`
  - These conditions are easily tested by executing CakeML or Poly/ML directly.

### 3. Web Presentation: Pure ML-Driven Formula Generation & 100% Clickable Tokens
- HTML shows formulas beautifully, and **all information about a formula** (regardless of whether it is displayed in Unicode, LaTeX, or any other format) **must be provided directly by the Standard ML scripts** (`program/site/MKTD1_html_generator.ML`, `program/site/MKTD3_html_generator.ML`, `program/newchecker.ML`).
- **No CSS/UI Logic Hacks**: Never use CSS or JavaScript toggles to hide or swap `:` vs `∈` (such as `.mode-membership` / `.mode-typing`). Typed binders always use `(x:Class)` / `(A:Prop)` with `:`, and bounded quantifiers use `∀(x ∈ Y)` / `∃(x ∈ Y)` as syntactic sugar for `∀(x:Class), (x ∈ Y) → ...` and `∃(x:Class), (x ∈ Y) ∧ ...`.
- **100% Token Clickability**: Every variable, constant, Greek metavariable (`𝛂`, `𝛃`, `𝛄`, `𝛗`, `𝛙`, `𝛘`, `Γ`), binder symbol (`∀`, `∃`, `∃!`, `!`, `ι`, `τ`, `ε`, `κ`, `λ`, `Π`, `Σ`), operator, and parenthesis/delimiter (`⟦`, `⟧`, `⦃`, `⦄`, `‹`, `›`, `⦇`, `⦈`, `⟨`, `⟩`, `{`, `}`, `|`, `(`, `)`, `[`, `]`, `:`, `,`, `.`, `!`, `/`, `=`) is algorithmically hyperlinked by the ML generators in both Unicode and LaTeX views.

---

## 4. Verification & Audit

Run the automated compatibility suite before pushing:
```bash
# 1. Verify PolyML foundations and native HTML generator
cd /botworkspace/set_theory_prover/program && /botworkspace/installed/poly -q --use newchecker.ML </dev/null
cd /botworkspace/set_theory_prover/program && /botworkspace/installed/poly -q --use MKTD1_html_generator.ML </dev/null

# 2. Export the monolithic bundle for CakeML
cd /botworkspace/set_theory_prover/program && poly -q --maxheap 3300 --use export_certificates_and_bundles.ML </dev/null

# 3. Run CakeML & PolyML cross-compatibility unit tests
python3 -m unittest discover -s /botworkspace/set_theory_prover/tests -p "test_cakeml_compatibility.py"
```

---

## 5. Automated SML Test Execution Guidelines (Avoiding Interactive Mode Hangs)

> [!IMPORTANT]
> **Poly/ML Interactive Mode Warning**: When running test scripts directly via `poly -q --use ...`, Poly/ML remains in an interactive REPL waiting for stdin unless input is closed (`</dev/null`) or the process explicitly terminates. Unattended processes or background tasks can hang indefinitely waiting on interactive stdin.
>
> **Future Test Implementation Direction**:
> For future SML test suites, it is much easier and more reliable to compile tests using `polyc` into standalone executable binaries (e.g. `polyc -o tests/run_sml_tests tests/run_sml_tests.ML && ./tests/run_sml_tests`) that automatically terminate with appropriate exit codes (`OS.Process.success` / `OS.Process.failure`), rather than running via interactive `poly`.

