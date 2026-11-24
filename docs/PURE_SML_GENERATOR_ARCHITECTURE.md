# Obelisk Pure SML Formula Generator Architecture and Frozen-to-Generated Migration Blueprint

**Repository**: `/botworkspace/set_theory_prover`  
**Target Output Directory**: `/botworkspace/obeliskproofassistant.github.io/generated/`  
**Legacy Archive Directory**: `/botworkspace/obeliskproofassistant.github.io/frozen/`  
**Governing Directives**: User Directive #6 (Generated File Provenance Header), User Directive #15 & #19 (Strict `MKTD1` / `MKTD2` Taxonomy), User Directive #16 (Dual CakeML & Poly/ML SML'97 Compatibility), User Directive #17 (Strict ML-Only Formula Generation & `generated/` vs `frozen/` Policy), and `/botworkspace/FACTBOOK.md` (Facts 7, 11, 14).

---

## 1. Architectural Mandate (User Directive #17)

1. **Strict ML-Only Formula & Database Emission**:
   - No AI process or script outside Standard ML (`.ML`) may directly author, mutate, or post-process LaTeX, Unicode, or ANSII formula strings, or edit any file inside `obeliskproofassistant.github.io/generated/`.
   - All mathematical formulas, entity records (`Axiom`, `Inference Rule`, `Definition`, `Theorem`, `Statement`), JSON databases, personal symbol reference pages, proof certificates, and monolithic kernel bundles are generated directly by executing `.ML` programs in `/botworkspace/set_theory_prover/program/`.
2. **Separation of Concerns**:
   - *Cosmetic / Organisational Shell*: The top-level portal shell outside `generated/` in `obeliskproofassistant.github.io` handles navigation and layout.
   - *Formula & Entity Database Content*: Governed 100% by `.ML` generators (`program/html_generator.ML`, `program/symbol_pages.ML`, `program/nbg_html_generator.ML`, `program/export_theory_db.ML`, `program/export_certificates_and_bundles.ML`, `program/nbg_dedukti_exporter.ML`, `program/export_dedukti.ML`).
3. **Zero CSS/JS Token Mutation Hacks**:
   - All information about a formula — whether displayed in Unicode, LaTeX, or colorless ANSII — is emitted directly by the SML AST printers and SML lexical linkifiers.
   - CSS and JavaScript are never used to swap, hide, or rewrite typing colons (`:`) into membership symbols (`∈`), nor to synthesize token links at runtime in the browser.
4. **Strict `MKTD1` / `MKTD2` Nomenclature**:
   - Across all three levels, only the canonical taxonomy is permitted:
     * **Logical Frameworks**: `MKTD1-framework`, `MKTD2-framework`
     * **Proof Assistant Systems / Provers**: `MKTD1-system` (`MKTD1-prover`), `MKTD2-system` (`MKTD2-prover`)
     * **Theories**: `MKTD1-theory`, `MKTD2-theory`
5. **Default Type `Class` & Unspecified Metatheory $\mathcal{E}$**:
   - Every class comprehension `{x | φ(x)}` (canonical binder `κ`) binds variables of the default type `Class` (`x : Class`), never altering comprehension to `Set`.
   - The unspecified elementary metatheory $\mathcal{E}$ ranges over $\mathcal{E} \in \{\mathrm{I}\Sigma_1, \mathrm{PA}, \mathcal{T}, \mathrm{NBG}, \mathrm{MK}\}$.

---

## 2. The Pure `.ML` Generator Pipeline & Provenance Headers (User Directive #6)

### 2.1 Pipeline Stages and Entrypoints

The complete SML generation pipeline in `/botworkspace/set_theory_prover/program/` consists of four coordinated batch stages executed via Poly/ML (`poly -q --use <script.ML>`) and portable SML'97 modules:

| Stage | Primary `.ML` Script | Upstream Kernel / Library `.ML` Dependencies | Emitted Artifacts in `obeliskproofassistant.github.io/generated/` |
| :--- | :--- | :--- | :--- |
| **Stage 1: `MKTD1-system` Sequent Calculus & Typed AST Catalog** | `program/html_generator.ML` (inlining `program/symbol_pages.ML`) | `program/newchecker.ML`, `program/types/typetheory.ML`, `program/types/foundations.ML`, `program/types/entries.ML`, `program/newchecker/00_preamble.ML` .. `11_meta_and_main.ML` | `index.html`, `manual.html`, `manual_top.html`, `manual_the_rest.html`, `output.html`, `output.txt`, `notation.txt`, `variant1.html`, `proofs.html`, `dependent_types.html`, `metatheory.html`, `symbols.html`, `changelog.html`, `glossary.html`, `theory_db.json`, `data/theory_db_raw.json`, `sections/sec-1.html`..`sec-5.html`, `proofs/<EntryName>.html`, `proofs/item-<X.YY>.html`, `proofs/index.html`, `symbols/<slug>.html`, `symbols/index.html` (plus local mirrors `../books/output.txt`, `../data/theory_db_raw.json`, `../dist/obelisk_catalog.html`) |
| **Stage 2: `MKTD2-system` Formulas-as-Types Library Catalog** | `program/nbg_html_generator.ML` | `program/dependent_syntax.ML`, `program/dependent_eval.ML`, `program/dependent_typechecker.ML`, `program/verified_theorems.ML` | `variant2.html`, `nbg_library.html`, `nbg_library.json`, `data/nbg_library.json` |
| **Stage 3: Unified Theory Database Orchestrator** | `program/export_theory_db.ML` | Invokes `html_generator.ML` + `nbg_html_generator.ML` and runs build-time completeness/freshness reconciliation audits | Synchronizes both `data/theory_db_raw.json` (`MKTD1-system`) and `data/nbg_library.json` (`MKTD2-system`) in a single deterministic pass |
| **Stage 4: Proof Certificates & Monolithic Exporter (`CertificateExporter` in `certificate_exporter.ML`)** | `program/certificate_exporter.ML` & `program/export_certificates_and_bundles.ML` | `program/certificate_exporter.ML` (`structure CertificateExporter :> CERTIFICATE_EXPORTER`), `program/nbg_dedukti_exporter.ML`, `program/export_dedukti.ML`, `program/peano_inductive_recursion.ML`, `program/nbg_compiler.ML`, `program/verified_theorems.ML`, `program/variant_bridge.ML`, and 42 ordered SML'97 kernel modules | `certificates/nbg_propositions_as_types.lp`, `certificates/recursion_theorem_zf.cert.json`, `export/ObeliskTheorems.lean`, `export/obelisk_unfolded.ML`, `README.md` |

### 2.2 Build-Time AST Consistency Verification in `html_generator.ML`

Before emitting any HTML or JSON file, `html_generator.ML` executes `verify_kernel_entries_consistency ()` across `all_kernel_entries_and_asts`:
- Extracts the display formula (`with_show_types false`), the typing judgements list (`extract_rule_judgements_and_side` / `extract_fm_free_judgements`), the propositional side condition, and the explicit typed SML Kernel AST (`with_show_types true`, `[term@Type]` annotations) from the **exact same** kernel function in `foundations.ML` / `entries.ML`.
- Strips `[term@Type]` redcover brackets via `strip_redcover_sq` and verifies 1-to-1 character identity (`stripped_ast = c_formula`), halting compilation with `Fail` if any display formula and typed AST ever diverge.
- Verifies that every entry name consists strictly of plain English ASCII letters (`Char.isAlpha`).

### 2.3 User Directive #6 Provenance Headers Across All Formats

Every generated file emits an explicit machine- and human-readable provenance header at byte 0 stating:
1. That the file is auto-generated and must never be edited by AI or hand.
2. The exact upstream `.ML` source file(s).
3. The exact `.ML` generator script.
4. The exact shell command required to regenerate the artifact.

**HTML Provenance Header (`html_generator.ML` lines 2548-2554 & `nbg_html_generator.ML` lines 990-997)**:
```html
<!-- AUTO-GENERATED FILE -- DO NOT EDIT DIRECTLY BY AI OR HAND.
     Source files: set_theory_prover/program/newchecker.ML,
                   set_theory_prover/program/types/typetheory.ML,
                   set_theory_prover/program/types/foundations.ML,
                   set_theory_prover/program/types/entries.ML
     Generator:    set_theory_prover/program/html_generator.ML
     Regenerate:   cd /botworkspace/set_theory_prover/program && poly -q --use html_generator.ML
-->
```

**JSON Provenance Fields (`theory_db.json`, `nbg_library.json`, `recursion_theorem_zf.cert.json`)**:
```json
{
  "_provenance": "AUTO-GENERATED by set_theory_prover/program/html_generator.ML from newchecker.ML. DO NOT EDIT BY AI OR HAND.",
  "generator": "set_theory_prover/program/html_generator.ML",
  "source": "set_theory_prover/program/newchecker.ML"
}
```

**Dedukti / Lambdapi (`.lp`), Lean 4 (`.lean`), Plain-Text (`.txt`), and SML (`.ML`) Provenance Headers**:
- `certificates/nbg_propositions_as_types.lp`: `// AUTO-GENERATED FILE — DO NOT EDIT BY HAND (User Directives #6 & #17).`
- `export/ObeliskTheorems.lean`: `-- AUTO-GENERATED FILE — DO NOT EDIT BY HAND (User Directives #6 & #17).`
- `export/obelisk_unfolded.ML`: `(** * AUTO-GENERATED FILE -- DO NOT EDIT BY HAND (User Directives #6 & #17). ... *)`
- `output.txt` & `notation.txt`: `# AUTO-GENERATED FILE -- DO NOT EDIT DIRECTLY BY AI OR HAND.`

---

## 3. 100% Clickable Formula Token Architecture (Unicode, LaTeX, and ANSII)

Every formula token in both `MKTD1-system` (`html_generator.ML`) and `MKTD2-system` (`nbg_html_generator.ML`) is made clickable **algorithmically inside Standard ML** via three parallel SML lexical-and-contextual scanners:
1. **Unicode HTML Scanner**: `linkify_unicode_html_base : string -> string -> string`
2. **LaTeX MathJax Scanner**: `to_latex_linked_base : string -> string -> string`
3. **Colorless ANSII Scanner**: `linkify_ansii_html_base : string -> string -> string`

### 3.1 Token Categories and Canonical Link Resolution

All tokens resolve via `resolve_sym_href base_href href` to their dedicated personal symbol page (`generated/symbols/<slug>.html`) or canonical entry anchor (`generated/manual.html#<EntryName>`):

1. **Variables & Bound/Free Contextual Sort Inference (`infer_variable_sort` & `compute_var_tooltip`)**:
   - **Object & Class Variables**: `A..Z`, `a..z`, `T_e` (`Tₑ`), `t_1` (`t₁`), `t_2` (`t₂`) link to `symbols/variables.html`.
   - **Greek Formula Metavariables**: `𝛂` (`\boldsymbol{\alpha}`), `𝛃` (`\boldsymbol{\beta}`), `𝛄` (`\boldsymbol{\gamma}`), `𝛗` (`\boldsymbol{\varphi}`), `𝛙` (`\boldsymbol{\psi}`), `𝛘` (`\boldsymbol{\chi}`) and context variable `Γ` (`\Gamma`) link to `symbols/formula-metavariables.html`.
   - **Theory Variables & Constants**: `𝒯` (`symbols/theory-tau.html`), `ℱ` (`symbols/theory-fau.html`), `ℰ` (`symbols/theory-eau.html`), `𝒬` (`symbols/theory-qau.html`), `𝒲` (`symbols/theory-wau.html`).
   - **Dynamic Tooltip & Binder-Head Tracking**: `compute_var_tooltip` inspects the surrounding formula text (`plain`), the active ANSI color span stack (`span_stack`), and the `in_binder_head` state machine flag to classify every variable occurrence into its exact sort (`"formula variable"`, `"variable-name variable"`, `"class expression variable"`, `"type variable"`, `"type-family variable"`, `"branch term variable"`, `"term expression variable"`, `"context variable"`, `"theory variable"`, `"boolean variable"`, or `"class variable"`), prefixing `"Bound "` or `"Free "` and appending `" (binder)"` on binding occurrences.

2. **All 11 Variable-Binding Operators (Binders)**:
   - Recognised by `is_binder_operator_pat` across Unicode, LaTeX, and ANSII:
     * Universal quantifier `∀` / `\forall` / `forall` (`symbols/forall-binder.html`, `TpFora`)
     * Existential quantifier `∃` / `\exists` / `exists` (`symbols/exists-binder.html`, `TpExis`)
     * Unique existential quantifier `∃!` / `\exists!` / `exists!` (`symbols/exists-uniq-binder.html`, `TpExisUniq`)
     * At-most-one uniqueness binder `!` / `!` (`symbols/uniq-binder.html`, `TpUniq`)
     * Definite description binder `ι` / `\iota` / `iota` (`symbols/iota-binder.html`, `CpIota`)
     * Indefinite description / choice descriptor binder `τ` / `\tau` / `tau` (`symbols/tau-binder.html`, $\tau \equiv \tau^{\mathrm{Un}}$)
     * Hilbert epsilon choice binders `ε` and `ɛ` / `\varepsilon` / `eps` (`symbols/eps-binder.html`, `CpEps`, $\epsilon \equiv \tau^{\exists!}_{\emptyset}, \varepsilon \equiv \tau^{\emptyset}$)
     * Class comprehension binder `κ` / `\kappa` / `kappa` and mixfix `{ x | φ(x) }` (`symbols/class-comprehension.html`, `CpKappa`)
     * Lambda abstraction binder `λ` / `\lambda` / `fn` / `fun` (`symbols/lambda-binder.html`, `CpLam`)
     * Dependent product binder `Π` / `\Pi` / `Pi` (`symbols/pi-binder.html`, `CpPi`)
     * Dependent sum binder `Σ` / `\Sigma` / `Sigma` (`symbols/sigma-binder.html`, `CpSigma`)
     * Local substitution binder `let ... in` (`symbols/substitution-let.html` / `symbols/let-binder.html`, `ESubst` / `ELet`)

3. **Constants, Sorts, Predicates, and Reflection Operators (`word_symbols`)**:
   - Set/Class constants and operations: `V` / `𝒱` (`symbols/universal-class-const.html`), `∅` / `EmptySet` (`symbols/emptyset-const.html`), `On` (`symbols/on-const.html`), `ω` / `omega` (`symbols/omega-const.html`), `𝒫` / `Power` (`symbols/power-op.html`), `⋃` (`symbols/bigunion-op.html`), `⋂` (`symbols/biginter-op.html`), `∪` (`symbols/binunion-op.html`), `∩` (`symbols/bininter-op.html`), `Dom` (`symbols/dom-op.html`), `valOf` (`symbols/valof-op.html`), `mark` (`symbols/mark-op.html`), `pr1` (`symbols/pr1-op.html`), `pr2` (`symbols/pr2-op.html`), `0`, `1`, `2`, `3` (`symbols/numeral-0.html`..`numeral-3.html`).
   - Predicates & Universe properties: `set` / `Set` (`symbols/set-pred.html`), `proper` (`symbols/proper-pred.html`), `Tr` (`symbols/trans-pred.html`), `Ord` (`symbols/ord-pred.html`), `Ind` (`symbols/ind-pred.html`), `Card` (`symbols/card-pred.html`), `singleton` (`symbols/singleton-pred.html`), `semi-singleton` (`symbols/semi-singleton-pred.html`), `sss` (`symbols/sss-pred.html`), `set-valued` (`symbols/set-valued-pred.html`), `concentrated` (`symbols/concentrated-pred.html`), `flat` (`symbols/flat-pred.html`), `family` / `Family` (`symbols/family-pred.html`), `class-function` (`symbols/class-func-pred.html`), `injective` (`symbols/injective-pred.html`), `function` / `Func` (`symbols/func-pred.html`), `Hereditary` (`symbols/hereditary-pred.html`), `Powerful` (`symbols/powerful-pred.html`), `Pairful` (`symbols/pairful-pred.html`), `Tight` (`symbols/tight-pred.html`), `universe` (`symbols/universe-pred.html`).
   - Sorts, Booleans & Conditionals: `Class` (`symbols/class-type.html`), `Type` (`symbols/type-sort.html`), `Bool` (`symbols/bool-sort.html`), `true` (`symbols/bool-true.html`), `false` (`symbols/bool-false.html`), `Unit` / `𝟙` (`symbols/unit-type.html`), `Void` / `𝟘` (`symbols/void-type.html`), `Prop` (`symbols/prop-sort.html`), `Fm` (`symbols/fm-sort.html`), `Stmt` (`symbols/stmt-sort.html`), `Ctx` (`symbols/ctx-sort.html`), `Theory` (`symbols/theory-sort.html`), `Prf` (`symbols/prf-sort.html`), `Variable` (`symbols/variable-sort.html`), `Name` (`symbols/name-sort.html`), `Expression` (`symbols/expression-sort.html`), `IF`/`THEN`/`ELSE`/`FI` (`symbols/class-if-then-else.html`), `simple_if` (`symbols/simple-if.html`), `if_dep` (`symbols/conditionals-if-dep.html`).
   - Reflection, Valuation & Hygiene: `Enc` (`symbols/enc.html`), `Dec` (`symbols/dec.html`), `Emb` / `↪` (`symbols/emb.html`), `μ_A` / `mu_A` (`symbols/mu-interpretation.html`), `eval` (`symbols/eval.html`), `FV` (`symbols/fv-op.html`), `IFV` (`symbols/ifv-pred.html`), `FFI` (`symbols/ffi-pred.html`), `NFV` (`symbols/nfv-pred.html`), `Fresh` (`symbols/fresh-pred.html`).

4. **Contextual Bracket & Delimiter Disambiguation Scanners (`scan_brace_kind` & `scan_square_kind`)**:
   - **Curly Braces `{ ... }` and Vertical Bar `|` (`scan_brace_kind`)**:
     * Looks ahead across nested braces (skipping HTML tags and ANSI escapes) at depth 0:
       - If depth-0 `|` is present (`BraceComprehension`): `{`, `|`, and `}` link to `symbols/class-comprehension.html` (`CpKappa`, binder) and set `in_binder_head = true` for the bound variable after `{`.
       - Else if depth-0 `,` is present (`BraceUPair`): `{` and `}` link to `symbols/upair-op.html` (`CpUPair`).
       - Else (`BraceSingleton`): `{` and `}` link to `symbols/singleton-op.html` (`CpSingleton`).
       - If `|` occurs outside `BraceComprehension`: links to `symbols/card-op.html` (`|C|` cardinality operator, `CpCard`).
   - **Square Brackets `[ ... ]` (`scan_square_kind` & `check_is_image`)**:
     * `[]` (adjacent empty brackets): links atomically to `symbols/empty-list-const.html`.
     * `[v @ Type]` (`SquareStoredType`, containing `@` at depth 0 or inside blue ANSI type span): links to `symbols/stored-type-brackets.html`.
     * `[t / x]` (`SquareSubst`, containing `/` at depth 0): links to `symbols/square-brackets.html` with substitution tooltip.
     * `[A, B]` (`SquareList`, containing `,` or `;` at depth 0): links to `symbols/square-brackets.html` (Dunaev class-list or premise judgment list).
     * `f[A]` (`SquareImage`, immediately preceded by an alphanumeric identifier or `)` via `check_is_image`): links to `symbols/image-op.html` (`CpImage` relational image).
     * General `[ ... ]` (`SquareDelim`): links to `symbols/square-brackets.html`.
   - **Reflection, Scope, and Punctuation Delimiters**:
     * `⟦` / `⟧` (U+27E6/U+27E7): `symbols/antiquotation.html` / `symbols/binder-brackets.html` (`[!\![ ... ]\!]` in LaTeX).
     * `⦃` / `⦄` (U+2983/U+2984): `symbols/binder-brackets.html` / `symbols/metalevel-brackets.html` (`\{\!\lvert ... \rvert\!\}` in LaTeX).
     * `⦇` / `⦈` (U+2987/U+2988) and `⟪` / `⟫` (U+27EA/U+27EB): `symbols/metalevel-brackets.html`.
     * `‹` / `›` (U+2039/U+203A): `symbols/quotation.html` (explicit syntactic quotation `HQuote`).
     * `⟨` / `⟩` (U+27E8/U+27E9): `symbols/quotation.html` (quotation, LaTeX form of `‹ ›`; with a comma, pairs). Never antiquotation (NOTATION.txt).
     * `(`, `)`: `symbols/parentheses.html`; `:`, `@`: `symbols/typing-colon.html`; `,`: `symbols/comma-delim.html`; `.`: `symbols/dot-delim.html`; `/`: `symbols/subst-slash.html`; `=`: `symbols/eq-pred.html`; `≠`: `symbols/neq-pred.html`.

### 3.2 Pure Emission in Unicode vs. LaTeX (No Runtime DOM Rewriting)

- **Unicode View (`.formula-unicode`)**:
  - `ansi_to_html` converts kernel ANSI color escape sequences into `<span class="ansi-...">` tags while HTML-escaping `<`, `>`, `&`.
  - `linkify_unicode_html_base` wraps every token in `<a href="..." class="sym-link" title="...">token</a>` directly inside the SML string builder.
- **LaTeX View (`.formula-latex`)**:
  - `to_latex_linked_base` scans the raw kernel formula string and wraps every token in MathJax `\href{url}{latex_macro}` inside `\(...\)`.
  - Spaces are converted to non-breaking LaTeX math spaces `~` so structural indentation and grouping remain intact.
- **ANSII View (`.formula-ansii`)**:
  - `linkify_ansii_html_base` maps every Unicode symbol to its canonical colorless ASCII/ANSII representation (`in`, `notin`, `forall`, `exists`, `exists!`, `-->`, `<-->`, `c=`, `u+`, `n+`, `|-`, etc.) with guaranteed surrounding whitespace for binary infix predicates (`" in "`, `" notin "`) and wraps each token in `<a href="..." class="sym-link" title="...">`.

---

## 4. Systematic `.ML` Migration Map: `frozen/` to `generated/`

Per User Directive #17 and Fact 7 (`FACTBOOK.md`), `/botworkspace/obeliskproofassistant.github.io/frozen/` contains 369 legacy files that are permanently read-only and unlinked from site navigation. Every category in `frozen/` maps to a pure `.ML` generator in `/botworkspace/set_theory_prover/program/` that emits verified replacements into `/botworkspace/obeliskproofassistant.github.io/generated/`.

### 4.1 Complete Category-by-Category Migration Matrix

| Category in `frozen/` | File Count in `frozen/` | Target Location in `generated/` | Governing `.ML` Generator Script(s) in `set_theory_prover/program/` |Upstream Kernel AST Source | Migration Status & Ongoing `.ML` Maintenance Protocol |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **1. Section Catalog Pages** (`frozen/sections/sec-1.html` .. `sec-5.html`) | 5 files | `generated/sections/sec-1.html` .. `sec-5.html` | `program/html_generator.ML` (`grouped_for_subpages`, lines 3671-3684) | `program/newchecker.ML`, `program/types/entries.ML` (`allPropEntriesU`, `allPredEntriesU`, `allClassEntriesU`, `allMetaEntriesU`, `allIncompletenessEntriesU`) | **Ported to `.ML`**. Uses `group_by_section_base "../manual.html"` and `rel_root = "../"` so all `../symbols/*.html` and `../manual.html#<EntryName>` links resolve cleanly in both Unicode and MathJax `\href`. When Milestone M5 completes in `entries.ML`, re-running `html_generator.ML` automatically clears `(meta,WIP)` / `(WIP)` labels from `sec-4.html` and `sec-5.html`. |
| **2. Standalone Proof & Entity Pages** (`frozen/proofs/*.html`: 108 named `<EntryName>.html` + 108 numbered `item-1.01.html` .. `item-5.02.html`) | 216 files | `generated/proofs/<EntryName>.html`, `generated/proofs/item-<X.YY>.html`, plus `generated/proofs/index.html` | `program/html_generator.ML` (lines 3686-3723) | `program/newchecker.ML`, `program/types/foundations.ML`, `program/types/entries.ML` (`all_kernel_entries`, `lookup_prf_constructor`, `render_proof_term_row`) | **Ported to `.ML`**. Emits all named entity pages, numbered alias pages (`item-1.01.html`..`item-5.02.html`), compatibility aliases (`AxmCompletenessOfFullTheory.html`, `AxmSoundnessOfBaseTheory.html`), and `proofs/index.html`. Distinct proof constructor trees added in `07_theorems.ML` / `entries.ML` propagate automatically on rebuild. |
| **3. Personal Symbol Reference Pages** (`frozen/symbols/*.html` + `frozen/symbols.html`) | 129 files in `frozen/symbols/` (+1 index) | `generated/symbols/*.html` (143 pages + `symbols/index.html`) and `generated/symbols.html` | `program/symbol_pages.ML` (invoked by `program/html_generator.ML` at line 3199 & 3558) | `personal_symbol_pages` registry + `word_symbols` + `utf8_operators` + `symbol_formal_or_natural_def` in `program/symbol_pages.ML` and `program/html_generator.ML` | **Ported & Expanded in `.ML`** (143 generated pages vs 129 frozen pages). Every symbol page renders formal/natural-language definitions, MKTD1/MKTD2 typing judgments, and 100% clickable example formulas via `linkify_unicode_html_base "../manual.html"` and `to_latex_linked_base "../manual.html"`. |
| **4. `MKTD2-system` Library & MKTD2 Catalog** (`frozen/nbg_library.html`, `frozen/variant2.html`, `frozen/nbg_library.json`, `frozen/data/nbg_library.json`) | 4 files | `generated/nbg_library.html`, `generated/variant2.html`, `generated/nbg_library.json`, `generated/data/nbg_library.json` | `program/nbg_html_generator.ML` (and orchestrated via `program/export_theory_db.ML`) | `program/dependent_syntax.ML`, `program/dependent_eval.ML`, `program/dependent_typechecker.ML`, `program/verified_theorems.ML` (`VerifiedTheorems.allTheorems`) | **Ported to `.ML`**. Mechanically type-checks all 100 `MKTD2-theory` records (`DependentTypeChecker.check`: 77 Derived + 16 Definitions + 7 Axioms) at build time and emits Unicode, LaTeX, and ANSII rows for both statements and constructive λ-proof programs. |
| **5. Proof Certificates & Formal Exports** (`frozen/certificates/nbg_propositions_as_types.lp`, `frozen/certificates/recursion_theorem_zf.cert.json`, `frozen/export/ObeliskTheorems.lean`, `frozen/export/obelisk_unfolded.ML`) | 4 files | `generated/certificates/nbg_propositions_as_types.lp`, `generated/certificates/recursion_theorem_zf.cert.json`, `generated/export/ObeliskTheorems.lean`, `generated/export/obelisk_unfolded.ML` | `program/certificate_exporter.ML` (`CertificateExporter.exportAllToDir`) & `program/export_certificates_and_bundles.ML` (using `program/nbg_dedukti_exporter.ML`, `program/export_dedukti.ML`, and `program/peano_inductive_recursion.ML`) | `CertificateExporter.provenanceHeaderComment`, `NBGDeduktiExporter.verifyAll`, `PeanoInductiveRecursion.runVerification`, `VerifiedTheorems.countVerified`, and 42 unfolded SML'97 kernel modules | **Ported to `.ML`**. Runs full kernel verification gates before emitting Dedukti 2.7 / Lambdapi `.lp` certificates, SHA-256 sealed JSON certificates, Lean 4 theorem bundles, and the self-contained SML'97 unfolded compilation unit. |
| **6. Top-Level `MKTD1-system` Portals, Manuals & JSON Databases** (`frozen/index.html`, `manual.html`, `variant1.html`, `dependent_types.html`, `metatheory.html`, `proofs.html`, `output.html`, `output.txt`, `theory_db.json`, `data/theory_db_raw.json`, `data/theory_database.json`) | 11 files | `generated/index.html`, `manual.html`, `manual_top.html`, `manual_the_rest.html`, `variant1.html`, `dependent_types.html`, `metatheory.html`, `proofs.html`, `output.html`, `output.txt`, `notation.txt`, `changelog.html`, `glossary.html`, `theory_db.json`, `data/theory_db_raw.json` | `program/html_generator.ML` & `program/export_theory_db.ML` | `program/newchecker.ML`, `program/types/order_dependent_types.txt`, `program/types/order_metatheory.txt` | **Ported to `.ML`**. `theory_db.json` and `data/theory_db_raw.json` are emitted identically by `render_json_db all_kernel_entries` in `html_generator.ML`. |
| **7. Immutable Stored PDFs** (`frozen/output.pdf`, `frozen/output_dark.pdf`, `frozen/output_white.pdf`) | 3 files | Kept untouched in `frozen/`; LaTeX `.tex` sources generated in `set_theory_prover/books/` | `program/newchecker/10_pdf_generator.ML` (generates `.tex` source only) | `program/newchecker.ML` | **Immutable Archive Policy (Fact 11)**: Stored PDFs in `frozen/` are never edited, patched, or overwritten. `10_pdf_generator.ML` emits pure LaTeX `.tex` sources from SML ASTs. |

---

## 5. Standard Regeneration & Verification Workflow

To regenerate the entire `obeliskproofassistant.github.io/generated/` directory from `/botworkspace/set_theory_prover/program/` using only Standard ML:

```bash
cd /botworkspace/set_theory_prover/program

# Step 1 & 2: Regenerate all MKTD1-system and MKTD2-system HTML catalogs,
# section pages, 216+ standalone proof pages, 143 personal symbol pages,
# and JSON databases (theory_db.json, data/theory_db_raw.json, nbg_library.json):
poly -q --use export_theory_db.ML </dev/null

# Step 3: Regenerate proof certificates (.lp, .cert.json), Lean 4 export,
# unfolded SML'97 kernel bundle (obelisk_unfolded.ML), and generated/README.md:
poly -q --use export_certificates_and_bundles.ML </dev/null
```

### Verification Invariants
1. **Zero Non-ASCII Bytes in SML Source Files**: All `.ML` files in `set_theory_prover/program/` represent UTF-8 mathematical symbols exclusively via SML decimal byte escapes (`\ddd`, e.g., `"\226\136\128"` for `∀`, `"\226\136\136"` for `∈`) to guarantee strict SML'97 portability across both Poly/ML and CakeML (User Directive #16).
2. **Build-Time Kernel Gate**: Both `export_theory_db.ML` and `export_certificates_and_bundles.ML` fail fast with an SML exception if any kernel entry fails AST-to-display consistency (`verify_kernel_entries_consistency`), if any `MKTD2-system` theorem fails `DependentTypeChecker.check`, or if any bridged theorem fails `VariantBridge.verifyAllBridgedTheorems`.
