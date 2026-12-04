# TKT-647: Pure ML Formula Rules, Class-Variable Comprehension Invariant, General Binders, Metatheory ℰ ∈ {IΣ₁, PA, 𝒯, NBG, MK}, and 100% Clickable Formula Tokens

- **Status**: Resolved / Verified
- **Repositories**: `set_theory_prover`, `obeliskproofassistant.github.io`, `foundations`, `catalog`

## Summary of Changes

1. **Continuous 15-Minute Auto-Commit & Synchronization**:
   - Scheduled recurring 15-minute cron daemon (`*/15 * * * *`) and executed incremental commits + background synchronization between `/ramdisk` and `/botworkspace` via Local GitLab (`/botworkspace/scripts/ramdisk_workspace.sh`).

2. **Pure ML-Generated Formulas & Removal of CSS/UI `:` vs `∈` Hacks (Items 6 & 7)**:
   - Removed the misconceived `"1. Explicit Term Interpretation / Valuation (μ_A in NBG/MK) (∈)"` / `"2. Checkable / Executable Code in CakeML & PolyML (:)"` toggle and `.mode-membership` / `.mode-typing` / `.rel-colon` / `.rel-in` CSS classes from `program/html_generator.ML` and `program/nbg_html_generator.ML`, as well as `CAKEML_POLYML_GUIDE.md`, `AGENTS.md`, and `WORKSPACE_CLARITY_GUIDE.md`.
   - Enforced the rule across documentation and `catalog/rules/index.html`: HTML shows formulas beautifully, and **all information about a formula** (whether displayed in Unicode, LaTeX, or otherwise) must be given directly by ML scripts (`program/html_generator.ML`, `program/nbg_html_generator.ML`, `program/newchecker.ML`).

3. **Fiercely Avoid Type `Set` & Enforce `Class` Variables in Class Comprehension (Item 8)**:
   - Updated `program/nbg_tactics.ML` (`mkDunaevCartesian`, `mkConverseRel`, `mkRelComp`), `program/nbg_compiler.ML` (`CUnion`, `CInter`, `TTrans`, `TOrd`, `TInd`, `TFunc`, `TInjective`), `examples/nbg_verified_programs.nbg`, `books/output.txt`, and `foundations/100_class_theory.tex` so that bound variables in quantifiers and class comprehensions `{x : Class | φ(x)}` use `Class` (`ClassSort`) rather than `Set` (`SetSort`).
   - Documented the mandatory rule: **Any kind of class comprehension MUST NOT be altered with Set-type motivation — it MUST use `Class` variables.**

4. **Unspecified Elementary Metatheory $\mathcal{E} \in \{\mathrm{I}\Sigma_1, \mathrm{PA}, \mathcal{T}, \mathrm{NBG}, \mathrm{MK}\}$ (Item 9)**:
   - Updated `sEau` ($\mathcal{E}$) in `program/types/typetheory.ML`, `program/entries.ML`, and `program/html_generator.ML` to include both `PA` and `MK`: `"Unspecified Elementary Metatheory E in {I\\Sigma_1, PA, T, NBG, MK}"`.

5. **Generalize "Quantifier" to "Binder" (Variable-Binding Operator) & Book Inspection (Items 10a, 11, 12)**:
   - Inspected `foundations/010_logic.tex`, `020_descriptors.tex`, `060_axioms.tex`, `100_class_theory.tex`, and `/botworkspace/catalog`.
   - Generalized terminology in `program/entries.ML`, `program/html_generator.ML`, `program/nbg_html_generator.ML`, `TERMINOLOGY_AND_SEMANTICS.md`, `foundations/100_class_theory.tex`, and `catalog/rules/index.html` to **binder** (variable-binding operator), covering universal/existential/uniqueness quantifiers ($\forall, \exists, \exists!, !$), bounded quantifiers ($\forall(x \in Y), \exists(x \in Y)$), class comprehension ($\{x \mid \varphi(x)\}$ / $\kappa$), definite description ($\iota$-operator), choice descriptors ($\tau \equiv \tau^{\mathrm{Un}}, \epsilon \equiv \tau^{\exists!}_{\emptyset}, \varepsilon \equiv \tau^{\emptyset}$), $\lambda$, $\Pi$, $\Sigma$, and `let`.

6. **100% Clickable Variables, Constants, Symbols, Greek Metavariables, and Parentheses (Item 10b)**:
   - Expanded `utf8_operators` and `word_symbols` (and emptied `utf8_non_link_latex`) in `program/html_generator.ML` and `program/nbg_html_generator.ML` so that every variable (`A`–`Z`, `a`–`z`, `t1`, `t2`, `T_e`), constant (`0`, `1`, `2`, `3`), Greek metavariable (`𝛂`, `𝛃`, `𝛄`, `𝛗`, `𝛙`, `𝛘`, `Γ`), binder symbol (`ι`, `τ`, `ε`, `κ`, `λ`, `Π`, `Σ`, `∀`, `∃`), operator, and parenthesis/delimiter (`⟦`, `⟧`, `⦃`, `⦄`, `‹`, `›`, `⦇`, `⦈`, `⟨`, `⟩`, `{`, `}`, `|`, `(`, `)`, `[`, `]`, `[]`, `:`, `,`, `.`, `!`, `/`, `=`) is algorithmically linked in both Unicode and LaTeX.
   - Regenerated all 123 files in `obeliskproofassistant.github.io/generated/` from Poly/ML and committed them to `obeliskproofassistant.github.io`.
