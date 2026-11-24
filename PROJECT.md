# Project: Obelisk Proof Assistant & Mathematical Web Portal

## Architecture
Obelisk co-develops two foundational proof assistant variants unified by an adjunction bridge and backed by an interactive mathematical web portal and cognitive knowledge graph:
1. **Variant 1 (1st-Order Proof Assistant)**: Bare-bones sequent-calculus kernel (`newchecker.ML`) enriched with types (`typetheory.ML`, `foundations.ML`), conservative definition store (`KernelDefinitions`), and Morse-Kelley class theory with Dunaev tagged ordered pairs.
2. **Variant 2 (Higher-Order / Formulas-as-Types Assistant)**: Dependent type theory compiler (`nbg_compiler.ML`, `dependent_typechecker.ML`, `dependent_eval.ML`, `verified_theorems.ML`), interpreting formulas as types, implications as function spaces, and proofs as constructive λ-terms.
3. **Variant Bridge (`variant_bridge.ML`)**: Bidirectional AST translation connecting Variant 1 statements with Variant 2 types, establishing Semantics A (syntactic class-encoding in $V_\omega$) vs Semantics B (conglomerates-as-types $\mathrm{Class} \to \mathrm{Bool}$).
4. **Formula Generation Pipeline (`html_generator.ML`, `nbg_html_generator.ML`, `symbol_pages.ML`)**: Generates 100% clickable HTML/LaTeX formulas, personal symbol pages, and documentation in `obeliskproofassistant.github.io/generated/` directly from SML, strictly avoiding manual edits or CSS/JS toggles.
5. **Cognitive Catalog (`catalog/catalog.db`, `cognition.py`)**: SQLite FTS5 knowledge graph and architectural rule repository indexing all theorems, directives, and repository metrics.

---

## Feature Inventory
| # | Feature | Description | Milestone | Source |
|---|---------|-------------|-----------|--------|
| 1 | Directive #17 Freeze Decoupling | Fix `write_both` in SML generators to write strictly to `generated/` (never `frozen/` or `/botworkspace/`) | M1 (Ticket 1) | explorer_web |
| 2 | Bracket Taxonomy Disambiguation | Formalize & ground the 7 bracket notations (`‹...›`, `⟨...⟩`, `⟦...⟧`, `⦃...⦄`, `[A, B]_D`, `{x:Class\|φ}`, `[...]`) | M2 (Ticket 2) | spec_miner / explorer_prover |
| 3 | Link & Anchor Integrity Repair | Resolve broken link `type-universe.html`, malformed anchor `#item-DefDependentConditional (3.24)`, and about.html links | M3 (Ticket 3) | explorer_web |
| 4 | Metalevel Badges (`+0` vs `+1`) | Enforce yellow badges (`0` for object formulas, `1` for side conditions/metatheory) across generated manual | M4 (Ticket 4) | FACTBOOK.md / explorer_prover |
| 5 | Incompleteness Provability Predicates | Formalize Section 6 Löb & Gödel statements using rigorous Gödel-coded provability predicates $\mathrm{Prov}_{\mathcal{T}}(\mathrm{Enc}(\varphi))$ | M5 (Ticket 5) | explorer_prover |
| 6 | General Binder Framework | Generalize "quantifier" to "binder" across AST and symbol documentation for all 11 variable-binding operators | M6 (Ticket 6) | TERMINOLOGY_AND_SEMANTICS / spec_miner |
| 7 | Tooltip & Token Clickability Engine | Audit `format_var_tooltip` to ensure `" (binder)"` suffix on binding sites and eliminate any `"Bound Class"` text | M7 (Ticket 7) | FACTBOOK.md / explorer_prover |
| 8 | Conservative Definition Store Subsumption | Subsume legacy definition constructors into opaque `KernelDefinitions :> KERNEL_DEFINITIONS` via `PKernelDef_prf` | M8 (Ticket 8) | FACTBOOK.md / explorer_prover |
| 9 | Dual Semantics Bridge Verification | Verify round-trip AST translation in `variant_bridge.ML` and test proper class rejection under Semantics A vs B | M9 (Ticket 9) | explorer_prover |
| 10 | Build Modernization & Catalog Synchronization | Modernize `build.sh`, populate catalog repository node, sync theorem database into SQLite, and run full audit | M10 (Ticket 10) | explorer_web / explorer_prover |

---

## Milestones (10 Sequential Tickets)

| # | Milestone | Scope | Dependencies | Status |
|---|-----------|-------|-------------|--------|
| M1 | Ticket 1: SML Generator Freeze Decoupling | `set_theory_prover/program/html_generator.ML`, `nbg_html_generator.ML` | none | DONE (@ 92f4ea3) |
| M2 | Ticket 2: Bracket Taxonomies Disambiguation | `program/libs/unicodedefs.ML`, `program/types/typetheory.ML`, `program/symbol_pages.ML` | none | DONE (@ T2 symbol docs; dependent-pair <> use escalated) |
| M3 | Ticket 3: Link & Anchor Repair Engine | `program/symbol_pages.ML`, `obeliskproofassistant.github.io/about.html` | M1 | DONE (type-universe link + malformed anchor fixed) |
| M4 | Ticket 4: Metalevel Badges (`+0` vs `+1`) | `program/types/typetheory.ML`, `program/html_generator.ML` | M1, M2 | DONE (already implemented & verified: 392 yellow badges 0/1) |
| M5 | Ticket 5: Incompleteness Provability Predicates | `program/types/typetheory.ML`, `program/types/foundations.ML`, `program/newchecker.ML` | none | PLANNED |
| M6 | Ticket 6: Generalized Binder Framework | `program/types/typetheory.ML`, `program/newchecker.ML`, `program/symbol_pages.ML` | M2 | PLANNED |
| M7 | Ticket 7: Tooltip & Clickable Token Engine | `program/html_generator.ML`, `program/symbol_pages.ML` | M1, M6 | PLANNED |
| M8 | Ticket 8: Conservative Definition Store Subsumption | `program/types/typetheory.ML`, `program/newchecker.ML`, `program/types/foundations.ML` | M5 | PLANNED |
| M9 | Ticket 9: Dual Semantics Bridge Verification | `program/variant_bridge.ML`, `tests/test_two_variants_and_bridge.py` | M5, M8 | PLANNED |
| M10 | Ticket 10: Build Modernization & Catalog Synchronization | `build.sh`, `catalog/catalog.db`, `catalog/cognition.py`, `dist/obelisk_unfolded.ML` | M1-M9 | PLANNED |

---

## Interface Contracts
### SML Generator ↔ `obeliskproofassistant.github.io`
- Generator outputs must target exclusively `../../obeliskproofassistant.github.io/generated/`.
- Zero writes to `frozen/` or `/botworkspace/`.
- Every HTML token must be algorithmically clickable and link to valid relative targets.

### Variant 1 (`newchecker.ML`) ↔ Variant 2 (`nbg_compiler.ML`) via `variant_bridge.ML`
- `translateTermV1ToV2: typetheory.Class_Expre -> dependent_syntax.Term`
- `translateTermV2ToV1: dependent_syntax.Term -> typetheory.Class_Expre`
- `translateFmV1ToV2Type: typetheory.Truth_Expre -> dependent_syntax.Term`
- `translateTypeV2ToV1Fm: dependent_syntax.Term -> typetheory.Truth_Expre`
- Option B Theorem Record 7-tuple: `(fm_X, ctx_X, theory_X, st_X, prf_X, prf_membership, thm_judgment)`

### Kernel ↔ Conservative Definition Store
- `KernelDefinitions.register_def : string -> string -> string list -> typetheory.Truth_Expre -> typetheory.Prf_p`
- Emits `PKernelDef_prf of string * 'LVariable list`. Unbound variables on RHS or parameter count mismatches unconditionally raise exceptions.

---

## Code Layout
<!-- Legacy /ramdisk paths commented out:
- SML Prover Kernel: /ramdisk/set_theory_prover/program/
- Web Portal: /ramdisk/obeliskproofassistant.github.io/
-->
- SML Prover Kernel: `/botworkspace/set_theory_prover/program/` (mirrored in `/botworkspace/set_theory_prover/program/`)
  - Core types: `types/typetheory.ML`, `types/foundations.ML`, `types/entries.ML`
  - 1st-Order Kernel: `newchecker.ML`, `approaches/early_checker_prototype/checker.ML`
  - Higher-Order Kernel: `nbg_compiler.ML`, `dependent_typechecker.ML`, `dependent_eval.ML`, `verified_theorems.ML`
  - Dual Bridge: `variant_bridge.ML`
  - HTML Generators: `html_generator.ML`, `nbg_html_generator.ML`, `symbol_pages.ML`
- Web Portal: `/botworkspace/obeliskproofassistant.github.io/` (mirrored in `/botworkspace/obeliskproofassistant.github.io/`)
  - Generated output: `generated/` (`manual.html`, `symbols.html`, `symbols/*.html`)
  - Frozen archive: `frozen/` (READ-ONLY, immutable)
  - Site shell: `index.html`, `about.html`, `repl.html`, `css/`, `js/`
- Knowledge Graph: `/botworkspace/catalog/`
  - SQLite database: `catalog.db`
  - Cognitive CLI: `cognition.py`
  - Rules: `rules/set_theory_rules.html`
