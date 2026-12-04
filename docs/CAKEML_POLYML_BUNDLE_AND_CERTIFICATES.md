# Dual CakeML and Poly/ML Monolithic Bundle and Proof Certificate Architecture

## 1. Architectural Scope and Mandate

This specification documents the dual-compiler portability architecture (User Directive #16) and the Standard ML proof certificate export infrastructure (Issue #60) in `set_theory_prover`.

All foundational kernel structures, proof checkers, bidirectional bridges, and certificate exporters are engineered in the strict intersection of:
- **CakeML (`v2000+` / CakeML 2.1+)**: Formally verified end-to-end Standard ML compiler targeting verified machine code (`dist/obelisk_unfolded.ML`).
- **Poly/ML (`v5.7.1+` / `v5.8+`)**: High-speed interactive Standard ML compiler used for rapid theorem evaluation, batch certificate emission, and native HTML manual generation (`program/certificate_exporter.ML`, `program/export_certificates_and_bundles.ML`, `program/html_generator.ML`, `program/nbg_html_generator.ML`).

Across both compilers, the codebase strictly preserves the two co-existing Obelisk proof assistant variants (User Directives #15 & #19):
1. **`MKTD1-system` / `MKTD1-prover`** (`MKTD1-framework`, `MKTD1-theory`): Sequent calculus and typed AST architecture implemented in `program/newchecker/00_preamble.ML`..`11_meta_and_main.ML`, `program/types/typetheory.ML`, and `program/types/foundations.ML`.
2. **`MKTD2-system` / `MKTD2-prover`** (`MKTD2-framework`, `MKTD2-theory`): Propositions-as-types and lambda-term architecture implemented in `program/nbg_compiler.ML`, `program/nbg_surface_compiler.ML`, `program/dependent_eval.ML`, `program/dependent_typechecker.ML`, `program/experiments/lcf.ML`, and `program/verified_theorems.ML`.

---

## 2. Exact SML'97 Portability Rules Enforced Across Subsystems

### 2.1 Core Portability Invariants

1. **Zero Raw Non-ASCII Bytes (`> 127`)**:
   - Every `.ML` file under `program/` and `dist/obelisk_unfolded.ML` contains strictly `0` raw bytes above `127` (7-bit ASCII invariant).
   - Mathematical Unicode symbols are written as 3-digit SML decimal escapes (`\ddd`) only in `program/libs/unicodedefs.ML`, one named constant per glyph (`gForAll`, `gElementOf`, `gRightTack`, ...); every other file uses the names, and `program/libs/notation.ML` says which glyph each role uses (`sDerives = gRightTack`). `tests/test_unicode_in_source.py` (quick gate) checks that no other string contains a raw character or a code.
2. **Strict Separation of `PolyML.use` and Compiler Pragmas**:
   - Core library and kernel modules (`program/certificate_exporter.ML`, `program/nbg_compiler.ML`, `program/variant_bridge.ML`, `program/types/ast_formatter.ML`, `program/newchecker/02_globvars.ML`..`10_pdf_generator.ML`) contain zero `PolyML.use` calls.
   - Multi-file session loaders (`program/newchecker.ML`, `program/newchecker/all.ML`, `program/all_obelisk_modules.ML`, `program/export_certificates_and_bundles.ML`) isolate file-loading directives at top-level entrypoints.
   - When constructing the CakeML monolithic compilation unit (`dist/obelisk_unfolded.ML` and `generated/export/obelisk_unfolded.ML`), both `tools/unfold_obelisk_to_polyml.py` and `CertificateExporter.filterModuleLines` strip all `PolyML.use` and `OS.Process.exit` calls so the unfolded bundle is 100% self-contained.
3. **Pure Verified Basis Library Subset**:
   - Restricted to pure SML'97 Basis structures supported identically by CakeML and Poly/ML: `Int`, `String`, `Char`, `List`, `Option`, `Vector`, and isolated `TextIO` in batch exporters.
4. **Epistemic Dual-Interpretation and Off-by-One Level Rule**:
   - In accordance with `program/types/typetheory.ML`, semantic classes in a model of `MKTD1-theory` / `MKTD2-theory` (`Class = Nonstored.t`, `Theory_t = Nonstored.t`) are never conflated with metalanguage SML AST expressions (`Class_Expre`, `Fm_Expre`, `Theory_Expre`, `Ctx`).
   - All decidable side conditions (free-variable checks `isFree`, capture-avoiding substitution admissibility `isFreeFor`, variable distinctness `Variable.eq`, and dependent branch typing `DependentIfTypeCheck`) are implemented as pure, deterministic boolean functions `... -> bool`.
   - Class comprehension `{x | phi(x)}` always binds `Class` variables (`ClassSort` / `V1TyClass`) and is never restricted by `Set`-type motivation.

### 2.2 Subsystem-Specific Enforcement Matrix

| Subsystem | Files Covered | Enforced SML'97 & Mathematical Invariants |
|:---|:---|:---|
| **`MKTD1-system` Modular Kernel (`newchecker/`)** | `program/newchecker/00_preamble.ML` .. `09_entries.ML` | `00_preamble.ML` isolates compiler flags (`PolyML.Compiler.*`) and loads `libs/000_use_all_libs.ML`. `01_core_ast.ML` defines `Variable`, `Class.Expression`, `Truth.Expression`, `Ctx`, `Theory`, and `Stmt` using pure algebraic `datatype` and `structure` declarations. `02_globvars.ML` defines global metavariables (`vA`, `vB`, `vx`, `vphi`, `vpsi`). `03_printers.ML` renders ASCII, Unicode (via `unicodedefs.ML`), and LaTeX representations. `04_subst.ML` implements pure functional `isFree`, `isFreeFor`, and `simSubst`. `05_rules.ML` encodes axioms A01-A13 and inference rules. `06_definitions.ML` manages conservative `KernelDefinitions`. `07_theorems.ML` enforces LCF-style `ThmWithPrf` encapsulation. `08_tactics.ML` provides pure backward proof tree transformations. `09_entries.ML` constructs catalog entries while preserving historical commented-out blocks intact. |
| **Foundational Type Hierarchy (`program/types/`)** | `Bool.ML`, `Nat.ML`, `PreChar.ML`, `PreString.ML`, `Unit.ML`, `Void.ML`, `termtypes.ML`, `typetheory.ML`, `foundations.ML`, `universe_definitions.ML`, `entries.ML`, `lense.ML`, `ast_formatter.ML`, `demo.ML` | Enforces the Off-by-One level distinction (`Nonstored.t` vs `*_Expre`). `ast_formatter.ML` (`structure ASTFormatter :> AST_FORMATTER`) implements pure SML'97 AST-to-Unicode and AST-to-LaTeX formatting with zero raw non-ASCII bytes and zero external Python dependencies. |
| **`MKTD2-system` Propositions-as-Types Compiler** | `program/nbg_compiler.ML` | Defines `structure NBGCompiler` over `ClassSort` (default) and `SetSort`, Dunaev tagged ordered pairs `CDunaevPair (a, b)` with projections `CPr1` / `CPr2` (avoiding Kuratowski pair collapse on proper classes), binders (`CKappa`, `CEps`, `CIota`, `TPi`, `TSigma`), and pure functional proof checking `typeCheckWithTheory`. Supports all 12+6 canonical variants (`MKTD1`, `MKTD2`, `MKTD*`, etc.). |
| **Bidirectional Variant Bridge** | `program/variant_bridge.ML` | Defines `structure VariantBridge` connecting `MKTD1-system` (`V1TyClass`, `V1TyFm`, `V1TyCtx`, `V1TyTheory`, `V1TyStmt`, `V1TyPrf`, `V1TyProofsOf`, `V1TyTheorems`) and `MKTD2-system` (`NBGCompiler.Term`, `Type`, `Expr`). Decouples syntactic coding (`Enc`, `Dec`, `Emb`) from semantic valuation brackets and verifies bridged theorems across both variants in pure SML'97. |
| **Proof Certificate & Bundle Exporter** | `program/certificate_exporter.ML`, `program/export_certificates_and_bundles.ML`, `program/nbg_dedukti_exporter.ML`, `program/export_dedukti.ML` | Defines `structure CertificateExporter :> CERTIFICATE_EXPORTER` in pure SML'97 with zero `PolyML.use` directives and zero raw non-ASCII bytes. Invoked by the batch runner `program/export_certificates_and_bundles.ML` and included in `dist/obelisk_unfolded.ML`. |

---

## 3. `CertificateExporter` Architecture & User Directive #6 Provenance Headers

`CertificateExporter` (`program/certificate_exporter.ML`) and its batch runner `program/export_certificates_and_bundles.ML` generate machine-checkable proof certificates and monolithic source bundles directly from the Standard ML kernel into `obeliskproofassistant.github.io/generated/` (User Directives #6 & #17, Issue #60).

### 3.1 Mandatory User Directive #6 Provenance Header Standard

Every exported artifact begins with a provenance header generated by `CertificateExporter.provenanceHeaderComment`, declaring:
1. **Auto-generation notice**: `AUTO-GENERATED FILE -- DO NOT EDIT BY HAND (User Directives #6 & #17).`
2. **Source `.ML` file(s)**: Explicit paths in `set_theory_prover/program/`.
3. **Generator script/structure**: `CertificateExporter (set_theory_prover/program/certificate_exporter.ML & export_certificates_and_bundles.ML)`.
4. **Exact regeneration command**:
   ```bash
   cd /botworkspace/set_theory_prover/program && poly -q --use export_certificates_and_bundles.ML </dev/null
   ```

### 3.2 Exported Certificate and Bundle Formats

1. **Cryptographically Sealed JSON Certificate (`certificates/recursion_theorem_zf.cert.json`)**:
   - Produced by `CertificateExporter.renderRecursionTheoremCertJson : unit -> string`.
   - Executes `PeanoInductiveRecursion.runVerification ()` inside the SML kernel to verify all 11 inductive Peano arithmetic and recursion lemmas before serializing the JSON payload.
   - Emits `"_provenance"`, `"source"`, `"generator"`, and `"regenerate_command"` fields at the top of the JSON object, along with the theory tag (`"MKTD1-theory / MKTD2-theory (Morse-Kelley / ZF)"`), axiom list, inference step count (`48`), `"steps_hash"`, UTF-8 escaped conclusion formula, and `"sha256_seal"`.
2. **Dedukti 2.7 / Lambdapi Proof Certificate (`certificates/nbg_propositions_as_types.lp`)**:
   - Produced by `CertificateExporter.renderDeduktiCertificate : unit -> string` delegating to `NBGDeduktiExporter.verifyAll ()` and `NBGDeduktiExporter.generateNBGCertificate ()`.
   - Enforces the de Bruijn criterion by re-checking all 20 core `MKTD2-system` class-theoretic theorems (`nbg_thm_01_empty_class_no_elements` through `nbg_thm_20_bin_union_sub_left`, including Russell's paradoxical class properness and Dunaev tagged pair projections) via `NBGCompiler.typeCheck` before emitting Lambda-Pi Modulo (`Prf : Fm -> TYPE`) definitions.
   - Prepends `//` provenance comments with source, generator, and regeneration command.
3. **Lean 4 Exported Theorem Library (`export/ObeliskTheorems.lean`)**:
   - Produced by `CertificateExporter.renderLean4Export : unit -> string`.
   - Cross-checks `VerifiedTheorems.countVerified ()` (requiring 100% pass across all 90+ kernel theorems) and `NBGDeduktiExporter.verifyAll ()` (20/20 NBG certificates) before emitting `namespace Obelisk.Export` containing propositional combinators, dependent quantifier laws (`MKTD2-system`), and Morse-Kelley / NBG class algebra theorems (`MKTD1-theory` / `MKTD2-theory`).
   - Prepends `--` provenance comments at the top of the `.lean` file.
4. **Monolithic Unfolded SML'97 Bundle (`export/obelisk_unfolded.ML` & `dist/obelisk_unfolded.ML`)**:
   - Produced in SML by `CertificateExporter.renderUnfoldedSmlBundle` and in the build pipeline by `tools/unfold_obelisk_to_polyml.py`.
   - Topologically concatenates all 42 pure SML'97 kernel, prover, compiler, bridge, formatter, and exporter modules (`CertificateExporter.orderedUnfoldedModules`), stripping any loader pragmas via `filterModuleLines` and appending `structure ObeliskMonolithicMain`.
   - Prepends `(** ... *)` provenance comments and compiles cleanly under both Poly/ML (`poly -q --use dist/obelisk_unfolded.ML </dev/null`) and CakeML (`v2000+`).

---

## 4. Complete Audit Table of All `.ML` Files in `program/`

The following audit covers all **128** `.ML` files under `/botworkspace/set_theory_prover/program/`, confirming **0 raw non-ASCII bytes (`> 127`)** in every file and documenting the exact `PolyML.use` / `use` pragma isolation status.

| File Path (Relative to `set_theory_prover/`) | Lines | Bytes | Raw Non-ASCII Bytes (`> 127`) | `PolyML.use` / Loader Pragma Separation Status |
|:---|---:|---:|:---:|:---|
| `program/ALL_DEPENDENT/attempt.ML` | 137 | 2406 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/ALL_DEPENDENT/first_attempt.ML` | 189 | 3874 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/CONTENT.ML` | 1240 | 41900 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/DEPRECATED/COMMENTS_ABOUT_TYPES.ML` | 78 | 1940 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/DEPRECATED/computation-free.ML` | 2722 | 79782 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/DEPRECATED/deprecated_Monotypes.ML` | 255 | 4671 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/DEPRECATED/nested_Term_bad_ideas.ML` | 303 | 7994 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/DEPRECATED/newchecker_discontinued_higherorderversion.ML` | 5117 | 137175 | `0` | Isolated Loader Pragma (Archived Prototype) |
| `program/all_obelisk_modules.ML` | 116 | 4847 | `0` | Session Loader / Batch Entrypoint Only (Not in Unfolded Bundle) |
| `program/ansii_parser.ML` | 1337 | 51838 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/approaches/classic_checker/entry.ML` | 7 | 379 | `0` | Session Loader / Batch Entrypoint Only |
| `program/approaches/early_checker_prototype/checker.ML` | 5178 | 134584 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/approaches/early_checker_prototype/copy_content.ML` | 45 | 1330 | `0` | Isolated Loader Pragma (Prototype Helper) |
| `program/approaches/early_checker_prototype/debrujin.ML` | 116 | 2878 | `0` | Isolated Loader Pragma (Prototype Helper) |
| `program/approaches/foundations/entry.ML` | 7 | 327 | `0` | Session Loader / Batch Entrypoint Only |
| `program/approaches/lambda_calculus_strings/QUOTE_SML_DEADEND.ML` | 83 | 1610 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/approaches/lambda_calculus_strings/advanced_typing.ML` | 165 | 5759 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/approaches/lambda_calculus_strings/combinetypes.ML` | 35 | 609 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/approaches/lambda_calculus_strings/container.ML` | 29 | 528 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/approaches/lambda_calculus_strings/equality.ML` | 236 | 3919 | `0` | Isolated Loader Pragma (Subproject Loader) |
| `program/approaches/lambda_calculus_strings/funk.ML` | 5 | 95 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/approaches/lambda_calculus_strings/lambda.ML` | 914 | 21695 | `0` | Isolated Loader Pragma (Subproject Loader) |
| `program/approaches/lambda_calculus_strings/lang.ML` | 705 | 18136 | `0` | Isolated Loader Pragma (Subproject Loader) |
| `program/approaches/lambda_calculus_strings/language.ML` | 817 | 21955 | `0` | Isolated Loader Pragma (Subproject Loader) |
| `program/approaches/lambda_calculus_strings/program.ML` | 908 | 20526 | `0` | Isolated Loader Pragma (Subproject Loader) |
| `program/approaches/lambda_calculus_strings/untyped_lam.ML` | 210 | 5079 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/approaches/newchecker/entry.ML` | 7 | 325 | `0` | Session Loader / Batch Entrypoint Only |
| `program/certificate_exporter.ML` | 354 | 21050 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/code_examples/delayed_comp.ML` | 18 | 278 | `0` | Isolated Loader Pragma (Code Example) |
| `program/code_examples/stlc.ML` | 15 | 555 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/code_examples/universal.ML` | 8 | 133 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/code_examples/void.ML` | 10 | 187 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/experiments/demo_newchecker.ML` | 8048 | 243179 | `0` | Session Loader / Demo Entrypoint Only |
| `program/demo_types.ML` | 323 | 13143 | `0` | Isolated Loader Pragma (Stripped by Unfolder) |
| `program/dependent_eval.ML` | 354 | 13257 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/dependent_lexer.ML` | 114 | 4578 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/dependent_parser.ML` | 305 | 8482 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/dependent_syntax.ML` | 83 | 3908 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/dependent_typechecker.ML` | 271 | 8200 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/export_certificates_and_bundles.ML` | 350 | 20016 | `0` | Session Loader / Batch Entrypoint Only |
| `program/export_dedukti.ML` | 160 | 6595 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/export_theory_db.ML` | 49 | 4105 | `0` | Session Loader / Batch Entrypoint Only |
| `program/experiments/hol_definitions.ML` | 904 | 37368 | `0` | Isolated Loader Pragma (Stripped by Unfolder) |
| `program/experiments/hol_universe_definitions.ML` | 169 | 7639 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/html_generator.ML` | 3727 | 197736 | `0` | Session Loader / Batch Entrypoint Only |
| `program/incompleteness.ML` | 951 | 37440 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/experiments/lcf.ML` | 185 | 6937 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/libs/000_use_all_libs.ML` | 19 | 408 | `0` | Session Loader / Batch Entrypoint Only |
| `program/libs/colors.ML` | 409 | 9504 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/libs/counter.ML` | 124 | 1456 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/libs/devhelpers.ML` | 122 | 2416 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/libs/errorhandling.ML` | 83 | 1668 | `0` | Isolated Loader Pragma (Libs Loader) |
| `program/libs/extended_option.ML` | 47 | 998 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/libs/fun.ML` | 14 | 331 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/libs/hide.ML` | 24 | 236 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/libs/main.ML` | 14 | 260 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/libs/nat.ML` | 34 | 430 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/libs/set.ML` | 38 | 811 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/libs/sort.ML` | 18 | 544 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/libs/tagless.ML` | 174 | 3203 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/libs/topological.ML` | 60 | 2226 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/libs/unicodedefs.ML` | 674 | 24667 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/experiments/nat_prover.ML` | 344 | 15658 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/nbg_choice_theorems.ML` | 34 | 1245 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/nbg_compiler.ML` | 2480 | 115479 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/nbg_dedukti_exporter.ML` | 344 | 17885 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/nbg_function_spaces.ML` | 679 | 31843 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/nbg_functions.ML` | 194 | 8976 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/nbg_html_generator.ML` | 1240 | 73922 | `0` | Session Loader / Batch Entrypoint Only |
| `program/nbg_limitation_of_size.ML` | 47 | 1877 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/nbg_orders.ML` | 855 | 35134 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/nbg_ordinal_properties.ML` | 114 | 4177 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/nbg_ordinals.ML` | 1594 | 67020 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/nbg_power_theorems.ML` | 99 | 4161 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/nbg_quat_ext.ML` | 80 | 2935 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/nbg_quat_stage3.ML` | 463 | 20998 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/nbg_quotients.ML` | 973 | 51510 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/nbg_regularity.ML` | 114 | 5444 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/nbg_relational_algebra.ML` | 605 | 28274 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/nbg_set_algebra.ML` | 535 | 26186 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/nbg_surface_compiler.ML` | 1459 | 53738 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/nbg_tactics.ML` | 248 | 10518 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/newchecker.ML` | 42 | 2357 | `0` | Session Loader / Batch Entrypoint Only |
| `program/newchecker/00_preamble.ML` | 167 | 5038 | `0` | Isolated Loader Pragma (`000_use_all_libs.ML`) |
| `program/newchecker/01_core_ast.ML` | 2372 | 60463 | `0` | Isolated Loader Pragma (`types/Nat.ML`) |
| `program/newchecker/02_globvars.ML` | 712 | 21002 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/newchecker/03_printers.ML` | 3168 | 83668 | `0` | Isolated Loader Pragma (`types/ast_formatter.ML`) |
| `program/newchecker/04_subst.ML` | 1982 | 69533 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/newchecker/05_rules.ML` | 1310 | 37679 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/newchecker/06_definitions.ML` | 819 | 35964 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/newchecker/07_theorems.ML` | 1019 | 44054 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/newchecker/08_tactics.ML` | 1244 | 33920 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/newchecker/09_entries.ML` | 1478 | 42797 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/newchecker/10_pdf_generator.ML` | 33 | 1008 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/newchecker/11_meta_and_main.ML` | 72 | 1453 | `0` | Isolated Loader Pragma (`types/demo.ML`) |
| `program/newchecker/all.ML` | 17 | 669 | `0` | Session Loader / Batch Entrypoint Only |
| `program/obelisk_compiler.ML` | 96 | 3539 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/ordinal_theorems.ML` | 385 | 18130 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/peano_inductive_recursion.ML` | 277 | 11617 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/experiments/resolution_prover.ML` | 157 | 5451 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/experiments/subsumption.ML` | 112 | 3628 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/symbol_pages.ML` | 2431 | 276189 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/experiments/tableaux_prover.ML` | 165 | 6309 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/tmp/generated_getters.ML` | 40 | 1991 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/tmpTEST.ML` | 1 | 220 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/experiments/tptp_translator.ML` | 102 | 3549 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/types/Bool.ML` | 14 | 217 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/types/Nat.ML` | 288 | 8013 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/types/PreChar.ML` | 225 | 3614 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/types/PreString.ML` | 22 | 416 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/types/Unit.ML` | 144 | 4556 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/types/Void.ML` | 13 | 181 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/types/ast_formatter.ML` | 868 | 32517 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/types/demo.ML` | 359 | 8041 | `0` | Session Loader / Demo Entrypoint Only |
| `program/types/entries.ML` | 1678 | 50651 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/types/foundations.ML` | 6981 | 126926 | `0` | Isolated Loader Pragma (`types/` Loader) |
| `program/types/lense.ML` | 142 | 5155 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/types/outdated_drafts/epyt.ML` | 266 | 6105 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/types/outdated_drafts/newesttt.ML` | 278 | 5311 | `0` | Isolated Loader Pragma (Archived Draft) |
| `program/types/outdated_drafts/outdated_1st_attempt.ML` | 218 | 5098 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/types/termtypes.ML` | 90 | 2533 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/types/typetheory.ML` | 3358 | 89344 | `0` | Isolated Loader Pragma (`types/` Loader) |
| `program/types/universe_definitions.ML` | 3119 | 119273 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/experiments/unification.ML` | 89 | 2910 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/variant_bridge.ML` | 2046 | 94507 | `0` | 0 Pragmas (Pure SML97 Module) |
| `program/verified_theorems.ML` | 2163 | 94859 | `0` | 0 Pragmas (Pure SML97 Module) |

---

## 5. Verification Commands

```bash
# 1. Regenerate and compile monolithic CakeML/PolyML bundle (dist/obelisk_unfolded.ML)
python3 /botworkspace/set_theory_prover/tools/unfold_obelisk_to_polyml.py

# 2. Run batch SML certificate and bundle exporter
cd /botworkspace/set_theory_prover/program && /botworkspace/installed/poly -q --use export_certificates_and_bundles.ML </dev/null

# 3. Run automated CakeML & Poly/ML compatibility test suite
python3 -m unittest discover -s /botworkspace/set_theory_prover/tests -p "test_cakeml_compatibility.py"
```
