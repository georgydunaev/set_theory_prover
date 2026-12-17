# Plan 1: Single-Source Algebraic Symbol Specification (`SymbolSpec`) & Elimination of Parallel Lookup Tables

> [!IMPORTANT]
> **Core Principle (Lossless Knowledge Compression)**: Instead of memorizing a symbol's metadata across four separate 95-entry tables in [symbol_pages.ML](file:///botworkspace/set_theory_prover/program/mktd1/site/symbol_pages.ML) and [MKTD1_html_generator.ML](file:///botworkspace/set_theory_prover/program/mktd1/site/MKTD1_html_generator.ML), define a single algebraic datatype `SymbolSpec` in SML from which all five projections (4-stage SML AST constructors, syntactic/semantic signature, constructor arguments, binder status, and HoTT-style formation rule) are **computed algorithmically**.

---

## 1. Problem Diagnosis: Why Memorized Parallel Tables Cause Contradictions

Currently, every symbol in `MKTD1-system` and `MKTD3-system` is specified up to **four times by hand**:
1. `utf8_operators` / `word_symbols` in [MKTD1_html_generator.ML](file:///botworkspace/set_theory_prover/program/mktd1/site/MKTD1_html_generator.ML#L490-L706) (maps surface token $\to$ `slug`, tooltip `title`, and LaTeX token).
2. `personal_symbol_pages` in [symbol_pages.ML](file:///botworkspace/set_theory_prover/program/mktd1/site/symbol_pages.ML#L680-L1329) (maps `slug` $\to$ Unicode, LaTeX, title, category, `sig_str`, summary, prose, related entries).
3. `symbol_page_kernel_metadata` in [symbol_pages.ML](file:///botworkspace/set_theory_prover/program/mktd1/site/symbol_pages.ML#L1332-L2082) (maps `slug` $\to$ `ast_ctor`, `ctor_args`, `binder_status`, `wanted_titles`).
4. `symbol_formation_rule_info` in [symbol_pages.ML](file:///botworkspace/set_theory_prover/program/mktd1/site/symbol_pages.ML#L2265-L2460) (maps `slug` $\to$ `form_id` and formation rule string).

Whenever a convention changes (e.g., variable typing `x : Variable`, 3-argument `Fm.FFI(t, x, 𝛗)`, or HoTT-style formation rules), any hand-written string in one table can drift out of sync with the others.

---

## 2. Target Architecture: One `SymbolSpec` Record + Five Pure Projection Algorithms

```mermaid
flowchart TD
    Spec["Single Algebraic Record: SymbolSpec\n(slug, stem, sort_family, fixity, params, res_sort, defining_laws)"]
    Spec --> P1["project_four_stage_ctors\nStage 1a (Cp*/Tp*) | Stage 1b (CH*/HP*) | Stage 1c (C*/F*) | Stage 2 (*Term)"]
    Spec --> P2["project_signature\nSyntactic Signature (.Expression) & Semantic Signature (Level 0)"]
    Spec --> P3["project_ctor_args\nNumbered Constructor Arguments with VariablePos (Binder vs Occurrence)"]
    Spec --> P4["project_binder_status\nDerived strictly from whether any param has VarPos_Binder"]
    Spec --> P5["project_hott_formation_rule\nHoTT Book Appendix A.2 Formation Rule (0-ary empty premise, n-ary, or hypothetical binder)"]
    Spec --> P6["project_linkifier_entry\nTooltip title, href, LaTeX token, and ANSII token for MKTD1_html_generator.ML"]
```

### 2.1 SML Datatype Specification (`program/mktd1/site/symbol_ontology_registry.ML`)

```sml
datatype SortFamily =
    FamClass          (* Class / Class_p / CH* / C* *)
  | FamTruth          (* Bool / Fm / Truth_p / HP* / F* *)
  | FamStmt           (* Stmt / Stmt_p / HA / ApStmt *)
  | FamCtx            (* Ctx / Ctx_p / XCtx *)
  | FamTheory         (* Theory / Theory_p / HI / Ip* *)
  | FamPrf            (* Prf / Prf_p / P*_prf *)
  | FamType           (* UCol / Huge_Col / MKTD3 Type *)
  | FamMeta           (* Reflection / Hygiene / Delimiter *)

datatype ParamRole =
    ParamSubterm of string * string                (* (arg_name, arg_sort) *)
  | ParamBoundVar of string * string * string      (* (var_name, dom_sort, body_name) *)

datatype SurfaceSyntax =
    SynNullary of string                           (* e.g. "∅", "⊤", "On", "ω" *)
  | SynPrefixApp of string                         (* e.g. "𝒫(K)", "Dom(F)", "Fm.FFI(t, x, 𝛗)" *)
  | SynPrefixJuxt of string                        (* e.g. "(¬𝛂)", "(⋃X)", "(⋂X)" *)
  | SynPostfixWord of string                       (* e.g. "(X set)", "(F class-function)" *)
  | SynInfix of string                             (* e.g. "(A ∪ B)", "(x ∈ Y)", "(𝛂 ⟶ 𝛃)" *)
  | SynMixfix of string list                       (* e.g. ["{", ", ", "}"], ["IF ", " THEN ", " ELSE ", " FI"] *)
  | SynTypedBinder of string                       (* e.g. "(∀(x : A)𝛗)", "(∃(x : A)𝛗)" *)
  | SynClassBinder of string * string * string     (* e.g. ("{", " : Class | ", "}"), ("(ι(", " : Class)", ")") *)
```

### 2.2 The Five Pure Projection Functions

1. **`project_four_stage_ctors (spec : SymbolSpec) : string`**:
   - Uses `FamClass` / `FamTruth` and `stem` to compute `Cp<Stem>` $\to$ `CH<Stem>` $\to$ `C<Stem>` / `C<Stem>_<ArgTypes>_Class_Expression` (or `Tp<Stem>` $\to$ `HP<Stem>` $\to$ `F<Stem>` / `F<Stem>_<ArgTypes>_Truth_Expression`), matching [01_core_ast.ML](file:///botworkspace/set_theory_prover/program/mktd1/kernel/01_core_ast.ML) and [02_globvars.ML](file:///botworkspace/set_theory_prover/program/mktd1/kernel/02_globvars.ML).
2. **`project_signature (spec : SymbolSpec) : string`**:
   - Computes both the Metalevel-1 syntactic signature (`Class.Expression × Class.Expression → Fm`) and the Level-0 semantic signature (`Class × Class → Bool`) from `params` and `res_sort`.
3. **`project_ctor_args (spec : SymbolSpec) : string`**:
   - Formats `1. <name> : <sort>; 2. ...` directly from `params` (and if internal SML constructor order differs from surface order, as in `TpFFI(𝛗, t, x)` vs. `Fm.FFI(t, x, 𝛗)`, states the explicit permutation in the `SymbolSpec` record).
4. **`project_binder_status (spec : SymbolSpec) : string`**:
   - Checks `List.exists is_bound_var (#params spec)`. If `true`, emits `"YES — Variable-Binding ..."`; if `false`, emits `"No — <arity>-ary <fixity> ..."`. Never duplicates the signature.
5. **`project_hott_formation_rule (spec : SymbolSpec) : string * string`**:
   - Computes `(form_id, rule_str)` using `mk_form_nullary`, `mk_form_unary`, `mk_form_binary`, `mk_form_ternary`, `mk_form_class_binder`, or `mk_form_typed_binder` directly from `#params spec`, `#syntax spec`, and `#res_sort spec`.

---

## 3. Execution Steps & Verification

1. **Step 1.1**: Create `/botworkspace/set_theory_prover/program/mktd1/site/symbol_ontology_registry.ML` defining `SymbolSpec` and the 5 pure projection functions.
2. **Step 1.2**: Migrate the 95 entries in [symbol_pages.ML](file:///botworkspace/set_theory_prover/program/mktd1/site/symbol_pages.ML) so `symbol_page_kernel_metadata`, `symbol_formation_rule_info`, and `personal_symbol_pages` read their structural fields from `SymbolSpec` instead of maintaining 3 separate `case slug of` tables.
3. **Step 1.3**: Add a build-time invariant check `verify_symbol_ontology_consistency ()` in `symbol_pages.ML` that verifies every symbol page's signature, arity, binder status, and formation rule premises/conclusion are mutually consistent.
4. **Step 1.4**: Run `bash tools/export_site.sh` and `python3 tools/kernel_integrity_gate.py`, then commit atomically.
