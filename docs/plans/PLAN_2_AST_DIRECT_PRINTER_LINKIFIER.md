# Plan 2: Direct AST-to-Linked-(Unicode, LaTeX, ANSII) Renderer via Precedence & Fixity Tables

> [!IMPORTANT]
> **Core Principle (Decouple AST Structure from Surface Re-Parsing)**: Instead of printing an SML AST to a flat string in [03_printers.ML](file:///botworkspace/set_theory_prover/program/newchecker/03_printers.ML) and then re-scanning that string character-by-character in [MKTD1_html_generator.ML](file:///botworkspace/set_theory_prover/program/site/MKTD1_html_generator.ML) to guess bracket kinds, variable sorts, and operator links, drive all three output formats (`Unicode HTML`, `LaTeX MathJax`, `ANSII HTML`) from a single structural AST printer parameterized by an operator-precedence/fixity table.

---

## 1. Problem Diagnosis: Why String Re-Parsing Is Fragile

In the current pipeline:
1. [03_printers.ML](file:///botworkspace/set_theory_prover/program/newchecker/03_printers.ML) converts `Truth.Expression` / `Class.Expression` ASTs into ANSI-colored Unicode strings (`dStr`).
2. [MKTD1_html_generator.ML](file:///botworkspace/set_theory_prover/program/site/MKTD1_html_generator.ML) then runs three separate character-by-character scanners (`linkify_unicode_html_base`, `linkify_ansii_html_base`, `to_latex_linked_base`) that heuristically re-parse `{ ... }`, `[ ... ]`, `|`, variable names, and infix operators from the flat string.
3. Because the flat string has already forgotten the AST constructor (`CpKappa` vs. `CpSingleton` vs. `CpUPair`, or `VarPos_Binder` vs. `BoundVarOccurrence` vs. `FreeVarOccurrence`), `MKTD1_html_generator.ML` has to maintain complex lookahead scanners (`scan_brace_kind`, `scan_square_kind`, `infer_variable_sort`).

---

## 2. Target Architecture: Structural AST Multi-Renderer (`ast_linked_printer.ML`)

```mermaid
flowchart LR
    AST["Typed Kernel AST\n(Class.Expression / Truth.Expression / Stmt.Expression)"]
    Table["Operator Fixity & Link Table\n(SymbolSpec Registry)"]
    AST --> Renderer["Structural AST Multi-Renderer\nrender_ast : TargetFormat -> Env -> AST -> string"]
    Table --> Renderer
    Renderer --> Uni["Linked Unicode HTML\n(exact binder/bound/free tooltips)"]
    Renderer --> Ltx["Linked MathJax LaTeX\n(\\href{...}{...} per AST token)"]
    Renderer --> Ans["Linked ANSII HTML\n(mandatory spaces around binary infix ops)"]
```

### 2.1 Key Properties Exploited by the Algorithm

1. **Exact Binder vs. Bound vs. Free Variable Classification without Heuristics**:
   - During recursive AST traversal of `TyBound_id (TyVariable_id (x, A), body)` or `LBound_id (LVariable_id x, body)`:
     - At the binding site `x`, the printer is *structurally* at `VarPos_Binder` with known domain sort `A`.
     - Inside `body`, `x` is added to the bound-variable environment `env : (string * string) list`, so every occurrence of `x` in `body` is known to be a `BoundVarOccurrence` of sort `A`, while any variable not in `env` is a `FreeVarOccurrence`.
2. **Exact Bracket & Delimiter Disambiguation without Lookahead**:
   - `CpKappa` directly emitscomprehension braces `{`, `|`, `}` linked to `symbols/class-comprehension.html`.
   - `CpSingleton` directly emits `{`, `}` linked to `symbols/singleton-op.html`.
   - `CpUPair` directly emits `{`, `,`, `}` linked to `symbols/upair-op.html`.
   - `CpCard` directly emits `|`, `|` linked to `symbols/card-op.html`.
   - `CpImage` directly emits `[`, `]` linked to `symbols/image-op.html`.
3. **Mandatory Parenthesization & ANSII Spacing from One Fixity Rule**:
   - Every binary infix operator `(op_sym, prec, assoc)` uses a single parenthesization predicate `needs_parens (parent_prec, child_prec, side)` and, in `TargetANSII`, automatically pads binary infix operators with `" " ^ ansii_op ^ " "` (satisfying User Directive #17 by construction).

---

## 3. Execution Steps & Verification

1. **Step 2.1**: Create `/botworkspace/set_theory_prover/program/site/ast_linked_printer.ML` implementing `TargetFormat = FmtUnicodeHtml | FmtLatexLinked | FmtAnsiiHtml` over `Class.Expression`, `Truth.Expression`, `Stmt.Expression`, and `SideCond`.
2. **Step 2.2**: Verify equivalence against all 111 `MKTD1` entries (`1.01`–`5.02`) and all 16 formation rules (`F.01`–`F.16`), ensuring every token is clickable and `strip_html_tags` matches `clean_plain_text` 1-to-1.
3. **Step 2.3**: Switch `render_entry_row_ctx` in [MKTD1_html_generator.ML](file:///botworkspace/set_theory_prover/program/site/MKTD1_html_generator.ML) to use the structural AST renderer as primary while keeping the string linkifier only as a fallback for raw prose snippets.
4. **Step 2.4**: Run `export_MKTD{1,2,3}.ML` and `kernel_integrity_gate.py`, and commit atomically.
