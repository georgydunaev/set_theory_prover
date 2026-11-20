# AI Playground: Algebraic Datatype Ontology (`ai_playground/`)

See `/botworkspace/AGENTS.md`, `/botworkspace/FACTBOOK.md`, and `/hostramdisk/set_theory_prover/PROJECT.dev.md`.

## Purpose (`[WHY]`)

In `program/html_generator.ML` and `program/symbol_pages.ML`, symbols, types, and personal symbol pages were historically stored as ad-hoc positional tuples of strings (e.g., `string * string * string * string` or 10-element tuples). Positional string tuples obscure what an entity mathematically **is** and make it easy for an agent to confuse:
- a semantic object (`Class`, `Bool`, `Type`) with a syntactic variable (`Fact 1`),
- the 8 distinct variable sorts (`Fact 2`),
- a binder occurrence at a binding site (`Bound class variable x (binder)`) with a bound usage occurrence or free occurrence (`Fact 3`),
- metalevel `0` (`+0` formula) vs. metalevel `1` (`+1` side condition) (`Fact 4`),
- dedicated personal symbol pages vs. the two explicit exceptions (`DualSymbolPage` and `AlphabetVariablePage`, `Fact 6`),
- type-qualified hygiene predicates (`Fm.IFV`, `Ctx.IFV`, `Fm.FFI`, `Fact 8`).

`ai_playground/symbol_ontology.ML` defines explicit Standard ML (SML'97) algebraic `datatype`s in an isolated folder first, so both humans and AI agents have a crystal-clear, compiler-checked definition of what a symbol, variable sort, binder, hygiene operator, reflection operator, and page target actually are—and so HTML, LaTeX, ANSII, Plain-Text, Markdown, and JSON can be generated directly by pattern matching over those datatypes.

## Files

- `symbol_ontology.ML` — Pure SML'97 structure `SymbolOntology` defining:
  - `datatype SystemVariant` (`MKTD1_SequentCalculus | MKTD2_DependentTypes | SharedMKTD`)
  - `datatype Metalevel` (`Metalevel0_ObjectFormula | Metalevel1_SideCondition`)
  - `datatype VariableSort` (all 8 sorts from `FACTBOOK.md` Fact 2)
  - `datatype VariableOccurrence = BoundVarOccurrence | FreeVarOccurrence` and `datatype VariablePositionKind = VarPos_Binder | VarPos_Occurrence of VariableOccurrence` (Fact 3: a binder of a variable is NOT an occurrence of that variable, even though it looks like a bound variable, and works in the opposite direction by admitting meaning-preserving capture-avoiding $\alpha$-renaming via `alpha_rename_binder`)
  - `datatype BinderKind`, `datatype HygieneSortQualifier`, `datatype HygieneOperatorKind` (Fact 8), `datatype ReflectionOperatorKind`, `datatype ConditionalKind`
  - `datatype SymbolPageAllocation` (`DedicatedPersonalPage | DualSymbolPage | AlphabetVariablePage`, Fact 6)
  - `datatype SymbolEssence` and `type SymbolDef`
  - Executable Factbook invariant checkers (`verify_all_invariants`) and multi-format generators (`render_symbol_plain_text`, `render_symbol_markdown`, `render_symbol_html_row`, `render_symbol_json`).
- `test_symbol_ontology.ML` — Standalone Poly/ML verification suite testing all Factbook invariants and multi-format generation.

## Verification Command

```bash
poly -q --use /hostramdisk/set_theory_prover/ai_playground/test_symbol_ontology.ML </dev/null
```
