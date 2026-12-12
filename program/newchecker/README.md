# Modular NewChecker Architecture (`program/newchecker/`)

This directory houses the decomposed, modular implementation of the Obelisk **MKTD1-system / MKTD1-prover** Sequent Calculus Kernel (`MKTD1-framework`, `MKTD1-theory`), originally authored as monolithic `program/newchecker.ML` (14,033 lines).

Decomposing `newchecker` into specialized files dramatically improves interactive development speed: instead of waiting 12+ seconds to evaluate all 14,000 lines (and running `demo.ML`), developers and agents can evaluate only the exact layers needed in under 0.5–1.5 seconds.

---

## Module Index & Layer Hierarchy

| File | Lines | Core Responsibilities & Components |
| :--- | :---: | :--- |
| `00_preamble.ML` | ~160 | Compiler pragmas (`reportUnreferencedIds`, `print_depth 1000`), color constants, error reporting (`excErr`, `runSafely`), and foundational library imports (`libs/000_use_all_libs.ML`). |
| `01_core_ast.ML` | ~2,370 | Core AST datatypes, sort constructors (`Truth`, `Class`, `Large_Obj`, `Small_Col`), de Bruijn bindings, `types/typetheory.ML`, `types/lense.ML`, `types/Nat.ML`, `types/Unit.ML`, and the delimited PDF generation source marker block (`(*** TO PDF PART BEGIN ***)` to `(*** TO PDF PART END ***)`). |
| `02_globvars.ML` | ~700 | Pre-instantiated object and class variables (`GlobVar`: `vx`, `vy`, `vz`, `vA`, `vB`, `vphi`, `vpsi`, `tA`, `tB`, etc.), sequent AST notation (`FormulaASCII`), and term constructor shortcuts. |
| `03_printers.ML` | ~3,160 | Comprehensive pretty-printer system (`dStr_init`, `dStr.state`), Unicode/LaTeX/ANSII term/formula formatters (`Truth_Expre_dStr`, `Class_Expre_dStr`, `TyVariable_Expre_dStr`), `signature Prnt`, `structure Assign1`, and `show` functions. |
| `04_subst.ML` | ~1,960 | Term paraphernalia: free-variable analysis (`isFree` across all expression sorts), capture-avoiding simultaneous substitution (`simSubst`), and alpha-equivalence checking (`alpha_eq`). |
| `05_rules.ML` | ~1,300 | Axiomatic foundation (A01–A13, NBG/MK axioms), Gentzen sequent inference rules (`Ident`, `Cut`, `Weakening`, `ImplL`, `ImplR`, `AndR`, `ForaR`, `ExisR`, etc.), and the 3-pass verification pipeline (`check`, `checkPlus`, `syntacticVerifyPass`, `typingVerifyPass`, `axiomDischargePass`, `checkPipeline`). Preserves Category B (Hilbert calculus transition). |
| `06_definitions.ML` | ~630 | HOL-inspired conservative definition registry (`signature KERNEL_DEFINITIONS`, `structure KernelDefinitions :> KERNEL_DEFINITIONS`). Enforces parameter matching, RHS closedness, and non-circularity. |
| `07_theorems.ML` | ~950 | Milner LCF theorem encapsulation (`signature THMS`, `structure ThmWithPrf`, `structure Thm`). Opaque sealing prevents forgery of `thm` values. Preserves Category C (`structure ThmWithoutPrf`). Named theorems (`name_theorem`, `PThm_prf`, #8220): a checked theorem cited by name, FACTBOOK section 3. Proof aliases (`alias`, `PAlias_prf`, `PSlot_prf`, `derive_in`): a derived rule used as one step, FACTBOOK section 3. |
| `08_tactics.ML` | ~1,240 | Backward proof tactics (`Ident_tac`, `Cut_tac`, `ImplR_tac`, `AndR_tac`, etc.), tacticals (`THEN`, `ORELSE`, `REPEAT`), interactive `GoalTree` proof calculus (`set_goal`, `ee`, `ss`, `get_thm`), and computable side-condition evaluator (`exception NoncomputableSideCondition`). |
| `09_entries.ML` | ~1,470 | Formal entity index definitions (`signature Entry`, `Sortnames`, `structure Entry`). Preserves Category A (Morse-Kelley + Tarski specification). |
| `10_pdf_generator.ML` | ~40 | PDF / LaTeX listing extraction engine (`copyContentBetweenMarkers`, `CONTENT.ML`). Scans code between `(*** TO PDF PART BEGIN ***)` and `(*** TO PDF PART END ***)` and processes `**L` / `L**` comments into LaTeX documentation. |
| `11_meta_and_main.ML` | ~70 | Metatheoretic helpers (`CMetaTruth_Expression`), universe constant `constV`, loads `types/demo.ML`, and defines `structure NewChecker = struct val main = ... end`. |
| `all.ML` | ~25 | Master loader executing `PolyML.use` on all 12 modules in strict topological sequence. |

---

## Fast Incremental Loading Recipes

When evaluating or testing specific features in Poly/ML, do **NOT** load the entire monolith or run `demo.ML`. Use one of the fast targeted recipes:

### 1. Expressions, Variables & AST Only (~0.3s)
```sml
PolyML.use "newchecker/00_preamble.ML";
PolyML.use "newchecker/01_core_ast.ML";
PolyML.use "newchecker/02_globvars.ML";
```

### 2. AST + Pretty-Printing (~0.6s)
```sml
PolyML.use "newchecker/00_preamble.ML";
PolyML.use "newchecker/01_core_ast.ML";
PolyML.use "newchecker/02_globvars.ML";
PolyML.use "newchecker/03_printers.ML";
```

### 3. Substitution & Free-Variable Checking (~0.9s)
```sml
PolyML.use "newchecker/00_preamble.ML";
PolyML.use "newchecker/01_core_ast.ML";
PolyML.use "newchecker/02_globvars.ML";
PolyML.use "newchecker/03_printers.ML";
PolyML.use "newchecker/04_subst.ML";
```

### 4. Conservative Definitions (`KernelDefinitions`) (~1.2s)
```sml
PolyML.use "newchecker/00_preamble.ML";
PolyML.use "newchecker/01_core_ast.ML";
PolyML.use "newchecker/02_globvars.ML";
PolyML.use "newchecker/03_printers.ML";
PolyML.use "newchecker/04_subst.ML";
PolyML.use "newchecker/05_rules.ML";
PolyML.use "newchecker/06_definitions.ML";
```

### 5. LCF Theorem Proving & Inference Rules (~1.5s)
```sml
PolyML.use "newchecker/00_preamble.ML";
PolyML.use "newchecker/01_core_ast.ML";
PolyML.use "newchecker/02_globvars.ML";
PolyML.use "newchecker/03_printers.ML";
PolyML.use "newchecker/04_subst.ML";
PolyML.use "newchecker/05_rules.ML";
PolyML.use "newchecker/06_definitions.ML";
PolyML.use "newchecker/07_theorems.ML";
```

### 6. Interactive Tactics & GoalTree Calculus (~1.8s)
```sml
PolyML.use "newchecker/00_preamble.ML";
PolyML.use "newchecker/01_core_ast.ML";
PolyML.use "newchecker/02_globvars.ML";
PolyML.use "newchecker/03_printers.ML";
PolyML.use "newchecker/04_subst.ML";
PolyML.use "newchecker/05_rules.ML";
PolyML.use "newchecker/06_definitions.ML";
PolyML.use "newchecker/07_theorems.ML";
PolyML.use "newchecker/08_tactics.ML";
```

### 7. PDF Extraction & Listing Generation (~0.2s)
```sml
PolyML.use "newchecker/10_pdf_generator.ML";
copyContentBetweenMarkers "newchecker/01_core_ast.ML";
```

---

## Backward Compatibility Guarantee

The top-level `program/newchecker.ML` remains available as an umbrella entrypoint:
```sml
val _ = PolyML.use "newchecker/all.ML";
structure NewChecker = struct val main = NewChecker.main; end;
```
Existing scripts and web generators (such as `program/site/MKTD1_html_generator.ML`) that invoke `use "newchecker.ML";` continue to function identically with zero breaking changes.
