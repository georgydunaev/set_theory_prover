# Project Development Context (`set_theory_prover`)

> **Tier 0 Global Ruleset**: Read `/botworkspace/AGENTS.md`, `/botworkspace/FACTBOOK.md`, and `CAKEML_POLYML_GUIDE.md` first. Do not use Python (`python3` / `.py`) for kernel verification or page generation; all verification and generation are pure Standard ML (`poly`).

## 1. Fast Code Map & Exact File Index (Read This First to Avoid Scanning Large Files)

### A. `MKTD1-system` (`MKTD1-prover` / `MKTD1-theory` / `MKTD1-framework`)
Loaded via `cd /botworkspace/set_theory_prover/program && poly -q --use newchecker/all.ML </dev/null`:
- `program/newchecker/00_preamble.ML`: SML utilities, `Option`, ANSI colors, `testfun`.
- `program/newchecker/01_core_ast.ML`: Core algebraic datatypes (`Truth_p`, `Class_p`, `Prf_p`, `Stmt_p`), plus base `GlobVar` (`va, vb, vc, vA, vB, vC`, `cta, ctb, ctc, ctA, ctB, ctC`).
- `program/newchecker/02_globvars.ML`: Remaining `GlobVar` variables (`vd..vz`, `vD..vZ`, `ctd..ctz`, `ctD..ctZ`, Greek formula variables `valpha, vbeta, vgamma, vphi, vpsi, vchi`).
- `program/newchecker/03_printers.ML`: `dStr` printers for `Class.Expression`, `Truth.Expression`, `Stmt.Expression`.
- `program/newchecker/04_subst.ML`: `isFree` and `simSubst` capture-avoiding substitution engine.
- `program/newchecker/05_rules.ML`: Sequent inference rules (`Ident`, `Weak`, `InCtx`, `ImplR`, `ImplL`, `AndR`, `And1L`, `And2L`, `Or1R`, `Or2R`, `OrL`, `NegR`, `NegL`, `ForaR`, `ForaL`, `ExisR`, `ExisL`, `MP`, `Cut`, `ComprAx`, `EpsIndAx`, `PowSetAx`, `LeftInSoundAx`, `RightInSoundAx`, `HeredityAx`, `PairSetAx`, `SizeLimAx`, `OmegaSetAx`). **Note**: `EpsIndAx` at line 1265 (`(Pow(K) c= K) -> (V c= K)`) is non-negotiable and must never be modified.
- `program/newchecker/06_definitions.ML`: Opaque `KernelDefinitions :> KERNEL_DEFINITIONS` store (`new_pred_definition`, `new_class_definition`, `PKernelDef_prf`).
- `program/newchecker/07_theorems.ML`: `ThmWithPrf` (`Thm`), `derive`, `checkPlus`, `checkPipeline`, `slow_check`.
- `program/newchecker/08_tactics.ML`: Backward tactics, `SideCond` (`FFI`, `NFV`, `varIsOf`, `termIsOf`), `Entry` datatype.
- `program/newchecker/09_entries.ML`: Loads `types/universe_definitions.ML`, `types/foundations.ML`, `types/entries.ML`.
- `program/types/universe_definitions.ML`: All 57 conservative definitions (`PKernelDef_prf`) and machine-checked proofs for Grothendieck universes, ordinals, $U = V_{U \cap \mathrm{On}}$ (Section 11), Transfinite Recursion on $\mathrm{On}$ and $V_\alpha$ (Section 12), and Reduced Object-Level Variable Substitution `SubstVar(t, x, v)` (Section 13). See companion `program/types/universe_definitions.ML.dev.md` for line numbers and proof helpers.
- `program/types/def_generators.ML` (`DefGen`) & `program/types/def_generators_apply.ML` (`DefGenApplied`): derived-proof generators over `KernelDefinitions.def_cert` (`unfold`, `elem_iff`, `iff_trans`, `close_foralls`); no new rules. Membership theorems for all 16 comprehension definitions are generated and verified at load time. Plan: `docs/PLAN_3_DEFINITIONAL_CONGRUENCE_COMBINATORS.md` (#8078).
- `program/types/eq_subst.ML` (`EqSubst`): derived equality-substitution tactic (`eq_subst_fm`, `eq_subst_tm`) and generated definitional congruence (`congruence_thm`): 43 verified at load time, 26 blocked on the class-conditional / `exists!` kernel gap (see Plan 3 doc).
- `program/types/entries.ML` & `program/types/order_sec1.txt`..`order_sec5.txt`: Named catalog entry registry (`entry_registry`).

### B. `MKTD2-system` (`MKTD2-prover` / `MKTD2-theory` / `MKTD2-framework`)
- `program/dependent_syntax.ML`: Dependent type/term AST (`Term`: `Var`, `Const`, `Universe`, `TProp`, `TSet`, `TClass`, `TNat`, `Pi`, `Sigma`, `Id`, `Refine`, `Lam`, `App`, `Pair`, `Fst`, `Snd`, `Refl`, `NatRec`, `Let`).
- `program/dependent_eval.ML`: Capture-avoiding `subst`, 20,000-step fuel-bounded WHNF `eval`, de Bruijn `alphaEq`, structural definition unfolding `unfoldDefs` (including `Restrict`, `Sigma`, `PiModel`, `SubstVar`), and conversion checker `conv`.
- `program/dependent_typechecker.ML`: Bidirectional dependent type checker (`infer`, `check`, `checkDecl`).
- `program/verified_theorems.ML`: 233 machine-verified theorem records (`thm_01_A01`..`thm_233_reduced_var_subst_hit_and_miss`), automatically checked at load time against `DependentTypeChecker.check`.
- `program/nbg_compiler.ML`: Stage I/II formulas-as-types compiler (`NBGCompiler.Term`, `NBGCompiler.Type`, `NBGCompiler.Expr`, `typeCheckWithSortAndTheory`).
- `program/variant_bridge.ML`: Bidirectional translator between `MKTD1-theory` (`V1TheoremAnatomy`) and `MKTD2-theory` (`NBGCompiler.Type` / `Expr`) with architectural hypothesis suite `H1`–`H6`.

### C. Pure SML Generators (`obeliskproofassistant.github.io/generated/`)
- `program/html_generator.ML`, `program/symbol_pages.ML`, `program/nbg_html_generator.ML`, `program/export_theory_db.ML`.

---

## 2. Datatype-to-Display Correspondence (Every Displayed Entity Has an SML Datatype)
Every formula, token, entry, proof, and symbol table row displayed in the terminal or `generated/*.html` / `generated/*.txt` is backed by an explicit algebraic datatype in Standard ML:
1. **`MKTD1-system` Sequents, Formulas, Terms, and Proofs (`program/newchecker/01_core_ast.ML`)**:
   - Statements: `Stmt_p` (`ApStmt of Theory * Ctx * Fm`)
   - Formulas: `Truth_p` (`TpImpl`, `TpAnd`, `TpOr`, `TpNeg`, `TpIff`, `TpFora`, `TpExis`, `TpIn`, `TpSub`, `TpEq`, `TpSet`, `TpProper`, `TpTrans`, `TpOrd`, `TpSymbol`, `TpIFV`, `TpCtxIFV`, `TpFFI`, ...)
   - Class Expressions: `Class_p` (`CpEmptySet`, `CpSets`, `CpOn`, `CpOmega`, `CpKappa`, `CpPower`, `CpUnion`, `CpInter`, `CpBinUnion`, `CpBinInter`, `CpSingleton`, `CpUPair`, `CpDom`, `CpValOf`, `CpImage`, `CpSymbol`, ...)
   - Derivations: `Prf_p` (`PIdent_prf`, `PMP_prf`, `PImplR_prf`, `PForaR_prf`, `PComprAx_prf`, `PEpsIndAx_prf`, `PKernelDef_prf`, ...)
   - Catalog Entries & Side Conditions (`08_tactics.ML`): `datatype Entry_Sort = YEmp | YAxm | YDef | YThm | YRul`, `datatype SideCond = FFI of ... | NFV of ... | varIsOf of ... | termIsOf of ...`, `type Entry`.
2. **`MKTD2-system` Dependent Types & Proof Programs (`program/dependent_syntax.ML`, `program/nbg_compiler.ML`)**:
   - `DependentSyntax.Term`, `VerifiedTheorems.TheoremRecord`, `VerifiedTheorems.ProofKind = Derived | Definitional | Axiomatic`.
   - `NBGCompiler.Term`, `NBGCompiler.Type`, `NBGCompiler.Expr`, `VariantBridge.V1TheoremAnatomy`.
3. **Symbol Ontology & Multi-Format Table Rows (`ai_playground/symbol_ontology.ML`)**:
   - `MKTDVariant = MKTD1 | MKTD2`, `Metalevel = Metalevel0_ObjectFormula | Metalevel1_SideCondition`, `PrimType`, `TypeExpr`, `VariablePositionKind = VarPos_Binder | VarPos_Occurrence of VariableOccurrence`, `'Type ScopedTerm`, `'Type SymbolEssence`, `SymbolPageAllocation`.

---

## 3. Roadmap for Internalizing Metatheory into `MKTD1-theory` & Connecting `MKTD1`/`MKTD2`
1. **Stage 1 (Completed — Reduced 3-Argument Variable Substitution in `MKTD1-theory` & `MKTD2-theory`)**:
   - `DefReducedVarSubst` (`SubstVar(t, x, v)`) and `ThmReducedVarSubstLaws` (`thm_reduced_var_subst_laws` in `universe_definitions.ML` Section 13; `thm_233` in `verified_theorems.ML`; `proofReducedVarSubstHitAndMiss` in `variant_bridge.ML`) internalize atomic 3-argument variable substitution (`t` = what is substituted, `x` = instead of what, `v` = where) as an object inside `MKTD1-theory`.
2. **Stage 2 (Completed — Dependent $\Sigma$/$\Pi$ Family Class Model Bridges in `MKTD2-system`)**:
   - `thm_231_sigma_family_model_dependent_pair_bridge` and `thm_232_pi_family_model_dependent_product_bridge` in `verified_theorems.ML` connect class-membership proofs in the set-theoretic models `Sigma(B)` (`#DefSigmaModel`) and `PiModel(B)` (`#DefPiPredicateModel`) directly to dependent $\Sigma$-pair and $\Pi$-section proof objects in `MKTD2-system`.
3. **Stage 3 (Future Milestone — Structural Recursion on Dunaev-Tagged AST Codes in $V_\omega$)**:
   - Using `ThmTransfiniteRecursionEquation` (`3.96`) specialized to $\omega$ (or Dunaev list induction `#DefClassLists`) on Dunaev-tagged AST codes $\mathrm{Enc}(\varphi) \in V_\omega$, extend `SubstVar(t, x, v)` to full structural term/formula substitution $\mathrm{SubstFm}(\mathrm{Enc}(t), \mathrm{Enc}(x), \mathrm{Enc}(\varphi))$ and free-variable inspection $\mathrm{IFV}(\mathrm{Enc}(x), \mathrm{Enc}(\varphi))$ as internal class-functions of `MKTD1-theory`.

---

## 4. Pure SML Verification & Generation Commands
```bash
# 1. Verify all MKTD1-system definitions, proofs, and entries (Thm.checkPipeline + Thm.slow_check):
cd /botworkspace/set_theory_prover/program && poly -q --use newchecker/all.ML </dev/null

# 2. Verify all 236 MKTD2-system theorems and VariantBridge (H1-H6):
cd /botworkspace/set_theory_prover/program && poly -q --eval 'use "dependent_syntax.ML"; use "dependent_eval.ML"; use "dependent_typechecker.ML"; use "verified_theorems.ML"; use "nbg_compiler.ML"; use "variant_bridge.ML";' </dev/null

# 3. Verify polymorphic symbol ontology and 3-argument substitution invariants:
cd /botworkspace/set_theory_prover && poly -q --use ai_playground/test_symbol_ontology.ML </dev/null

# 4. Regenerate all HTML and plain-text outputs into obeliskproofassistant.github.io/generated/:
cd /botworkspace/set_theory_prover/program && poly -q --use export_theory_db.ML </dev/null
```
