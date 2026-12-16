# MKTD3-System and MKTD3-Theory Index

## 1. Strict MKTD1 and MKTD3 Nomenclature and Architectural Scope

Across the Obelisk Proof Assistant ecosystem in `/botworkspace/set_theory_prover`, two distinct foundational paradigms co-exist over Morse-Kelley class theory with Tarski universes and Dunaev tagged ordered pairs, governed by strict three-level taxonomy (Fact 14 and User Directive #19):

1. **Logical Frameworks**:
   - `MKTD1-framework`: Stratified axiomatic sequent-calculus framework with explicit syntax sorts (`Class.Expression`, `Truth.Expression` / `Fm`, `Ctx`, `Theory`, `Stmt`, `Prf`).
   - `MKTD3-framework`: Intensional Martin-Lof / Curry-Howard dependent type framework where formulas are types (`Type`) and proofs are lambda-terms (`Expr` / `Term`).
2. **Proof Assistant Systems / Provers**:
   - `MKTD1-system` / `MKTD1-prover`: Implemented in `program/mktd1/kernel/` (`00_preamble.ML` through `11_meta_and_main.ML` and `all.ML`), `program/mktd1/main/newchecker.ML`, `program/mktd1/kernel/typetheory.ML`, `program/mktd1/library/foundations.ML`, and `program/mktd1/library/universe_definitions.ML`.
   - `MKTD3-system` / `MKTD3-prover`: Implemented in `program/mktd3/nbg/nbg_compiler.ML`, `program/mktd3/nbg/nbg_surface_compiler.ML`, `program/mktd3/kernel/dependent_syntax.ML`, `program/mktd3/kernel/dependent_eval.ML`, `program/mktd3/kernel/dependent_typechecker.ML`, `program/experiments/lcf.ML`, `program/mktd3/library/verified_theorems.ML`, `program/mktd3/site/MKTD3_html_generator.ML`, and `.nbg` surface proof libraries.
3. **Foundational Theories**:
   - `MKTD1-theory`: Classical deductive sequent theory with primitive judgment `Gamma |- phi` (`Stmt = Theory * Ctx * Fm`) and conservative definition store `KernelDefinitions :> KERNEL_DEFINITIONS` (`PKernelDef_prf`).
   - `MKTD3-theory`: Dependent type theory of classes with primitive judgment `p : A`, decidable conversion (`convType` / Normalization-by-Evaluation), and comprehension stratification (`NBG_Predicative` vs `MK_Impredicative` vs `MK_TarskiUniverses` vs `StageIII_MetaQuotation`).

All Standard ML modules in `MKTD3-system` conform to Dual CakeML (`v2000+`) and Poly/ML (`v5.7.1+`) portability (User Directive #16), with zero raw non-ASCII bytes in SML sources and strict separation between syntactic class expressions (`Class_Expre` / `NBGCompiler.Term`) and semantic classes (`Fact 1`, `Fact 2`, and the Off-by-One invariant).

---

## 2. Core MKTD3-System Kernel and Compiler Modules

| Module Path | Structure Name | Role in MKTD3-System and MKTD3-Theory |
| :--- | :--- | :--- |
| `program/experiments/lcf.ML` | `LCF :> LCF_KERNEL` | Sealed Milner-style LCF kernel encapsulating abstract type `thm` (`Sequent of Term list * Term`) with closed inference rules (`assume`, `implies_intr`, `implies_elim`, `forall_intr`, `forall_elim`, `refl`, `subst`, `beta_conv`, `nbg_compr`, `nbg_ext`, `nbg_limitation_of_size`). |
| `program/mktd3/kernel/dependent_syntax.ML` | `DependentSyntax` | AST definitions (`Term`, `Context`) for the dependent lambda calculus (`Universe`, `TProp`, `TSet`, `TClass`, `TNat`, `Var`, `Const`, `NatLit`, `Succ`, `Pi`, `Sigma`, `Id`, `Lam`, `App`, `Pair`, `Fst`, `Snd`, `Refl`, `Transport`, `NatRec`, `Let`, `FunDecl`, and the finite data `TSum`, `InL`, `InR`, `SumRec`, `TList`, `Nil`, `Cons`, `ListRec`, `TTree`, `Leaf`, `Branch`, `TreeRec`; the only eliminator for `Id` is `Transport` into `Prop`). |
| `program/mktd3/kernel/dependent_eval.ML` | `DependentEval` | Fuel-bounded evaluator (`eval`, `conv`, `subst`): beta reduction, projections, `NatRec`, `Let`, limited eta, and hard-wired definition unfoldings (see `docs/models/mktd3_model.tex`, M1 and M5). |
| `program/mktd3/kernel/dependent_typechecker.ML` | `DependentTypeChecker` | Bidirectional dependent type checker (`infer`, `check`) verifying that every `MKTD3-theory` theorem program inhabits its declared type specification. |
| `program/mktd3/library/verified_theorems.ML` | `VerifiedTheorems` | Index of the `MKTD3-theory` records, each type-checked at load time (counts: `countProofKinds()`, printed by `tools/verify_kernels.sh` step 3), enforcing exhaustive classification of postulate witnesses (`countProofKinds()`, `unclassifiedWitnesses()`) and of every context postulate (`mktdAxiomTable`, `mktd3PostulateTable`, `eliminablePostulates`; #8114). |
| `program/mktd3/nbg/nbg_compiler.ML` | `NBGCompiler` | Curry-Howard compiler and type checker (`typeCheckWithSortAndTheory`) for `MKTD3-theory`, featuring Dunaev tagged ordered pairs (`CDOPair`, `EAxDOPairProj`), decidable side conditions (`check_nfv`, `check_ffi`, `isPredicativeFormula`), and 3-strategy printers (`StratLatex`, `StratUnicode`, `StratAscii`). |
| `program/mktd3/nbg/nbg_surface_compiler.ML` | `NBGSurfaceCompiler` | Lexer, parser, and elaborator (`compileSurfaceFile`, `compileFile`) for `.nbg` files supporting `ProofsOf(<| phi |>)`, parenthesized inline typing `(t : T)`, and deterministic rejection of uninhabited false MK/NBG formulas. |
| `program/bridge/variant_bridge.ML` | `VariantBridge` | Dual-semantics engine (`Enc`, `Dec`, `Emb` vs `<|...|>`, `[|...|]`), 7-part Option B `Stmt` anatomy renderer, `PKernelDef_prf` unfolder, and bidirectional translation functor between `MKTD1-system` and `MKTD3-system`. |

---

## 3. Epistemic Classification of the Records in `program/mktd3/library/verified_theorems.ML`

In `VerifiedTheorems` (`program/mktd3/library/verified_theorems.ML`), every entry is classified by `proofKind : TheoremRecord -> ProofKind` into one of three disjoint epistemic categories (`countProofKinds()`):
- **Derived**: lambda-term proof programs (`Lam`, `App`, `Pair`, `Fst`, `Snd`, `Refl`, `NatRec`, `Let`) checked by `DependentTypeChecker.check` against the global context of postulates.
- **Definitional**: conservative language definitions: the records listed in `definitionalTheoremNames` (`def_is_set`, `def_ord`, `def_empty_set`, ...) and records proved by `def_dunaev_opair_witness`.
- **Axiomatic**: the class-theory axioms that `MKTD3-theory` postulates, listed once in `mktdAxiomTable` with their MKTD1 entries (`axm_extensionality`, `axm_heredity`, `axm_exponent`, `axm_regularity`, `axm_omega_set`, `axm_tarski_universes`, `axm_global_choice`; report: `docs/MKTD3_AXIOM_FOOTPRINT.txt`). A `plan_` postulate is refused at load time (#8114).

### Summary by Mathematical Domain

1. **Propositional, First-Order, and Classical Logic (`thm_01_A01` .. `thm_20_exists_intro`)**:
   - `20` `Derived` constructive and classical combinators (`thm_a01` through `thm_a12`, `thm_identity`, `thm_modus_ponens`, `thm_transitivity`, `thm_and_comm`, `thm_contraposition`, `thm_d01`, `thm_forall_inst`, `thm_exists_intro`), plus explicit eta-reduction equivalence witnesses (`thm_03_A03_eta`, `thm_03_A03_eta_equiv`).
2. **Foundational Class Theory, Subclasses, and Dunaev Pairs (`def_21_is_set` .. `def_36_relational_func`)**:
   - `8` `Definitional` records (`def_is_set`, `def_is_proper`, `def_empty_set`, `def_universal_class`, `def_subclass`, `def_ord`, `def_dunaev_opair`, `def_relational_func`), `5` `Axiomatic` records (`axm_extensionality`, `axm_heredity`, `axm_exponent`, `axm_regularity`, `axm_global_choice`), and `3` `Derived` theorems (`thm_emptyset_is_subclass`, `thm_subset_refl`, `thm_subset_trans`).
3. **Peano Arithmetic, Ordinals, Omega, Cardinals, and Tarski Universes (`thm_37_zero_is_nat` .. `axm_55_tarski_universes`)**:
   - `2` `Definitional` records (`def_omega`, `def_is_card`), `2` `Axiomatic` records (`axm_omega_set`, `axm_tarski_universes`), and `15` `Derived` theorems (`thm_zero_is_nat`, `thm_succ_preserves_nat`, `thm_zero_not_succ`, `thm_succ_injective`, `thm_add_zero_left`, `thm_mathematical_induction`, `thm_v_ind`, `thm_omega_ind`, `thm_tr_omega`, `thm_ord_omega`, `thm_omega_in_on`, `thm_on_ind`, `thm_omega_card`, `thm_on_card`, `thm_v_not_card`).
4. **Boolean Class Algebra, Russell Paradox, Dunaev Pair Injectivity, and Dependent Model Theory (`def_56_binary_union` .. `thm_100_inter_subset_both`)**:
   - `6` `Definitional` records (`def_binary_union`, `def_binary_inter`, `def_unary_union`, `def_unary_inter`, `def_singleton`, `def_upair`) and `39` `Derived` theorems:
     - `thm_62_russell_class_not_set`: Constructive refutation of `Set(R)` for Russell's class via diagonalization.
     - `thm_63_dunaev_tagged_pair_proj` & `thm_64_dunaev_pair_injectivity`: Projections and injectivity of Dunaev tagged ordered pairs `[A, B]_D` on arbitrary classes without Kuratowski `SetSort` restrictions.
     - `thm_65_empty_set_elim` .. `thm_80_inter_set_left`: Universal class `V` membership characterizations, `Power(omega)` sethood, singleton/unordered-pair introductions, binary union/intersection inclusions, idempotence, and heredity-derived set preservation (`Set(A) |- Set(BinInter(A, B))`).
     - `thm_81_semi_singleton_sub_char` .. `thm_89_dunaev_pair_snd_beta`: Dependent family evaluation, `Sigma` and `Pi` model projections, `IfDep` true/false computational branch reductions, 4-layer metalevel model stratification transitivity (`Model(W) c= Model(Q) c= Model(T) c= Model(F)`), and computational beta-reductions.
     - `thm_90_singleton_elem_eq` .. `thm_100_inter_subset_both`: Singleton membership uniqueness, singleton-to-pair inclusions, `BinInter(A, B) c= BinUnion(A, B)`, right-hand intersection sethood (`Set(B) |- Set(BinInter(A, B))`), folded `Subset(EmptySet, X)`, subclass antisymmetry via extensionality, `Subset(A, V)` criterion, `Singleton(a) in V`, `Power(omega) in V`, and greatest-lower-bound pairing for `BinInter`.

---

## 4. Bidirectional Bridge Between `MKTD1-System` and `MKTD3-System` (`program/bridge/variant_bridge.ML`)

`VariantBridge` (`program/bridge/variant_bridge.ML`) connects `MKTD3-system` (`NBGCompiler.Term`, `NBGCompiler.Type`, `NBGCompiler.Expr`) and `MKTD1-system` (`V1ClassTerm`, `V1Fm`, `V1TheoremAnatomy` in 7-part Option B `Stmt = Theory * Ctx * Fm` form):

### 4.1 Core Translation Functions
- `translateTermV2ToV1` and `translateTermV1ToV2`: Bidirectional translation of class terms preserving class comprehension `{ x | phi(x) }`, choice `(eps x. phi(x))`, definite description `(iota x. phi(x))`, Dunaev tagged pairs `[A, B]_D` and projections `pr1`/`pr2`, `V`, `On`, `omega`, and `emptyset`.
- `translateTypeV2ToV1Fm` and `translateFmV1ToV2Type`: Bidirectional translation between `MKTD3-theory` Curry-Howard types (`TArrow`, `TProd`, `TOr`, `TPi`, `TSigma`, `TUniverse`, `TTrans`, `THereditary`, `TPowerful`, `TPairful`, `TTight`) and `MKTD1-theory` formulas (`V1FImp`, `V1FAnd`, `V1FOr`, `V1FForall`, `V1FExists`, `V1FUniverse`, etc.), including beta-reduction of semantic predicate embeddings `Emb(T)(c)`.
- `translateExprV2ToV1Anatomy` and `translateAnatomyV1ToV2`: Type-checks an `MKTD3-system` proof expression `prf : Expr`, extracts leading universal quantifiers as explicit `MKTD1-system` schematic parameters, constructs the 7-part Option B `Stmt` anatomy (`fm_*`, `ctx_*`, `theory_*`, `thm_*`, `prf_*`, `ProofsOf(Enc(...))`, `Theorems`), and verifies round-trip alpha-beta convertibility (`convType`).
- `unfoldPKernelDefV1`, `unfoldPKernelDefV2`, and `translatePKernelDefToAnatomy`: Unfolds opaque `MKTD1-system` `PKernelDef_prf(name, vars)` definition certificates into both `MKTD1-theory` formulas and `MKTD3-theory` types and pairs them with constructive `MKTD3-system` equivalence proofs.

### 4.2 Bridged Index Suites in `VariantBridge`
1. **7 Canonical Axiom Schemata (`buildAllCanonicalAxioms`)**:
   - `ax_A1`, `ax_A2`, `ax_A3`, `ax_A4`, `ax_A5` (with computable `SCFreshVar("x", "alpha")`), `axm_extensionality`, `ax_comprehension`.
2. **22 Core Constructive Bridged Theorems (`buildAllBridgedTheorems`)**:
   - `21` predicative theorems in `NBG_Predicative` (`russell_not_set_constructive`, `russell_proper`, `empty_class_no_elements`, `empty_subset_every_class`, `universal_class_char`, `cantor_diagonal`, `dunaev_pair_proj`, `dunaev_pair_injective`, `bin_inter_comm`, `bin_union_comm`, `eq_sym`, `eq_trans`, `quantifier_swap`, `self_in_singleton`, `self_in_succ`, `sub_succ_heredity`, `subclass_antisym`, `empty_set_unique`, `bin_inter_sub_left`, `bin_inter_sub_right`, `bin_union_sub_left`) and `1` impredicative theorem in `MK_Impredicative` (`mk_impredicative_big_inter`).
3. **Grothendieck Universe and Opaque `PKernelDef_prf` Bridge (`buildUniverseBridgedTheorems`)**:
   - Bridges `def_transitive_class`, `def_hereditary_class`, `def_powerful_class`, `def_pairful_class`, `def_tight_class`, `def_class_universe`, `def_universe`, and Theorem `thm_universal_class_is_class_universe` (`universal_class_is_class_universe` : `(V class-universe)`, assembled from constructive `MKTD3-system` proofs `proofUnivIsTransitive`, `proofUnivIsPowerful`, `proofUnivIsPairful`, `proofOmegaInUniv`, and universe axioms).
4. **6 Self-Critical Architectural Hypotheses (`ArchitecturalHypotheses.runAllHypotheses`)**:
   - `H1_DecoupledBracketsSafety`: Verifies `Set(Enc(s)) = true` while `Set([|X|]) = false` and `Set(V) = false`.
   - `H2_SortSafeDecodeRoundTrip`: Verifies `Dec(Enc(s), T) = SOME s` iff `s` has sort `T`, blocking cross-sort decoding.
   - `H3_NBGvsMKComprehensionSeparation`: Verifies impredicative comprehension is accepted in `MK_Impredicative` and rejected in `NBG_Predicative`.
   - `H4_BidirectionalBridgeIsomorphism`: Verifies all 22 bridged theorems round-trip between `MKTD3-system` and `MKTD1-system`.
   - `H5_SemanticPredicateNoParadox`: Verifies `Emb(Class)(V) = \top` and `Emb(Set)(R) = Set(R)` without forming a class of all classes.
   - `H6_UniverseAndPKernelDefBridge`: Verifies bidirectional unfolding and kernel verification of Grothendieck universe definitions and `(V class-universe)`, plus rejection of duplicate bound variables in `PKernelDef_prf`.

---

## 5. Surface `.nbg` Proof Libraries in `MKTD3-System`

All `.nbg` surface libraries are compiled and mechanically type-checked by `NBGSurfaceCompiler.compileSurfaceFile`:

| Surface File | Target Theory | Verified Theorems | Highlights |
| :--- | :--- | :--- | :--- |
| `examples/nbg_verified_programs.nbg` | `MKTD3-theory` | `35` theorems | Empty class, universal class `V`, Russell's theorem, Cantor's diagonal theorem with Dunaev pairs `[x, y]_D`, binary union/intersection/difference, singleton/successor/unordered-pair laws, `Sigma`/`Pi` model rules, `if_dep` branch eliminations, and 4-layer `Model` stratification transitivity. |
| `examples/cognitive_synthesis_theorems.nbg` | `MKTD3-theory` | `25` theorems | Double negation introduction, bidirectional intersection/union commutativity, associativity (`inter_assoc_elements`, `inter_assoc_converse_elements`, `union_assoc_elements`, `union_assoc_converse_elements`), distributivity (`inter_distrib_union`, `inter_distrib_union_converse_elements`, `union_distrib_inter`), contraposition, power class subclass monotonicity (`power_class_monotonic_sub`), Dunaev pair projection symmetries and transitivity (`dunaev_pair_pr1_eq`, `dunaev_pair_pr2_eq`, `dunaev_pair_both_sym`, `dunaev_pair_eq_trans_proj`), and constructive De Morgan laws (`demorgan_not_or_elements`, `demorgan_not_or_converse_elements`). |
| `examples/true_and_false_mk_guide.nbg` | `NBG_Predicative` & `MKTD3-theory` | `12` theorems + `6` deterministic rejections | Demonstrates why defining a false formula (`False_RussellIsSet`, `False_UnivInUniv`) defines an uninhabited `Type`, whereas only inhabited types have proof terms; includes 6 tested compiler rejections (`bad_1` .. `bad_6b`). |
| `examples/nbg_advanced_theorems.nbg` | `MKTD3-theory` | `10` theorems | Set-level hypothetical syllogism, contraposition, bidirectional De Morgan disjunction-negation (`demorgan_not_or_sets`, `demorgan_not_or_converse_sets`), shared right/left endpoint equality (`eq_shared_right`, `eq_shared_left`), explicit subclass transitivity (`subclass_trans_explicit`), ordinal transitivity membership composition (`ordinal_transitivity_composition`), Grothendieck Universe hereditary subclass elimination (`universe_hereditary_subclass_elim`), and Dunaev second-projection equality transitivity (`dunaev_pair_pr2_trans`). |
| `program/mktd3/examples/verified_proofs_of.nbg` | `MKTD3-theory` | `5` theorems | Surface library using explicit `ProofsOf(<| phi |>)`, `ProofsOf(Enc(<| phi |>))`, and parenthesized `(t : T)` inline typing (`thm_russell_not_set`, `thm_empty_subset_every_class`, `thm_universal_contains_all_sets`, `thm_dunaev_pair_injective`, `thm_russell_not_in_v`). |

The `.nbg` libraries are checked by `tools/verify_kernels.sh` step 3b, which prints the current counts.
