(**
  set_theory_prover/program/all_obelisk_modules.ML
  Master Loader for all Verified Obelisk ML Modules.

  Compiles all foundational modules in topological order under PolyML
  to regularly check that the entire Standard ML codebase compiles cleanly.
**)

val _ = print "\n[1/35] Compiling Dependent Syntax...\n";
val _ = PolyML.use "dependent_syntax.ML";

val _ = print "[2/35] Compiling Dependent Lexer...\n";
val _ = PolyML.use "dependent_lexer.ML";

val _ = print "[3/35] Compiling Dependent Parser...\n";
val _ = PolyML.use "dependent_parser.ML";

val _ = print "[4/35] Compiling Dependent Evaluator & Conversion...\n";
val _ = PolyML.use "dependent_eval.ML";

val _ = print "[5/35] Compiling Dependent Type Checker...\n";
val _ = PolyML.use "dependent_typechecker.ML";

val _ = print "[6/35] Compiling Obelisk Language Compiler...\n";
val _ = PolyML.use "obelisk_compiler.ML";

val _ = print "[7/35] Compiling Demonstration Types of Objects...\n";
val _ = PolyML.use "demo_types.ML";

val _ = print "[8/35] Compiling Natural Numbers Prover (NatProver)...\n";
val _ = PolyML.use "nat_prover.ML";

val _ = print "[9/35] Compiling 75 Verified Theorems as Programs...\n";
val _ = PolyML.use "verified_theorems.ML";

val _ = print "[10/35] Compiling First-Order Ordinal Theorems...\n";
val _ = PolyML.use "ordinal_theorems.ML";

val _ = print "[11/35] Compiling Dedukti / Lambdapi Exporter...\n";
val _ = PolyML.use "export_dedukti.ML";

val _ = print "[12/35] Compiling Dunaev Tagged Pair Proofs...\n";
val _ = PolyML.use "dunaev_tagged_pairs_proof.ML";

val _ = print "[13/35] Compiling Dedekind-Peano Inductive Recursion...\n";
val _ = PolyML.use "peano_inductive_recursion.ML";

val _ = print "[14/35] Compiling Robinson Unification with Occurs Check...\n";
val _ = PolyML.use "unification.ML";

val _ = print "[15/35] Compiling Clause Subsumption Engine...\n";
val _ = PolyML.use "subsumption.ML";

val _ = print "[16/35] Compiling Dunaev Tagged Pairs...\n";
val _ = PolyML.use "dunaev_pairs.ML";

val _ = print "[17/35] Compiling LCF Model Checker Core...\n";
val _ = PolyML.use "lcf.ML";

val _ = print "[18/35] Compiling NBG Propositions-as-Types Compiler (Stages I & II)...\n";
val _ = PolyML.use "nbg_compiler.ML";

val _ = print "[19/35] Compiling NBG Tactics, De Morgan & Dunaev Relational Algebra...\n";
val _ = PolyML.use "nbg_tactics.ML";

val _ = print "[20/35] Compiling NBG Set & Class Boolean Algebra Standard Library...\n";
val _ = PolyML.use "nbg_set_algebra.ML";

val _ = print "[21/35] Compiling NBG Functions, Relations & Replacement Standard Library...\n";
val _ = PolyML.use "nbg_functions.ML";

val _ = print "[22/35] Compiling Morse-Kelley Class Relations Algebra & Dunaev Pairs...\n";
val _ = PolyML.use "nbg_relational_algebra.ML";

val _ = print "[23/35] Compiling Morse-Kelley Class Function Spaces & Bijections...\n";
val _ = PolyML.use "nbg_function_spaces.ML";

val _ = print "[24/35] Compiling NBG Power Class & Cantor Diagonal Standard Library...\n";
val _ = PolyML.use "nbg_power_theorems.ML";

val _ = print "[25/35] Compiling Morse-Kelley Equivalence Relations & Quotients Library...\n";
val _ = PolyML.use "nbg_quotients.ML";

val _ = print "[26/35] Compiling Morse-Kelley Class Orders, Bounds & Well-Foundations Library...\n";
val _ = PolyML.use "nbg_orders.ML";

val _ = print "[27/35] Compiling NBG Regularity, Foundation & Acyclicity Standard Library...\n";
val _ = PolyML.use "nbg_regularity.ML";

val _ = print "[28/35] Compiling NBG Global Choice & Hilbert Epsilon Standard Library...\n";
val _ = PolyML.use "nbg_choice_theorems.ML";

val _ = print "[29/35] Compiling NBG Limitation of Size (Von Neumann) Standard Library...\n";
val _ = PolyML.use "nbg_limitation_of_size.ML";

val _ = print "[30/35] Compiling NBG Ordinal Properties & Transfinite Induction Library...\n";
val _ = PolyML.use "nbg_ordinal_properties.ML";

val _ = print "[31/35] Compiling Morse-Kelley Von Neumann Ordinals, Trichotomy & Transfinite Recursion...\n";
val _ = PolyML.use "nbg_ordinals.ML";

val _ = print "[32/35] Compiling Stage III Staged Quotation & Antiquotation Engine...\n";
val _ = PolyML.use "nbg_quat_stage3.ML";

val _ = print "[33/35] Compiling Stage III Extended Quotation & Reflection Metatheorems...\n";
val _ = PolyML.use "nbg_quat_ext.ML";

val _ = print "[34/35] Compiling NBG Surface-Language Lexer, Parser & Verification Compiler...\n";
val _ = PolyML.use "nbg_surface_compiler.ML";

val _ = print "[35/35] Compiling NBG Dedukti / Lambdapi Proof Certificate Exporter...\n";
val _ = PolyML.use "nbg_dedukti_exporter.ML";

val _ = print "\n======================================================================\n";
val _ = print "[SUCCESS] ALL 35 OBELISK STANDARD ML MODULES COMPILED CLEANLY IN POLYML!\n";
val _ = print "======================================================================\n";
