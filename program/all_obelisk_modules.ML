(**
  set_theory_prover/program/all_obelisk_modules.ML
  Master Loader for all Verified Obelisk ML Modules.

  Compiles all foundational modules in topological order under PolyML
  to regularly check that the entire Standard ML codebase compiles cleanly.
**)

val _ = print "\n[1/14] Compiling Dependent Syntax...\n";
val _ = PolyML.use "dependent_syntax.ML";

val _ = print "[2/14] Compiling Dependent Lexer...\n";
val _ = PolyML.use "dependent_lexer.ML";

val _ = print "[3/14] Compiling Dependent Parser...\n";
val _ = PolyML.use "dependent_parser.ML";

val _ = print "[4/14] Compiling Dependent Evaluator & Conversion...\n";
val _ = PolyML.use "dependent_eval.ML";

val _ = print "[5/14] Compiling Dependent Type Checker...\n";
val _ = PolyML.use "dependent_typechecker.ML";

val _ = print "[6/14] Compiling Obelisk Language Compiler...\n";
val _ = PolyML.use "obelisk_compiler.ML";

val _ = print "[7/14] Compiling Demonstration Types of Objects...\n";
val _ = PolyML.use "demo_types.ML";

val _ = print "[8/14] Compiling Natural Numbers Prover (NatProver)...\n";
val _ = PolyML.use "nat_prover.ML";

val _ = print "[9/14] Compiling 40 Verified Theorems as Programs...\n";
val _ = PolyML.use "verified_theorems.ML";

val _ = print "[10/14] Compiling Robinson Unification with Occurs Check...\n";
val _ = PolyML.use "unification.ML";

val _ = print "[11/14] Compiling Clause Subsumption Engine...\n";
val _ = PolyML.use "subsumption.ML";

val _ = print "[12/14] Compiling Dunaev Tagged Pairs...\n";
val _ = PolyML.use "dunaev_pairs.ML";

val _ = print "[13/14] Compiling LCF Model Checker Core...\n";
val _ = PolyML.use "lcf.ML";

val _ = print "[14/18] Compiling NBG Propositions-as-Types Compiler (Stages I & II)...\n";
val _ = PolyML.use "nbg_compiler.ML";

val _ = print "[15/18] Compiling Stage III Staged Quotation & Antiquotation Engine...\n";
val _ = PolyML.use "nbg_quat_stage3.ML";

val _ = print "[16/18] Compiling NBG Surface-Language Lexer, Parser & Verification Compiler...\n";
val _ = PolyML.use "nbg_surface_compiler.ML";

val _ = print "[17/18] Compiling NBG Tactics, De Morgan & Dunaev Relational Algebra...\n";
val _ = PolyML.use "nbg_tactics.ML";

val _ = print "[18/19] Compiling NBG Dedukti / Lambdapi Proof Certificate Exporter...\n";
val _ = PolyML.use "nbg_dedukti_exporter.ML";

val _ = print "[19/19] Compiling NBG Set & Class Boolean Algebra Standard Library...\n";
val _ = PolyML.use "nbg_set_algebra.ML";

val _ = print "\n======================================================================\n";
val _ = print "[SUCCESS] ALL 19 OBELISK STANDARD ML MODULES COMPILED CLEANLY IN POLYML!\n";
val _ = print "======================================================================\n";
