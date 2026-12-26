use "shared/libs/unicodedefs.ML"; use "shared/libs/system_names.ML"; use "mktd3/pedestal/dependent_syntax.ML"; use "mktd3/pedestal/dependent_substitution.ML"; use "mktd3/pedestal/dependent_reduction.ML"; use "mktd3/pedestal/dependent_definitions.ML"; use "mktd3/pedestal/dependent_eval.ML"; use "mktd3/pedestal/dependent_typechecker.ML"; use "mktd3/library/verified_theorems.ML";
open DependentSyntax;
val ctx = VerifiedTheorems.globalTheoremContext;
fun lookup n = List.find (fn (m, _) => m = n) ctx;
val _ = List.app (fn n => print ("@@ctx " ^ n ^ ": " ^ (case lookup n of SOME _ => "declared" | NONE => "absent") ^ "\n")) ["True", "False", "TrueIntro"];
val T_bad  = Pi ("A", TProp, Pi ("B", TProp, Pi ("_", Var "A", Var "B")));
val T_good = Pi ("P", TProp, Pi ("P", TProp, Pi ("_", Var "P", Var "P")));
val Neg_good = Pi ("f", T_good, Const "False");
val I_ty = Pi ("Q", TProp, Pi ("_", Var "Q", Var "Q"));
val I_pf = Lam ("Q", TProp, Lam ("q", Var "Q", Var "q"));
val p_neg_bad = Lam ("f", T_bad, App (App (App (Var "f", I_ty), Const "False"), I_pf));
val closed = Let ("ng", Neg_good, p_neg_bad,
                  App (Var "ng", Lam ("P1", TProp, Lam ("P2", TProp, Lam ("h", Var "P2", Var "h")))));
val _ = (DependentTypeChecker.check ctx closed (Const "False"); print "@@check ctx closed False: ACCEPTED (unsound)\n")
        handle e => print ("@@check rejected: " ^ exnMessage e ^ "\n");
