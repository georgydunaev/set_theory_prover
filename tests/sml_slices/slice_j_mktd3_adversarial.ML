(**
  set_theory_prover/tests/sml_slices/slice_j_mktd3_adversarial.ML
  MKTD3 pedestal audit (2026-11-26, also TKT-024): DependentTypeChecker must reject these
  terms against these types, and accept the correct ones.
  Run from the repository root:
    poly -q --maxheap 1500 --use tests/sml_slices/slice_j_mktd3_adversarial.ML </dev/null
**)

val _ = OS.FileSys.chDir "program";
val _ = PolyML.use "shared/libs/unicodedefs.ML"; PolyML.use "shared/libs/system_names.ML"; val _ = PolyML.use "mktd3/pedestal/dependent_syntax.ML";
val _ = PolyML.use "mktd3/pedestal/dependent_substitution.ML";
val _ = PolyML.use "mktd3/pedestal/dependent_reduction.ML";
val _ = PolyML.use "mktd3/pedestal/dependent_definitions.ML";
val _ = PolyML.use "mktd3/pedestal/dependent_eval.ML";
val _ = PolyML.use "mktd3/pedestal/dependent_typechecker.ML";
val _ = PolyML.use "mktd3/library/verified_theorems.ML";
val _ = OS.FileSys.chDir "..";

structure SliceJ_MKTD3Adversarial =
struct
  open DependentSyntax
  val ctx = VerifiedTheorems.globalTheoremContext
  fun checks (t, ty) = (DependentTypeChecker.check ctx t ty; true) handle _ => false
  fun sorts (ty, s) = (DependentTypeChecker.sortOf ctx ty = s) handle _ => false
  val F = Const "False"
  val pairs = Sigma ("_", TNat, TNat)
  fun In a b = VerifiedTheorems.In a b
  fun Eq a b = VerifiedTheorems.Eq a b

  val reject : (string * (unit -> bool)) list = [
    ("identity is not a proof of False", fn () => checks (Lam ("x", F, Var "x"), F)),
    ("a proof of False is not a function: it is used only with false_elim",
       fn () => checks (Lam ("P", TProp, Lam ("h", F, App (Var "h", Var "P"))), Pi ("P", TProp, Pi ("_", F, Var "P")))),
    ("False is not the proposition that every proposition holds",
       fn () => checks (Lam ("h", F, Var "h"), Pi ("_", F, Pi ("P", TProp, Var "P")))),
    ("false_intro needs a proof of every proposition",
       fn () => checks (App (Const "false_intro", Lam ("P", TProp, Var "P")), F)),
    ("false_elim cannot be declared with another type",
       fn () => (DependentTypeChecker.check [("false_elim", Pi ("P", TProp, Pi ("_", TNat, Var "P")))] (NatLit 0) TNat; true)
                handle DependentTypeChecker.TypeError _ => false),
    ("a variable of type Prop is not a proof of every proposition",
       fn () => checks (Lam ("P", TProp, Var "P"), Pi ("P", TProp, Var "P"))),
    ("refl x is not a proof of x = y",
       fn () => checks (Lam ("x", TClass, Lam ("y", TClass, Refl (Var "x"))),
                        Pi ("x", TClass, Pi ("y", TClass, Eq (Var "x") (Var "y"))))),
    ("lambda capture (#8100): fn x => fn x => refl x is not forall x y, x = y",
       fn () => checks (Lam ("x", TClass, Lam ("x", TClass, Refl (Var "x"))),
                        Pi ("x", TClass, Pi ("y", TClass, Eq (Var "x") (Var "y"))))),
    ("LargeType 0 is not of type LargeType 0", fn () => checks (Universe 0, Universe 0)),
    ("Prop is not of type Prop", fn () => checks (TProp, TProp)),
    ("a strong Sigma over Class is not a proposition",
       fn () => sorts (Sigma ("x", TClass, In (Var "x") (Var "x")), TProp)),
    ("fst of a non-pair is rejected",
       fn () => checks (Lam ("h", In (Const "EmptySet") (Const "EmptySet"), Fst (Var "h")), TClass)),
    ("a typed let whose value has another type is rejected",
       fn () => checks (Let ("u", F, Const "axm_omega_set", Var "u"), F)),
    ("membership in the empty class is not convertible to False alone",
       fn () => checks (Lam ("h", In (Const "EmptySet") (Const "EmptySet"), Var "h"),
                        Pi ("_", In (Const "EmptySet") (Const "EmptySet"), F))),
    ("Set x is not convertible to x in x",
       fn () => checks (Lam ("x", TClass, Lam ("h", VerifiedTheorems.IsSet (Var "x"), Var "h")),
                        Pi ("x", TClass, Pi ("_", VerifiedTheorems.IsSet (Var "x"), In (Var "x") (Var "x"))))),
    ("a pair is not the pair with its sides exchanged",
       fn () => checks (Lam ("p", pairs, Refl (Var "p")),
                        Pi ("p", pairs, Id (pairs, Pair (Snd (Var "p"), Fst (Var "p")), Var "p")))),
    ("the sides of two pairs do not make one of them",
       fn () => checks (Lam ("p", pairs, Lam ("q", pairs, Refl (Var "p"))),
                        Pi ("p", pairs, Pi ("q", pairs, Id (pairs, Pair (Fst (Var "p"), Snd (Var "q")), Var "p"))))),
    ("an undeclared constant is rejected", fn () => checks (Const "no_such_axiom", F)),
    ("applying a proof to the wrong argument is rejected",
       fn () => checks (App (Const "false_elim", Const "axm_omega_set"), F))
  ]

  val accept : (string * (unit -> bool)) list = [
    ("ex falso", fn () => checks (Lam ("P", TProp, Lam ("h", F, App (App (Const "false_elim", Var "P"), Var "h"))),
                                  Pi ("P", TProp, Pi ("_", F, Var "P")))),
    ("false_elim computes on false_intro",
       fn () => let val every = Pi ("P", TProp, Var "P")
                    val left = App (App (Const "false_elim", Var "Q"), App (Const "false_intro", Var "f"))
                in checks (Lam ("f", every, Lam ("Q", TProp, Refl left)),
                           Pi ("f", every, Pi ("Q", TProp, Id (Var "Q", left, App (Var "f", Var "Q"))))) end),
    ("uniqueness of pairs",
       fn () => checks (Lam ("p", pairs, Refl (Var "p")),
                        Pi ("p", pairs, Id (pairs, Pair (Fst (Var "p"), Snd (Var "p")), Var "p")))),
    ("uniqueness of pairs in a pair",
       fn () => checks (Lam ("p", Sigma ("_", pairs, TNat), Refl (Var "p")),
                        Pi ("p", Sigma ("_", pairs, TNat), Id (Sigma ("_", pairs, TNat),
                          Pair (Pair (Fst (Fst (Var "p")), Snd (Fst (Var "p"))), Snd (Var "p")), Var "p")))),
    ("LargeType 0 : LargeType 1", fn () => checks (Universe 0, Universe 1)),
    ("Prop : LargeType 0", fn () => checks (TProp, Universe 0)),
    ("the impredicative exists is a proposition",
       fn () => sorts (VerifiedTheorems.Exists "x" TClass (In (Var "x") (Var "x")), TProp)),
    ("membership in the empty class gives False after unfolding",
       fn () => checks (Lam ("z", TClass, Lam ("h", In (Var "z") (Const "EmptySet"),
                          Snd (Let ("u", VerifiedTheorems.And (VerifiedTheorems.IsSet (Var "z")) F, Var "h", Var "u")))),
                        Pi ("z", TClass, Pi ("_", In (Var "z") (Const "EmptySet"), F)))),
    ("subst renames to avoid capture under Lam (TKT-024 UNK-001)",
       fn () =>
         case DependentEval.subst "x" (Var "y") (Lam ("y", TClass, Var "x")) of
           Lam (y', _, Var v) => y' <> "y" andalso v = "y"
         | _ => false),
    ("evaluation terminates on a self-applied lambda (fuel, TKT-024 UNK-003)",
       fn () =>
         let val w = Lam ("f", TClass, App (Var "f", Var "f")) in
           (ignore (DependentEval.normalize [] (App (w, w))); true) handle _ => true
         end)
  ]

  fun run () : bool =
    let
      fun r (name, f) = let val bad = f () handle _ => false in
                          print ((if bad then "[FAIL] ACCEPTED: " else "[PASS] rejects: ") ^ name ^ "\n"); not bad end
      fun a (name, f) = let val ok = f () handle _ => false in
                          print ((if ok then "[PASS] accepts: " else "[FAIL] rejects: ") ^ name ^ "\n"); ok end
      val rs = List.map r reject @ List.map a accept
      val passed = List.length (List.filter (fn b => b) rs)
      val _ = print ("slice_j: " ^ Int.toString passed ^ "/" ^ Int.toString (List.length rs) ^ " passed\n")
    in
      passed = List.length rs
    end
end;

val _ = if SliceJ_MKTD3Adversarial.run () then ()
        else raise Fail "slice_j_mktd3_adversarial: assertion failure";
