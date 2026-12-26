use "program/shared/libs/unicodedefs.ML"; use "program/shared/libs/system_names.ML";
use "program/mktd3/pedestal/dependent_syntax.ML";
use "program/mktd3/pedestal/dependent_substitution.ML";
use "program/mktd3/pedestal/dependent_reduction.ML";
use "program/mktd3/pedestal/dependent_definitions.ML";
use "program/mktd3/pedestal/dependent_eval.ML";
use "program/mktd3/pedestal/dependent_typechecker.ML";
(* W-types in MKTD3 (#8226): formation, introduction, recursion and its
   computation rule (foundations, 130_classes_as_types.tex, "Rules of W-types and M-types").
   Empty, Bool and Nat are built from W over a unit type U with tt : U. *)
structure SliceAK =
struct
  open DependentSyntax DependentEval DependentTypeChecker
  val U = Var "U"
  val tt = Var "tt"
  val ctx = [("tt", U), ("U", Universe 0)]
  fun rejects term = (ignore (infer ctx term); false) handle TypeError _ => true

  (* Empty: every node has one child, so there is no well-founded tree *)
  val unitFamily = Lam ("u", U, U)
  val emptyT = TW (U, unitFamily)
  fun absurd (target, e) =
    WRec (U, unitFamily, Lam ("_e", emptyT, target),
          Lam ("x", U, Lam ("s", Pi ("y", U, emptyT), Lam ("k", Pi ("y", U, target), App (Var "k", tt)))),
          e)

  val boolT = TSum (U, U)
  (* zero has no child (Empty), succ has one (U) *)
  val arity = Lam ("b", boolT,
                   SumRec (U, U, Lam ("_b", boolT, Universe 0), Lam ("_l", U, emptyT), Lam ("_r", U, U), Var "b"))
  val natT = TW (boolT, arity)
  val zero = Sup (boolT, arity, InL (U, U, tt), Lam ("e", emptyT, absurd (natT, Var "e")))
  fun succ n = Sup (boolT, arity, InR (U, U, tt), Lam ("_u", U, n))

  (* add m n by recursion on m; the case on the label carries the recursive values (convoy) *)
  fun add (m, n) =
    let
      val kTy = fn lab => Pi ("y", App (arity, lab), natT)
      val step =
        Lam ("x", boolT, Lam ("s", Pi ("y", App (arity, Var "x"), natT), Lam ("k", kTy (Var "x"),
          App (SumRec (U, U, Lam ("x2", boolT, Pi ("_k", kTy (Var "x2"), natT)),
                       Lam ("_l", U, Lam ("_k", kTy (InL (U, U, Var "_l")), n)),
                       Lam ("_r", U, Lam ("k2", kTy (InR (U, U, Var "_r")), succ (App (Var "k2", tt)))),
                       Var "x"),
               Var "k"))))
    in WRec (boolT, arity, Lam ("_m", natT, natT), step, m) end

  val one = succ zero
  val two = succ one
  val checks = [
    ("Empty is a type", conv [] (infer ctx emptyT) (Universe 0)),
    ("Nat is a type", conv [] (infer ctx natT) (Universe 0)),
    ("zero : Nat", conv [] (infer ctx zero) natT),
    ("succ zero : Nat", conv [] (infer ctx one) natT),
    ("add : Nat", conv [] (infer ctx (add (one, one))) natT),
    ("1 + 1 computes to 2", conv [] (add (one, one)) two),
    ("0 + 2 computes to 2", conv [] (add (zero, two)) two),
    ("ex falso into Nat", conv [] (infer (("e", emptyT) :: ctx) (absurd (natT, Var "e"))) natT),
    ("subtrees of the wrong type rejected", rejects (Sup (boolT, arity, InR (U, U, tt), Lam ("_u", U, tt)))),
    ("non-family arity rejected", rejects (TW (boolT, U))),
    ("wrong recursion step rejected", rejects (WRec (boolT, arity, Lam ("_m", natT, natT), zero, one)))
  ]
  val passed = List.length (List.filter #2 checks)
  val _ = List.app (fn (n, ok) => if ok then () else print ("slice_ak FAILED: " ^ n ^ "\n")) checks
  val _ = print ("slice_ak: " ^ Int.toString passed ^ "/" ^ Int.toString (List.length checks) ^ " passed\n")
  val _ = if passed = List.length checks then () else raise Fail "W-type regression"
end;
