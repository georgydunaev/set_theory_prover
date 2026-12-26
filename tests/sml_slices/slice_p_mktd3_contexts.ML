(* Signature/local separation and alpha-invariant context extension. *)
use "program/shared/libs/unicodedefs.ML"; use "program/shared/libs/system_names.ML"; use "program/mktd3/pedestal/dependent_syntax.ML";
use "program/mktd3/pedestal/dependent_substitution.ML";
use "program/mktd3/pedestal/dependent_reduction.ML";
use "program/mktd3/pedestal/dependent_definitions.ML";
use "program/mktd3/pedestal/dependent_eval.ML";
use "program/mktd3/pedestal/dependent_typechecker.ML";

structure SliceP =
struct
  open DependentSyntax
  open DependentTypeChecker
  fun rejects f = (f (); false) handle TypeError _ => true
  fun unscoped x f = (f (); false) handle TypeError m => m = "Unbound identifier: " ^ x
  fun sameType ctx a b = DependentEval.alphaEq (infer ctx a) (infer ctx b)
  val localConst = App (Lam ("localOnly", TNat, Const "localOnly"), NatLit 0)
  val ctx = [("p", Id (TClass, Var "a", Var "b")), ("b", TClass), ("a", TClass)]
  val capture = Lam ("a", TClass, Lam ("b", TClass,
    Lam ("p", Id (TClass, Var "a", Var "b"), Lam ("a", TClass, Var "p"))))
  val renamed = Lam ("a", TClass, Lam ("b", TClass,
    Lam ("p", Id (TClass, Var "a", Var "b"), Lam ("c", TClass, Var "p"))))
  val expected = Pi ("a", TClass, Pi ("b", TClass,
    Pi ("p", Id (TClass, Var "a", Var "b"), Pi ("c", TClass, Id (TClass, Var "a", Var "b")))))
  val classesEqual = Lam ("x", TClass, Lam ("y", TClass,
    App (App (App (App (capture, Var "x"), Var "x"), Refl (Var "x")), Var "y")))
  val falseTy = Pi ("x", TClass, Pi ("y", TClass, Id (TClass, Var "y", Var "x")))
  val natCtx = [("p", Id (TNat, Var "a", NatLit 0)), ("a", TNat)]
  val projectionResults = List.concat (List.map (fn name =>
    let
      val fnTy = Pi ("n", TNat, TNat)
      val invalidCtx = [(name, fnTy)]
      val product = Sigma ("n", TNat, TNat)
      val projectionTy = Pi ("p", product, TNat)
      val applied = App (Lam ("f", projectionTy,
        App (Var "f", Pair (NatLit 2, NatLit 3))), Const name)
      val expected = NatLit (if name = "fst" then 2 else 3)
    in [
      (name ^ " function declaration rejected", rejects (fn () => ignore
        (checkDecl [] (FunDecl (name, [("n", TNat)], TNat, Var "n"))))),
      (name ^ " value declaration rejected", rejects (fn () => ignore
        (checkDecl [] (ValDecl (name, TNat, NatLit 0))))),
      (name ^ " type declaration rejected", rejects (fn () => ignore
        (checkDecl [] (TypeDecl (name, [], TNat))))),
      (name ^ " wrong signature rejected by infer", rejects (fn () => ignore
        (infer invalidCtx (App (Const name, NatLit 0))))),
      (name ^ " wrong signature rejected by check", rejects (fn () =>
        check invalidCtx (App (Const name, NatLit 0)) TNat)),
      (name ^ " wrong signature rejected by sortOf", rejects (fn () => ignore
        (sortOf invalidCtx TNat))),
      (name ^ " telescope reports collision", not (null (illFormedContextEntries invalidCtx))),
      (name ^ " local binder remains legal",
        (check [] (Lam (name, TNat, Var name)) fnTy; true)),
      (name ^ " shorthand remains typed and computes",
        (check [] applied TNat;
         DependentEval.eval [] applied = expected andalso
         (check [] (DependentEval.eval [] applied) TNat; true)))
    ] end) ["fst", "snd"])
  (* #8513: conversion unfolds a definition by its name, so a context gives it no other type. With Bool : Prop the
     proof below, of False, was accepted. *)
  val base = [("True", TProp), ("Unit", Universe 0), ("Tt", Const "Unit"),
    ("pst_proof_irrelevance", Pi ("P", TProp, Pi ("a", Var "P", Pi ("b", Var "P", Id (Var "P", Var "a", Var "b")))))]
  val wrongBool = ("Bool", TProp) :: base
  val left = InL (Const "Unit", Const "Unit", Const "Tt")
  val right = InR (Const "Unit", Const "Unit", Const "Tt")
  val leftIsTrue = Lam ("b", Const "Bool", SumRec (Const "Unit", Const "Unit", Lam ("x", Const "Bool", TProp),
    Lam ("u", Const "Unit", Const "True"), Lam ("u", Const "Unit", Const "False"), Var "b"))
  val proofOfFalse = Transport (Const "Bool", leftIsTrue, left, right,
    App (App (App (Const "pst_proof_irrelevance", Const "Bool"), left), right),
    Lam ("P", TProp, Lam ("h", Var "P", Var "h")))
  fun refusedWith message f = (f (); false) handle TypeError m => m = message
  val otherType = "A definition declared with another type: Bool"
  val definitionResults = [
    ("the context of the refused proof is well formed without Bool", null (illFormedContextEntries base)),
    ("a declaration gives a definition no other type", refusedWith "Bool: the name is already used" (fn () => ignore
      (checkDecl base (ValDecl ("Bool", TProp, Const "True"))))),
    ("a wrong type of a definition is refused by check", refusedWith otherType (fn () =>
      check wrongBool proofOfFalse (Const "False"))),
    ("the same by infer", refusedWith otherType (fn () => ignore (infer wrongBool proofOfFalse))),
    ("the same by sortOf", refusedWith otherType (fn () => ignore (sortOf wrongBool (Const "Bool")))),
    ("the wrong entry is reported, and no other",
      illFormedContextEntries (base @ [("Bool", TProp)]) = [("Bool", otherType)]),
    ("with its own type the proof of False is refused", rejects (fn () =>
      check (("Bool", Universe 0) :: base) proofOfFalse (Const "False"))),
    ("a definition with its own type is accepted", (ignore (sortOf (("Bool", Universe 0) :: base) (Const "Bool")); true)),
    ("a declaration cannot take the name of a definition, also with its type",
      refusedWith "Bool: the name is already used" (fn () => ignore
        (checkDecl base (ValDecl ("Bool", Universe 0, Const "Unit"))))),
    ("the same for a function", rejects (fn () => ignore
      (checkDecl [] (FunDecl ("isSet", [("x", TClass)], TProp, Const "False"))))),
    ("the same for a type", rejects (fn () => ignore (checkDecl base (TypeDecl ("Bool", [], Const "Unit"))))),
    ("membership has one type", refusedWith "Membership declared with another type: In" (fn () => ignore
      (sortOf [("In", Pi ("_", TClass, Pi ("_", TClass, Universe 0)))] TClass))),
    ("the names of bound variables do not matter", (ignore
      (sortOf [("In", Pi ("x", TClass, Pi ("A", TClass, TProp))), ("isSet", Pi ("A", TClass, TProp))] TClass); true)),
    ("membership gets no definition, also without an entry", refusedWith "definition In: the name is already used"
      (fn () => ignore (define [] (DependentEval.DefPred ("In", 2, Const "True"))))),
    (* a new constant of this kind needs its type in DependentTypeChecker.declared *)
    ("the pedestal's definitions use no other constant without a definition", List.all (fn c =>
      c = "In" orelse c = "False" orelse not (List.null (definitionsOf c)))
      (List.concat (List.map (DependentEval.constsOf o DependentEval.definitionBody) (DependentEval.definitionTable ()))))
  ]
  val results = projectionResults @ definitionResults @ [
    ("a local binder is not a constant", rejects (fn () => ignore (infer [] localConst))),
    ("an actual signature constant survives shadowing",
      infer [("V", TClass)] (App (Lam ("V", TNat, Const "V"), NatLit 0)) = TClass),
    ("closed inference is alpha-invariant", sameType [] capture renamed),
    ("captured type keeps its outer dependency", DependentEval.alphaEq (infer [] capture) expected),
    ("beta reduction preserves the inferred type", sameType [] classesEqual (DependentEval.eval [] classesEqual)),
    ("inference cannot prove all classes equal", rejects (fn () => check [] classesEqual falseTy)),
    ("lambda checking keeps context dependencies", rejects (fn () =>
      check ctx (Lam ("a", TClass, Var "p")) (Pi ("c", TClass, Id (TClass, Var "c", Var "b"))))),
    ("lambda checking accepts the correct outer dependency",
      (check ctx (Lam ("a", TClass, Var "p")) (Pi ("c", TClass, Id (TClass, Var "a", Var "b"))); true)),
    ("let inference keeps context dependencies",
      infer natCtx (Let ("a", TNat, NatLit 1, Var "p")) = Id (TNat, Var "a", NatLit 0)),
    ("let checking cannot capture a context type", rejects (fn () =>
      check natCtx (Let ("a", TNat, NatLit 1, Var "p")) (Id (TNat, NatLit 1, NatLit 0)))),
    (* openBinder compares with the names of the context only: every input is scoped *)
    ("a context type with a variable of no entry is refused", unscoped "a" (fn () =>
      check [("p", Id (TClass, Var "a", Var "a"))] (Lam ("a", TClass, Var "p"))
        (Pi ("c", TClass, Id (TClass, Var "c", Var "c"))))),
    ("the same by infer", unscoped "a" (fn () => ignore (infer [("p", Id (TClass, Var "a", Var "a"))] (Lam ("a", TClass, Var "p"))))),
    ("the same by sortOf", unscoped "a" (fn () => ignore (sortOf [("p", Id (TClass, Var "a", Var "a"))] TClass))),
    ("the same by strictSchema", unscoped "a" (fn () => ignore (strictSchema [("p", Id (TClass, Var "a", Var "a"))] TClass))),
    ("an expected type with a variable of no entry is refused", unscoped "a" (fn () =>
      check [] (Lam ("x", TClass, Lam ("a", TClass, Refl (Var "a"))))
        (Pi ("x", TClass, Pi ("y", TClass, Id (TClass, Var "y", Var "a")))))),
    ("an entry may speak of a later one of the list", (check ctx (Var "p") (Id (TClass, Var "a", Var "b")); true)),
    ("the pedestal's definitions are closed", List.all (fn d =>
      List.all (fn x => List.exists (fn y => y = x) (DependentEval.definitionParams d))
        (DependentEval.freeVars (DependentEval.definitionBody d)) andalso
      List.null (DependentEval.freeVars (definitionType d))) (DependentEval.definitionTable ())),
    ("Pi formation cannot turn a local into a constant",
      rejects (fn () => ignore (infer [] (Pi ("A", Universe 0, Const "A"))))),
    ("Sigma formation cannot turn a local into a constant",
      rejects (fn () => ignore (infer [] (Sigma ("A", Universe 0, Const "A"))))),
    (* [WHY] was the same check for the refinement type, retired in M3 (2026-12-03, #8135) *)
    ("Lam formation cannot turn a local into a constant",
      rejects (fn () => ignore (infer [] (Lam ("P", TProp, Const "P"))))),
    ("let cannot turn a local into a constant",
      rejects (fn () => ignore (infer [] (Let ("x", TNat, NatLit 0, Const "x"))))),
    ("pair inference does not capture underscore",
      DependentEval.alphaEq
        (infer [("p", Id (TNat, Var "_", NatLit 0)), ("_", TNat)] (Pair (NatLit 1, Var "p")))
        (Sigma ("unused", TNat, Id (TNat, Var "_", NatLit 0)))),
    ("function parameters are not constants", rejects (fn () => ignore
      (checkDecl [] (FunDecl ("f", [("x", TNat)], TNat, Const "x"))))),
    ("type parameters are not constants", rejects (fn () => ignore
      (checkDecl [] (TypeDecl ("F", [("A", Universe 0)], Const "A"))))),
    ("dependent type declaration remains supported",
      checkDecl [] (TypeDecl ("F", [("A", Universe 0)], Var "A")) =
      [("F", Pi ("A", Universe 0, Universe 0))]),
    ("type declaration requires a type body", rejects (fn () => ignore
      (checkDecl [] (TypeDecl ("bad", [], NatLit 0))))),
    ("function declaration remains supported",
      checkDecl [] (FunDecl ("id", [("x", TNat)], TNat, Var "x")) =
      [("id", Pi ("x", TNat, TNat))])
  ]
  val _ = List.app (fn (name, ok) => if ok then () else print ("[FAIL] " ^ name ^ "\n")) results
  val passed = List.length (List.filter #2 results)
  val _ = print ("slice_p: " ^ Int.toString passed ^ "/" ^ Int.toString (List.length results) ^ " passed\n")
  val _ = if passed = List.length results then () else raise Fail (nameMKTD3 ^ " context regressions")
end;
