(* D8 (#8132): MKTD1A has one sort of types with a size condition (is_small in program/mktd1/pedestal/typetheory.ML).
   Which types are small, that an object has the type of the variables that it may replace, and what ForaL and ExisR
   accept for a variable of the sort Ctx. *)
val _ = OS.FileSys.chDir "program";
val _ = List.app PolyML.use (List.map (fn name => "mktd1/pedestal/" ^ name ^ ".ML")
  ["00_preamble", "01_core_ast", "02_globvars", "03_printers",
   "04_subst", "05_rules", "06_definitions", "07_theorems"]);
val _ = OS.FileSys.chDir "..";
structure SliceAU =
struct
  open GlobVar
  fun refused f = (ignore (f ()); false) handle Match => false | _ => true
  fun object s = EInject (HLO (VSmall_Obj (EInject (HSO s))))
  fun context c = object (SDpCtx c)
  fun literal us = EInject (HX (XCtx us)) : Ctx.Expression
  val (List', Product, Un) = (fn a => hugf (UList a), fn p => hugf (UBinaryProduct p), hugf (UUn (Nat_id pZ)))

  val small = [("Bool", TTruth), ("Ctx", TCtx), ("Theory", TTheory), ("Fm", TTruth_Expression), ("the expressions of Class", TClass_Expression),
               ("the universe 0", Un), ("lists of numbers", List' (hugf UNat)), ("pairs of formulas", Product (TTruth_Expression, TTruth_Expression))]
  val notSmall = [("Class", TClass), ("Set", TSet), ("Family", TFamily), ("a type variable", EVar vA), ("lists of classes", List' TClass),
                  ("pairs with a class", Product (TClass, hugf UNat)), ("a placeholder", hugf (U_WIP "")), ("a type to be computed", EAnti (EVar vA))]

  (* Holds(F, G |- Top) for the context G; the variable of the sort Ctx is Gamma.
     [WHY] The substitution does not replace a context variable that occurs in the formula (preserve_indirect_slot in
     04_subst.ML), so the quantifier is tested over a formula without Gamma. *)
  fun holds g = EInject (HP (TpHolds (EInject (HA (ApStmt (Fau, g, Fm_EQuote Top))))))
  val body = holds (literal [])
  fun over make = EInject (HP (make (Fm_TyBound_id (TyBound_id (TyVariable_id (vGamma, TCtx), body)))))
  val (forall, exists) = (over TpFora, over TpExis)
  fun left g = Thm.ForaL (Fm_EQuote body) (context g) vGamma (Thm.Ident Fau body)
  fun right g = Thm.ExisR (Fm_EQuote body) (context g) vGamma (Thm.Ident Fau body)
  fun sequent hyp concl = EInject (HA (ApStmt (Fau, literal [Fm_EQuote hyp], Fm_EQuote concl)))
  val inX = Fm_EQuote (EInject (HP (TpIn (EVar vx, EVar vX))))
  val good = [("the empty context", literal []), ("a context with a formula", literal [inX]), ("a context variable", EVar (zero_name "Delta"))]
  val bad = [("a context with a formula about derivability", literal [Fm_EQuote (holds (literal []))])]

  val checks =
    List.map (fn (n, ty) => (n ^ " is small", is_small ty)) small @
    List.map (fn (n, ty) => (n ^ " is not small", not (is_small ty))) notSmall @
    List.map (fn (n, ty) => (n ^ " as a small object", typeof (object (SDpSmall_Col ty)) = Un)) small @
    List.map (fn (n, ty) => (n ^ " is no small object", refused (fn () => typeof (object (SDpSmall_Col ty))))) notSmall @
    List.concat (List.map (fn (n, g) =>
      [(n ^ " has the sort Ctx", typeof (context g) = TCtx),
       (n ^ " instantiates a universal quantifier", Thm.Stmt_Expression (left g) = sequent forall body),
       (n ^ " instantiates an existential quantifier", Thm.Stmt_Expression (right g) = sequent body exists),
       (n ^ ": both proofs are replayed", Thm.derive (Thm.prf (left g)) = Thm.Stmt_Expression (left g)
                                          andalso Thm.derive (Thm.prf (right g)) = Thm.Stmt_Expression (right g))]) good) @
    List.concat (List.map (fn (n, g) =>
      [(n ^ " is refused by ForaL", refused (fn () => left g)), (n ^ " is refused by ExisR", refused (fn () => right g))]) bad) @
    [("a context variable that occurs is not replaced", refused (fn () =>
        Thm.ForaL (Fm_EQuote (holds (EVar vGamma))) (context (literal [])) vGamma (Thm.Ident Fau body))),
     ("a type variable in a small object is free",
      Large.Obj.Expression.isFree (isFree_cons [] (TyVariable_id (vA, TClass)) Nat.zero) (object (SDpSmall_Col (List' (EVar vA))))),
     ("the codec keeps a type", Codec.dec_Huge_Col_Expre_sion (Codec.enc_Huge_Col_Expre_sion (List' TCtx)) = List' TCtx)]
  val passed = List.length (List.filter #2 checks)
  val _ = List.app (fn (n, ok) => if ok then () else print ("slice_au FAILED: " ^ n ^ "\n")) checks
  val _ = print ("slice_au: " ^ Int.toString passed ^ "/" ^ Int.toString (List.length checks) ^ " passed\n")
  val _ = if passed = List.length checks then () else raise Fail "one sort of types: regression"
end;
