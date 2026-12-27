(* Same finite proof trees are independently checked by ODL and MKTD1A. *)
val _ = OS.FileSys.chDir "program";
val _ = List.app PolyML.use (List.map (fn name => (if name = "08_tactics" then "mktd1/tactics/" else "mktd1/pedestal/") ^ name ^ ".ML")
  ["00_preamble", "01_core_ast", "02_globvars", "03_printers",
   "04_subst", "05_rules", "06_definitions", "07_theorems", "08_tactics"]);
val _ = OS.FileSys.chDir "..";
use "program/mktd3/pedestal/dependent_syntax.ML";
use "program/mktd3/pedestal/dependent_substitution.ML";
use "program/mktd3/pedestal/dependent_reduction.ML";
use "program/mktd3/pedestal/dependent_definitions.ML";
use "program/mktd3/pedestal/dependent_eval.ML";
use "program/mktd3/pedestal/dependent_typechecker.ML";
use "program/mktd3/odl/dependent_computation.ML";
use "program/mktd3/odl/dependent_lexer.ML";
use "program/mktd3/odl/dependent_parser.ML";
use "program/mktd3/odl/odl_module.ML";
structure SliceAJ =
struct
  datatype Formula = Atom of IntInf.int | Imp of Formula * Formula
  datatype Proof = K of Formula * Formula | S of Formula * Formula * Formula | MP of Proof * Proof
  val a = Atom 0
  val b = Atom 1
  val aa = Imp (a, a)
  val identity = MP (K (a, a), MP (K (a, aa), S (a, aa, a)))
  val axioms = [K (a,a), K (a,b), K (b,a), K (aa,b), S (a,a,a), S (a,b,a), S (aa,b,aa)]
  val proofs = axioms @ [identity, MP (K (a,b), K (b,a)), MP (identity, K (aa,b)),
    MP (K (a,b), MP (K (b,a), K (a,b)))] @
    List.concat (List.map (fn x => List.map (fn y => MP (x,y)) axioms) axioms)
  val empty = Ctx_EQuote (XCtx [])
  fun pedestalFormula (Atom 0) = Top | pedestalFormula (Atom _) = Bot
    | pedestalFormula (Imp (x,y)) = pedestalFormula x --> pedestalFormula y
  fun pedestal (K (x,y)) = A1 empty (pedestalFormula x) (pedestalFormula y)
    | pedestal (S (x,y,z)) = A2 empty (pedestalFormula x) (pedestalFormula y) (pedestalFormula z)
    | pedestal (MP (x,y)) = Thm.MP (pedestal x) (pedestal y)
  fun sourceFormula (Atom n) = "(atom " ^ IntInf.toString n ^ ")"
    | sourceFormula (Imp (x,y)) = "(implies " ^ sourceFormula x ^ " " ^ sourceFormula y ^ ")"
  fun source (K (x,y)) = "(pK " ^ sourceFormula x ^ " " ^ sourceFormula y ^ ")"
    | source (S (x,y,z)) = "(pS " ^ sourceFormula x ^ " " ^ sourceFormula y ^ " " ^ sourceFormula z ^ ")"
    | source (MP (x,y)) = "(pMP " ^ source x ^ " " ^ source y ^ ")"
  fun read path = let val input = TextIO.openIn path in TextIO.inputAll input before TextIO.closeIn input end
  fun mapi f xs = ListPair.map f (List.tabulate (List.length xs, fn i => i), xs)
  val declarations = mapi (fn (i,p) => "\nval result" ^ Int.toString i ^ " : Result = derive " ^ source p ^ ";") proofs
  val m = ODLModule.loadSource (read "examples/bootstrap/typed_propositional_checker.odl" ^ String.concat declarations)
  fun fromTerm (DependentSyntax.Leaf (DependentSyntax.TNat, DependentSyntax.NatLit n)) = Atom n
    | fromTerm (DependentSyntax.Branch (DependentSyntax.TNat,l,r)) = Imp (fromTerm l, fromTerm r)
    | fromTerm _ = raise Fail "Malformed result formula"
  fun agrees (i,p) =
    let val result = #normal (ODLModule.inspect 2000000 m ("result" ^ Int.toString i))
        val expected = SOME (pedestal p) handle _ => NONE
    in case (result, expected) of
      (DependentSyntax.InL _, NONE) => true
    | (DependentSyntax.InR (_,_,f), SOME theorem) =>
        (case Thm.Stmt_Expression theorem of
          EInject (HA (ApStmt (_, _, conclusion))) =>
            Truth_Expression_eq (Fm_Unquote conclusion) (pedestalFormula (fromTerm f))
        | _ => false)
    | _ => false end
  val outcomes = mapi agrees proofs
  val passed = List.length (List.filter (fn x => x) outcomes)
  val _ = print ("slice_aj: " ^ Int.toString passed ^ "/" ^ Int.toString (List.length proofs) ^ " passed\n")
  val _ = if passed = List.length proofs then () else raise Fail ("ODL/" ^ nameMKTD1A ^ " differential disagreement")
end;
