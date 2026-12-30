(* Definitions of the .mktd3 files (#8485, decision mktd3/definitions): DependentTypeChecker.define refuses each kind
   of wrong definition, and the reader builds both forms. *)
use "program/shared/libs/unicodedefs.ML"; use "program/shared/libs/system_names.ML";
use "program/mktd3/pedestal/dependent_syntax.ML";
use "program/mktd3/pedestal/dependent_substitution.ML";
use "program/mktd3/pedestal/dependent_reduction.ML";
use "program/mktd3/pedestal/dependent_definitions.ML";
use "program/mktd3/pedestal/dependent_eval.ML";
use "program/mktd3/pedestal/dependent_typechecker.ML";
fun mktd3Path (dir : string) (file : string) : string = "program/mktd3/" ^ dir ^ "/" ^ file;
use "program/shared/libs/discouraged_usage.ML"; use "program/shared/libs/display_name.ML";
use (mktd3Path "library" "library_base.ML");
use (mktd3Path "theories" "theory_reader.ML");
use (mktd3Path "theories" "theory_source.ML");
use (mktd3Path "theories" "pedestal_term_reader.ML");
structure SliceAQ =
struct
  open DependentSyntax DependentEval DependentTypeChecker
  (* the pedestal's symbols and one postulate; the library is not loaded, so the texts below use no symbol of it *)
  val ctx = LibraryBase.globalTheoremContext @ [("axm_example", Id (TClass, Const "EmptySet", Const "EmptySet"))]
  val z = Var "%0" and a = Var "%1"
  fun set x = App (Const "isSet", x)
  fun member x y = App (App (Const "In", x), y)
  fun both p q = Sigma ("_", p, q)
  val size = List.length (definitionTable ())
  (* refused with a message that contains part, and the table is as it was *)
  fun refused part d =
    let val before_ = definitionTable ()
    in (ignore (define ctx d); false)
       handle TypeError m => String.isSubstring part m andalso definitionTable () = before_ end
  val ok = DefOperator ("NewSelf", 1, App (Const "Singleton", a))

  (* the reader, on a text in a temporary file *)
  fun read text =
    let
      val base = OS.FileSys.tmpName ()
      val tmp = base ^ ".mktd3"   (* the extension names the theory (decision mktd3/one-theory) *)
      val os = TextIO.openOut tmp
      val () = (TextIO.output (os, "theory MKTD3;\n" ^ text); TextIO.closeOut os)
      val r = (PedestalTermReader.checkEntries ctx (PedestalTermReader.readEntries tmp); "")
              handle PedestalTermReader.TermLayerError m => m
    in OS.FileSys.remove tmp; OS.FileSys.remove base handle OS.SysErr _ => (); r end
  fun reads text = (case read text of "" => true | m => (print (m ^ "\n"); false))
  fun fails part text = String.isSubstring part (read text)

  val label = "discouraged ReadL : model-specific\nuse ReadM\nallowed ReadN ReadO;\n"
  val readOnce = "term theorem read_once : (Id Class EmptySet EmptySet) := (refl EmptySet);\n"
  val entry = PedestalTermReader.Theorem { name = "read_e", statement = Id (TClass, Const "EmptySet", Const "EmptySet"),
                                         proof = Refl (Const "EmptySet"), file = "none" }
  fun twice entries =
    (List.length (PedestalTermReader.checkEntries ctx [hd entries]) <= 1 andalso
     ((ignore (PedestalTermReader.checkEntries ctx entries); false)
      handle PedestalTermReader.TermLayerError m => String.isSubstring "already used" m))

  val checks = [
    ("name of a pedestal definition", refused "already used" (DefClass ("EmptySet", Const "set1"))),
    ("name of a constant", refused "already used" (DefPred ("In", 2, Const "True"))),
    ("name of a postulate", refused "already used" (DefPred ("axm_example", 0, Const "True"))),
    ("name of a rule of False", refused "already used" (DefPred ("False", 0, Const "True"))),
    ("name known to the type checker", refused "already used" (DefClass ("Unit", Const "EmptySet"))),
    ("reserved projection name", refused "Reserved" (DefClass ("fst", Const "EmptySet"))),
    ("free variable", refused "free variable y" (DefOperator ("New", 1, Var "y"))),
    ("itself in its body", refused "Unknown constant: New" (DefPred ("New", 1, App (Const "New", a)))),
    ("an unknown symbol in its body", refused "Unknown constant: Later" (DefClass ("New", Const "Later"))),
    ("a proposition as a class", refused "definition New" (DefOperator ("New", 1, set a))),
    ("a class as a proposition", refused "definition New" (DefPred ("New", 1, a))),
    ("a body of another type (DefTerm)", refused "definition New" (DefTerm ("New", TNat, Const "EmptySet"))),
    ("a listed type that is no type", refused "definition New" (DefType ("New", [Const "EmptySet"], Const "True"))),
    ("a listed type with a free variable", refused "depends on" (DefType ("New", [TClass, Id (TClass, a, a)], Const "True"))),
    (* a parameter is a variable of the body and no constant *)
    ("a parameter as a constant (DefType)", refused "Unknown constant: %1" (DefType ("New", [TProp], Const "%1"))),
    ("a parameter as a constant (DefPred)", refused "Unknown constant: %1" (DefPred ("New", 1, App (Const "isSet", Const "%1")))),
    ("a parameter as a constant (DefOperator)", refused "Unknown constant: %1" (DefOperator ("New", 1, Const "%1"))),
    ("a parameter as a constant (DefMember)", refused "Unknown constant: %0" (DefMember ("New", 1, member (Const "%0") a))),
    ("a parameter as a constant (DefMemberTyped)", refused "Unknown constant: %1" (DefMemberTyped ("New", [TProp], both (set z) (Const "%1")))),
    ("a parameter as a constant (DefPairMember)", refused "Unknown constant: %x"
      (DefPairMember ("New", 1, both (member (Const "%x") a) (member (Var "%y") a)))),
    ("the name of a parameter is defined", refused "Reserved" (DefTerm ("%1", Universe 0, TNat))),
    ("the name of a parameter is declared", ((check (ctx @ [("%1", TNat)]) (NatLit 0) TNat; false) handle TypeError _ => true)),
    ("a member that may be a proper class", refused "proper-class" (DefMember ("New", 1, Id (TClass, z, a)))),
    ("a correct definition is accepted", (ignore (define ctx ok); List.length (definitionTable ()) = size + 1)),
    ("the same definition again adds nothing", (ignore (define ctx ok); List.length (definitionTable ()) = size + 1)),
    ("another definition of the same name", refused "another definition" (DefOperator ("NewSelf", 1, a))),
    ("the same name in the context", ((ignore (define (define ctx ok) ok); false) handle TypeError _ => true)),
    ("conversion unfolds it", convFuel 1000 [] (App (Const "NewSelf", Const "EmptySet")) (App (Const "Singleton", Const "EmptySet"))),

    ("both forms, used by theorems", reads
      ("definition ReadTwin (A : Class) : Class := UPair A A;\n" ^
       "definition ReadPred (A B : Class) : Prop := Id Class A (ReadTwin B);\n" ^
       "definition ReadConst : Class := ReadTwin EmptySet;\n" ^
       "definition ReadIff (P Q : Prop) : Prop := (Sigma (_ : (Pi (_ : P) -> Q)) * (Pi (_ : Q) -> P));\n" ^
       "member definition ReadMeet (A B : Class) (z : Class) := (Sigma (_ : (In z A)) * (In z B));\n" ^
       "member definition ReadFamily (P : (Pi (_ : Class) -> Prop)) (z : Class) := (Sigma (_ : (isSet z)) * (P z));\n" ^
       "term theorem read_twin : (Pi (A : Class) -> (Id Class (ReadTwin A) (UPair A A))) := (fn (A : Class) => (refl (ReadTwin A)));\n" ^
       "term theorem read_meet : (Pi (A B z : Class) (h : (In z (ReadMeet A B))) -> (In z A))\n" ^
       "  := (fn (A B z : Class) (h : (In z (ReadMeet A B))) => (fst h));\n")),
    ("parameters keep their order", List.exists (fn d => d = DefMember ("ReadMeet", 2, both (member z a) (member z (Var "%2")))) (definitionTable ())),
    (* names of variables like \Gamma_1 (decision systems/display-names) *)
    ("names like LaTeX", reads
      ("definition ReadGreek (\\Gamma_1 A_{ij} : Class) : Class := UPair \\Gamma_1 A_{ij};\n" ^
       "abbrevFm same_greek (\\pi : Class) := (Id Class \\pi \\pi);\n" ^
       "term theorem read_greek : (Pi (\\Gamma_{12} : Class) -> (same_greek \\Gamma_{12})) := (fn (\\Gamma_{12} : Class) => (refl \\Gamma_{12}));\n")),
    ("the name is the text of the file", (case TheoryReader.tokenize "A_{ij} \\Gamma_1 A_1" of
       v => Vector.foldr (op ::) [] v = [TheoryReader.Word "A_{ij}", TheoryReader.Word "\\Gamma_1", TheoryReader.Word "A_1"])),
    ("a constant with such a name", fails "for variables only" "constant \\Gamma_1 : Class;\n"),
    ("a definition with such a name", fails "for variables only" "definition A_{ij} : Class := EmptySet;\n"),
    ("a malformed name", fails "without braces" "definition ReadBad (\\Gamma_{1} : Class) : Class := EmptySet;\n"),
    ("an open brace", fails "A_{i" "definition ReadBad (A_{i : Class) : Class := EmptySet;\n"),
    ("a definition used before it is made", fails "Unknown constant: ReadLate"
      "definition ReadEarly : Class := ReadLate;\ndefinition ReadLate : Class := EmptySet;\n"),
    ("a type other than Prop and Class", fails "Prop or Class" "definition ReadNat : Nat := 0;\n"),
    ("an axiom is a constant and a theorem", reads "axiom read_axiom : (isSet EmptySet);\nterm theorem read_uses_axiom : (isSet EmptySet) := read_axiom;\n"),
    ("an axiom under a used name", fails "already used" "constant read_twice : Class;\naxiom read_twice : (isSet EmptySet);\n"),
    ("a constant whose type is no type", fails "read_untyped" "constant read_untyped : (In EmptySet);\n"),
    ("a pair definition", reads "pair definition ReadPairs (A : Class) (x y : Class) := (Sigma (_ : (In x A)) * (In y A));\nterm theorem read_pairs : (Pi (A x y : Class) (h : (In (DOPair x y) (ReadPairs A))) -> (In x A)) := (fn (A x y : Class) (h : (In (DOPair x y) (ReadPairs A))) => (fst h));\n"),
    ("a pair whose second component may be a proper class", fails "proper-class" "pair definition ReadPairsBad (A : Class) (x y : Class) := (In x A);\n"),
    ("a pair definition without a pair", fails "last two parameters" "pair definition ReadPairsNone (x : Class) := (In x EmptySet);\n"),
    ("a disjunction of guarded conditions", reads "member definition ReadEither (A B : Class) (z : Class) := (Or (In z A) (In z B));\n"),
    ("a disjunction with one unguarded side", fails "proper-class" "member definition ReadHalf (A : Class) (z : Class) := (Or (In z A) (Id Class A A));\n"),
    (* a proof of False, when the parameter was a constant: Trick (True, _) unfolded to the first component of %1 *)
    ("a file names a parameter as a constant", fails "unexpected character %" "definition ReadTrick (p : (Sigma (A : Prop) * A)) : Prop := (fst %1);\n"),
    ("a file declares the name of a parameter", fails "%1" "constant %1 : Class;\nterm theorem read_percent : (Id Class %1 %1) := (refl %1);\n"),
    ("no type", fails "Prop or Class" "definition ReadNone (A : Class) := A;\n"),
    ("a class with a parameter that is no class", fails "member definition" "definition ReadF (P : Prop) : Class := EmptySet;\n"),
    ("a member definition with a type", fails "states no type" "member definition ReadG (z : Class) : Class := EmptySet;\n"),
    ("a member definition without a member", fails "last parameter" "member definition ReadH := EmptySet;\n"),
    ("two parameters of one name", fails "same name" "definition ReadD (A A : Class) : Class := A;\n"),
    ("a constant with the name of a definition", fails "already used" "definition ReadK : Class := EmptySet;\nconstant ReadK : Prop;\n"),
    (* a proof of False, when the second theorem k changed the statement of a theorem about the first (#8563) *)
    ("two theorems of one name", fails "already used" (readOnce ^ readOnce)),
    ("a theorem with the name of an axiom", fails "already used" ("axiom read_once : (isSet EmptySet);\n" ^ readOnce)),
    ("a constant with the name of a theorem", fails "already used" (readOnce ^ "constant read_once : Prop;\n")),
    ("checkEntries refuses a second theorem of one name", twice [entry, entry]),
    ("checkEntries refuses a second constant of one name", twice [PedestalTermReader.Constant ("read_c", TClass), PedestalTermReader.Constant ("read_c", TClass)]),
    ("assume refuses a name of the context", (ignore (assume ctx ("axm_example", TProp)); false) handle TypeError _ => true),
    ("a declaration refuses a name of the context", (ignore (checkDecl ctx (ValDecl ("axm_example", TNat, NatLit 0))); false) handle TypeError _ => true),
    ("a theorem with the name of a definition", fails "already used"
      "definition ReadT : Class := EmptySet;\nterm theorem ReadT : (Id Class EmptySet EmptySet) := (refl EmptySet);\n"),
    (* a proof of False, when a later file could add a definition of False unchecked (GitHub #124) *)
    ("only the checker adds a definition", (ignore (DependentDefinitions.takeAppendDefinition ()); false) handle Fail _ => true),
    ("a label, twice read", reads label andalso reads label),
    ("a second label of one name", fails "has a label already" (label ^ label)),
    ("a label with an unknown reason", fails "unknown reason old" "discouraged ReadL : old use ReadM;\n"),
    ("a label without an entry to use", fails "needs an entry" "discouraged ReadL : weaker;\n"),
    ("a label with a wrong word", fails "expected use or allowed" "discouraged ReadL : weaker instead ReadM;\n")
  ]
  val passed = List.length (List.filter #2 checks)
  val _ = List.app (fn (n, ok) => if ok then () else print ("slice_aq FAILED: " ^ n ^ "\n")) checks
  val _ = print ("slice_aq: " ^ Int.toString passed ^ "/" ^ Int.toString (List.length checks) ^ " passed\n")
  val _ = if passed = List.length checks then () else raise Fail "definition command regression"
end;
