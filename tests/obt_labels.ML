(* The labels "discouraged" of the theory files (program/obt/obt_labels.ML, decision systems/discouraged-usage), and that the
   type checker knows the names of variables of program/shared/libs/display_name.ML.

   Every label names a block of its file, no entry to use instead is discouraged itself, and only the theorems that a label
   allows cite the entry. Run by tests/test_obt_labels.py, which sets obt_files: (path, text with the used files) of the files
   with a label. *)
local
  open ObtTypeChecker DiscouragedUsage
  val failures = ref 0
  fun check name good = if good then () else (failures := !failures + 1; print ("obt_labels FAILED: " ^ name ^ "\n"))

  fun faultsOf text =
    let val blocks = read text
    in faults { labels = ObtLabels.labels text, known = member (ObtLabels.declared blocks), citations = ObtLabels.citations blocks } end
  val () = check "there are labels" (not (null obt_files))
  val () = List.app (fn (path, text) =>
    (check (path ^ " has labels") (not (null (ObtLabels.labels text)));
     List.app (fn f => check (path ^ ": " ^ f) false) (faultsOf text))) obt_files

  (* the reader of labels *)
  val sample = "Thm a : A := x ; discouraged a : special-case use b allowed c d ;\nThm b : A := x ; Thm c : A := (f a) ; Thm d : A := a ; Thm e : A := a ; discouraged e : demonstration ;"
  val () = check "a label is read" (ObtLabels.labels sample =
    [("a", { reason = SpecialCase, use = ["b"], allowed = ["c", "d"] }), ("e", { reason = Demonstration, use = [], allowed = [] })])
  val () = check "a citation is refused" (faultsOf sample = ["e cites a, discouraged as special-case; use instead: b"])
  val () = check "an unknown entry is refused" (faultsOf "discouraged z : demonstration ;" = ["z: there is no such entry"])
  fun refused text = (ignore (ObtLabels.labels text); false) handle DiscouragedError _ => true
  val () = List.app (fn text => check ("refused: " ^ text) (refused text))
    ["discouraged a : because ;", "discouraged a : weaker ;", "discouraged a : weaker use a ;", "discouraged a : ;",
     "discouraged a : unchecked ; discouraged a : unchecked ;", "discouraged a : weaker b ;"]
  val () = check "a label changes no verdict"
    (checkBlocks (read ("Thm a : A := x ;")) = checkBlocks (read ("Thm a : A := x ; discouraged a : demonstration ;")))

  (* the labels "checked": what they say, and that a label which the proofs contradict is found *)
  fun originFaultsOf text = ObtLabels.originFaults (read text) (ObtLabels.origins text)
  val proofs = "Axm a : A ; Axm b : A ; Thm c : A := (f a) ; Thm d : A := (f c b) ; Thm e : A := x ;"
  val () = check "an origin is read" (ObtLabels.origins "Axm a : A ; checked a : MKTD3 axioms a b ; checked e : MKTD3 ;" =
    [("a", { system = "MKTD3", axioms = ["a", "b"] }), ("e", { system = "MKTD3", axioms = [] })])
  val () = check "right axioms" (originFaultsOf (proofs ^ "checked a : MKTD3 axioms a ; checked d : MKTD3 axioms b a ; checked e : MKTD3 ;") = [])
  val () = check "wrong axioms" (originFaultsOf (proofs ^ "checked d : MKTD3 axioms b ; checked e : MKTD3 axioms a ; checked z : MKTD3 ;") =
    ["d uses a, which its label does not name", "e does not use a, which its label names", "z: there is no such entry"])
  val () = check "an axiom that is no system axiom is a rule, and a definition passes its axioms on"
    (let val uses = ObtLabels.axiomsUsed (fn n => n <> "b") (read (proofs ^ "abbrevPrf g : A := a ; Thm h : A := (f b g) ; Thm i : A := b ; Axm k : A ; Thm j : A := (f k a) ;"))
     in List.map uses ["d", "h", "i", "a", "j"] = [["a"], ["a"], [], ["a"], ["a", "k"]] end)
  val () = List.app (fn text => check ("refused: " ^ text) ((ignore (ObtLabels.origins text); false) handle ObtLabels.LabelError _ => true))
    ["checked a : MKTD3 axioms ;", "checked a : ;", "checked a : MKTD3 a ;"]

  (* the names of variables: both structures accept the same ones *)
  val letters = greekLetters @ greekSigns @ ["omicron", "Alpha", "foo", "lamda", "", "gam", "Gammax"]
  val subscripts = ["", "_1", "_x", "_12", "_{1}", "_{12}", "_{ij}", "_{}", "_{i", "_{i_j}", "_", "'", "1", "_{12}'", "_{12}_1", "_{i}{j}", "}"]
  val candidates = List.concat (List.map (fn w => List.map (fn s => w ^ s) subscripts)
    (List.map (fn w => "\\" ^ w) letters @ ["A", "t", "Ab", "2", "_", "'"]))
  fun isNew s = DisplayName.is_new s
  val () = List.app (fn s => check ("the name " ^ s) (isNew s = (displayName s andalso wellFormedDisplayName s))) candidates
  val () = check "34 Greek letters" (length (List.filter (fn w => isNew ("\\" ^ w ^ "_1")) (greekLetters @ greekSigns)) = 34)
in
val () = if !failures = 0 then print "obt_labels: OK\n" else ()
end;
