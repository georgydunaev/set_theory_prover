(* tests/mktd3_checker_cases.ML: judgments with the verdict of DependentTypeChecker, for tests/test_mktd3_checker.py. Load after
   mktd3/mktd3_proof_words.ML. Two sources:
     changed FILE N: N random changes in the recorded proofs, statements and definitions;
     slices FILE NAMES: every judgment that the tests NAMES in tests/sml_slices ask the pedestal for.
   Each case is a line "=== accepted LABEL" or "=== refused LABEL" and the text for the checker, whose last entry is the judgment. *)
structure Mktd3CheckerCases =
struct
  local
    open DependentSyntax DependentSubstitution DependentDefinitions
    structure T = DependentTypeChecker
    structure W = Mktd3ProofWords
    val library = W.library ()
    val firstNames = List.map #name (List.filter W.isFirst library)
    val given = ["False", "false_intro", "false_elim", "In"] @ firstNames
    (* a cited theorem is an axiom here: its own proof is no part of the case *)
    fun cited (e : W.entry) = if #instruction e = "theorem" then W.axiomEntry (#name e, #statement e) else e
    val citedLibrary = List.map cited library

    (* The entry after what it names, on out, if the checker's language has it. *)
    fun write out (label, accepted) entries (e : W.entry) =
      let
        val before = W.closure entries (#name e :: given) (W.named e)
        val name = OS.FileSys.tmpName ()
        fun text () =
          let
            val file = TextIO.openOut name
            val ok = (W.write file (before @ [e]); true) handle _ => false
            val _ = TextIO.closeOut file
            val file = TextIO.openIn name
            val s = TextIO.inputAll file
          in TextIO.closeIn file; OS.FileSys.remove name; if ok then SOME s else NONE end
      in
        case text () of
          NONE => ()
        | SOME s => if CharVector.exists (fn c => c = #"~") s then ()
                    else TextIO.output (out, "=== " ^ (if accepted then "accepted " else "refused ") ^ label ^ "\n" ^ s)
      end
  in
    (* ---- changed proofs ---- *)
    local
      val seed = ref (IntInf.fromInt 20261231)
      fun pick n = (seed := (!seed * 1103515245 + 12345) mod 2147483648; IntInf.toInt ((!seed div 1024) mod IntInf.fromInt n))
      fun one l = List.nth (l, pick (length l))
      fun size t = let val n = ref 0 in ignore (mapTerm (fn _ => (n := !n + 1; NONE)) t); !n end
      (* t with f u for its i-th subterm u *)
      fun at i f t =
        let val n = ref ~1 in mapTerm (fn u => (n := !n + 1; if !n = i then SOME (f u) else NONE)) t end
      fun nth i t = let val r = ref t in ignore (at i (fn u => (r := u; u)) t); !r end
      fun changedRoot whole u =
        case (pick 12, u) of
          (0, App (f, x)) => App (x, f) | (1, App (f, x)) => f | (2, App (f, x)) => x
        | (_, Fst x) => if pick 2 = 0 then Snd x else x | (_, Snd x) => if pick 2 = 0 then Fst x else x
        | (3, Pair (x, y)) => Pair (y, x) | (4, Pair (x, _)) => x
        | (5, Pi (x, a, b)) => Sigma (x, a, b) | (6, Pi (x, a, b)) => b | (5, Sigma (x, a, b)) => Pi (x, a, b) | (6, Sigma (_, a, _)) => a
        | (_, Universe n) => if pick 2 = 0 then Universe (n + 1) else SmallUniverse n
        | (_, SmallUniverse n) => if pick 2 = 0 then SmallUniverse (n + 1) else Universe n
        | (_, TProp) => one [Universe 0, TClass, SmallUniverse 0] | (_, TClass) => one [TProp, TSet, Universe 1]
        | (_, NatLit n) => if pick 2 = 0 then NatLit (n + 1) else Succ (NatLit (n - 1)) | (_, Succ n) => n
        | (_, Refl x) => Refl (nth (pick (size whole)) whole)
        | (7, _) => Refl u
        (* changes that keep the meaning *)
        | (8, _) => App (Lam ("%k", TClass, Var "%k"), u)
        | (9, _) => (case lookupDefinition u of SOME v => v | NONE => Fst (Pair (u, u)))
        | (10, _) => Let ("%k", TNat, NatLit 0, u)
        | (11, Lam (x, a, b)) => Lam ("%e", a, App (Lam (x, a, b), Var "%e"))
        | _ => nth (pick (size whole)) whole
      fun change t = at (pick (size t)) (changedRoot t) t
      fun accepted f = (f (); true) handle _ => false
    in
      fun changed file n =
        let
          val out = TextIO.openOut file
          val records = List.filter (fn r => size (#proofProgram r) < 250) VerifiedTheorems.allTheorems
          val definitions = definitionTable ()
          fun proof i =
            let
              val r = one records
              val inProof = pick 4 > 0
              val (p, s) = if inProof then (change (#proofProgram r), #statement r) else (#proofProgram r, change (#statement r))
              val context = VerifiedTheorems.citationContext r
              val ok = accepted (fn () => (ignore (T.sortOf VerifiedTheorems.globalTheoremContext s); T.check context p s))
            in write out ("proof " ^ Int.toString i ^ " " ^ #name r, ok) citedLibrary (W.theoremEntry ("case", s, p)) end
          (* [WHY] The definition under another name: a definition of the library cannot be given twice. *)
          fun definition i =
            let
              val d = case one definitions of
                  DefPred (_, n, b) => DefPred ("case", n, change b) | DefMember (_, n, b) => DefMember ("case", n, change b)
                | DefPairMember (_, n, b) => DefPairMember ("case", n, change b) | DefMemberTyped (_, tys, b) => DefMemberTyped ("case", tys, change b)
                | DefClass (_, b) => DefClass ("case", change b) | DefOperator (_, n, b) => DefOperator ("case", n, change b)
                | DefType (_, tys, b) => DefType ("case", tys, change b) | DefTerm (_, a, b) => DefTerm ("case", a, change b)
            in write out ("definition " ^ Int.toString i, accepted (fn () => T.checkDefinition VerifiedTheorems.globalTheoremContext d)) citedLibrary (W.definitionEntry d) end
        in
          List.app proof (List.tabulate (n, fn i => i));
          List.app definition (List.tabulate (n div 3, fn i => i));
          TextIO.closeOut out
        end
    end

    (* ---- the judgments of the tests of the pedestal ---- *)
    val judgments = ref TextIO.stdErr
    val current = ref ""
    fun constantsFor context t = List.foldl (fn ((x, _), u) => if List.exists (fn y => y = x) (freeVars u) then subst x (Const x) u else u) t context
    (* The context as axioms: its variables are constants too, because the checker has only closed judgments. *)
    fun judgment context accepted e =
      let
        val definitions = List.map W.definitionEntry (definitionTable ())
        (* A text for the checker declares a name once, and a name with a fixed meaning not at all. *)
        fun fixed (name, a) =
          case List.find (fn (n, _) => n = name) (("In", T.membershipType) :: T.falseRules) of
            SOME (_, a') => SOME a'
          | NONE => Option.map #statement (W.entryNamed definitions name)
        fun written [] = true
          | written ((name, a) :: rest) =
              not (List.exists (fn (n, _) => n = name) rest) andalso name <> #name e andalso written rest andalso
              (case fixed (name, a) of SOME a' => alphaEq a a' | NONE => true)
        (* a context that the pedestal refuses with every term *)
        val known = (ignore (T.infer context TNat); true) handle T.TypeError _ => false
        fun entry (name, a) = case W.entryNamed definitions name of SOME d => d | NONE => W.axiomEntry (name, constantsFor context a)
      in if known andalso written context then write (!judgments) (!current, accepted) (List.map entry context @ definitions) e else () end
    fun recorded context make f =
      let val result = SOME (f ()) handle e as T.TypeError _ => (judgment context false (make NONE); raise e)
      in judgment context true (make result); valOf result end
    (* [WHY] A refused term has no type to state: the second part of a pair is proved instead, and the first one is still checked. *)
    val trueType = Pi ("P", TProp, Pi ("h", Var "P", Var "P"))
    val trueProof = Lam ("P", TProp, Lam ("h", Var "P", Var "h"))
    fun theorem context (t, a) = W.theoremEntry ("case", constantsFor context a, constantsFor context t)
    fun infer context t =
      recorded context (fn SOME a => theorem context (t, a) | NONE => theorem context (Snd (Pair (t, trueProof)), trueType)) (fn () => T.infer context t)
    fun check context t a = recorded context (fn _ => theorem context (t, a)) (fn () => T.check context t a)
    fun sortOf context a = recorded context (fn _ => W.axiomEntry ("case", constantsFor context a)) (fn () => T.sortOf context a)
    fun checkDefinition context d = recorded context (fn _ => W.definitionEntry d) (fn () => T.checkDefinition context d)
    fun openJudgments file = judgments := TextIO.openOut file
    fun closeJudgments () = TextIO.closeOut (!judgments)
  end
end;

(* The tests load the pedestal themselves; here it is loaded, and its functions record what they are asked. The working directory is program/. *)
structure RealUse = struct val use = PolyML.use end;
structure DependentTypeChecker =
struct
  open DependentTypeChecker
  val (infer, check, sortOf, checkDefinition) = (Mktd3CheckerCases.infer, Mktd3CheckerCases.check, Mktd3CheckerCases.sortOf, Mktd3CheckerCases.checkDefinition)
end;
fun mktd3CheckerSlices file names =
  (Mktd3CheckerCases.openJudgments file;
   List.app (fn name => (Mktd3CheckerCases.current := name; RealUse.use ("../tests/sml_slices/" ^ name ^ ".ML") handle _ => ())) names;
   Mktd3CheckerCases.closeJudgments ());
structure OS = struct open OS structure FileSys = struct open OS.FileSys fun chDir (_ : string) = () end end;
fun useOdl path =
  if String.isSubstring "mktd3/odl/" path then RealUse.use (if String.isPrefix "program/" path then String.extract (path, 8, NONE) else path) else ();
structure PolyML = struct open PolyML val use = useOdl end;
val use = useOdl;
