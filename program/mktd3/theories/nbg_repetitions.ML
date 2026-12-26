(**
  set_theory_prover/program/mktd3/theories/nbg_repetitions.ML
  The repeated patterns of the .mktd3 library of MKTD3 (shared/libs/repetitions.ML), from the terms as the
  files write them (PedestalTermReader.sourceTerms): an abbreviation is a name, so its use is an instance and no
  repetition; and the repeated proof fragments of its proofs with the theorems of one statement (#8450).
  Run by tools/repetitions.py.
**)

structure NbgRepetitions =
struct
  open DependentSyntax

  (* the immediate children of t, and t with each of them replaced by a placeholder *)
  fun children (t : Term) : Term * Term list =
    let
      val root = ref true
      val found = ref ([] : Term list)
      fun f u = if !root then (root := false; NONE) else (found := u :: !found; SOME (Const "#"))
      val shape = mapTerm f t
    in (shape, List.rev (!found)) end

  fun spine (App (f, a)) args = spine f (a :: args)
    | spine h args = (h, args)

  fun anonymous (Pi (_, a, b)) = Pi ("?", a, b)
    | anonymous (Lam (_, a, b)) = Lam ("?", a, b)
    | anonymous (Sigma (_, a, b)) = Sigma ("?", a, b)
    | anonymous (Let (_, a, b, c)) = Let ("?", a, b, c)
    | anonymous t = t

  (* [WHY] an application is one node, its head and all its arguments, so that a partial application
     such as (typed T) of (typed T e) is no pattern of its own; it counts no symbol *)
  fun node (Var _) = NONE
    | node (t as App _) = let val (h, args) = spine t [] in SOME { key = "@" ^ Int.toString (length args), own = 0, children = h :: args } end
    | node t = let val (shape, cs) = children t in SOME { key = termToString (anonymous shape), own = 1, children = cs } end

  fun baseName (p : string) = List.last (String.fields (fn c => c = #"/") p)

  (* the report for the library whose top file is path *)
  fun report (path : string) : string list =
    Repetitions.report { node = node, show = termToString }
      (List.map (fn (file, decl, t) => (baseName file, decl, t)) (PedestalTermReader.sourceTerms path))

  (* ---- proof fragments (#8450) ---- *)

  (* A proof term with each node marked: a proof (its type is a formula), and counted (a proof that
     is no cast typed T e). The key, own symbols and children are those of node; a variable is a
     hole, marked a proof or not by the type of its binder. *)
  datatype Marked = Hole of bool | Marked of { term : Term, key : string, own : int, proof : bool, counted : bool,
                                       children : Marked list }

  (* [WHY] A sort or a data type: a variable or constant whose type ends in one (after its Pi
     binders) is a class, a formula, a predicate or a datum, no proof. *)
  fun sortLike (abbrevBody : string -> Term option) (t : Term) : bool =
    case t of
        Universe _ => true | SmallUniverse _ => true | TProp => true | TSet => true | TClass => true
      | TNat => true | TList _ => true | TTree _ => true | TW _ => true | TSum _ => true
      | Pi (_, _, b) => sortLike abbrevBody b
      | Lam (_, _, b) => sortLike abbrevBody b
      | _ =>
          (case spine t [] of
               (Const c, _) => (case abbrevBody c of SOME b => sortLike abbrevBody b | NONE => false)
             | _ => false)

  fun codomain (Pi (_, _, b)) = codomain b
    | codomain t = t

  (* the theory's signature: the type of a constant, or whether it names a proof *)
  type Signature = { isProofConst : string -> bool, abbrevBody : string -> Term option }

  fun mark (sg : Signature) (env : (string * Term) list) (t : Term) : Marked =
    let
      fun proofOf (Marked { proof, ... }) = proof
        | proofOf (Hole p) = p
      fun build (key, own, proof, counted, children) =
        Marked { term = t, key = key, own = own, proof = proof, counted = counted, children = children }
    in
      case t of
          Var x => Hole (varProof env sg x)
        | App _ =>
            let
              val (h, args) = spine t []
              val ms = List.map (mark sg env) (h :: args)
              val headProof = proofOf (hd ms)
              val cast = (case h of Const "typed" => List.length args = 2 | _ => false)
              val proof = if cast then proofOf (List.last ms) else headProof
            in build ("@" ^ Int.toString (length args), 0, proof, proof andalso not cast, ms) end
        | _ =>
            let
              val (shape, cs) = children t
              val key = termToString (anonymous shape)
              (* the binder types of the children of t, in the order of children *)
              val envs =
                case t of
                    Pi (x, a, _) => [env, (x, a) :: env]
                  | Lam (x, a, _) => [env, (x, a) :: env]
                  | Sigma (x, a, _) => [env, (x, a) :: env]
                  | Let (x, a, _, _) => [env, env, (x, a) :: env]
                  | _ => List.map (fn _ => env) cs
              val ms = ListPair.map (fn (e, c) => mark sg e c) (envs, cs)
              fun nth i = proofOf (List.nth (ms, i))
              val proof =
                case t of
                    Const c => #isProofConst sg c
                  | Lam _ => nth 1
                  | Let _ => nth 2
                  | Pair _ => nth 0 orelse nth 1
                  | Fst _ => nth 0
                  | Snd _ => nth 0
                  | Refl _ => true
                  | Transport _ => true
                  (* an elimination proves when its motive ends in a formula *)
                  | NatRec (p, _, _, _) => not (sortLike (#abbrevBody sg) p)
                  | ListRec (_, p, _, _, _) => not (sortLike (#abbrevBody sg) p)
                  | TreeRec (_, p, _, _, _) => not (sortLike (#abbrevBody sg) p)
                  | WRec (_, _, p, _, _) => not (sortLike (#abbrevBody sg) p)
                  | SumRec (_, _, p, _, _, _) => not (sortLike (#abbrevBody sg) p)
                  | _ => false
            in build (key, 1, proof, proof, ms) end
    end
  and varProof (env : (string * Term) list) (sg : Signature) (x : string) : bool =
    case List.find (fn (y, _) => y = x) env of
        SOME (_, ty) => not (sortLike (#abbrevBody sg) (codomain ty))
      | NONE => false

  val markedView : Marked Repetitions.View =
    { node = fn Hole _ => NONE | Marked { key, own, children, ... } => SOME { key = key, own = own, children = children },
      show = fn Hole _ => "_" | Marked { term, ... } => termToString term }
  fun countedNode (Marked { counted, ... }) = counted
    | countedNode (Hole _) = false

  (* a statement up to the names of its bound variables *)
  fun canonical (env : string list) (t : Term) : string =
    let
      fun index [] _ _ = NONE
        | index (y :: ys) x i = if x = y then SOME i else index ys x (i + 1)
      fun under x = canonical (x :: env)
    in
      case t of
          Var x => (case index env x 0 of SOME i => "#" ^ Int.toString i | NONE => x)
        | Pi (x, a, b) => "Pi(" ^ canonical env a ^ "," ^ under x b ^ ")"
        | Lam (x, a, b) => "Lam(" ^ canonical env a ^ "," ^ under x b ^ ")"
        | Sigma (x, a, b) => "Sigma(" ^ canonical env a ^ "," ^ under x b ^ ")"
        | Let (x, a, e, b) => "Let(" ^ canonical env a ^ "," ^ canonical env e ^ "," ^ under x b ^ ")"
        | _ => let val (shape, cs) = children t
               in termToString shape ^ "[" ^ String.concatWith "," (List.map (canonical env) cs) ^ "]" end
    end

  (* the report of the repeated proof fragments of the library whose top file is path *)
  fun proofReport (path : string) : string list =
    let
      val entries = PedestalTermReader.sourceEntries path
      val abbrevs = List.mapPartial (fn (_, PedestalTermReader.SourceAbbrev a) => SOME a | _ => NONE) entries
      val bodies = PedestalTermReader.abbreviationsOf path
      fun abbrevBody c = Option.map #3 (List.find (fn (n, _, _) => n = c) bodies)
      val definedSymbols = List.mapPartial
        (fn PedestalTermReader.Definition { name, definition, ... } => SOME (name, DependentTypeChecker.definitionType definition)
          | _ => NONE) (PedestalTermReader.readEntries path)
      val constTypes =
        LibraryBase.globalTheoremContext @
        definedSymbols @
        List.mapPartial (fn (_, PedestalTermReader.SourceConstant (n, ty)) => SOME (n, ty)
                          | (_, PedestalTermReader.SourceTheorem { name, statement, ... }) => SOME (name, statement)
                          | _ => NONE) entries
      fun isProofConst c =
        case List.find (fn { name, ... } => name = c) abbrevs of
            SOME { kind, ... } => kind = PedestalTermReader.KPrf
          | NONE =>
              (case List.find (fn (n, _) => n = c) constTypes of
                   SOME (_, ty) => not (sortLike abbrevBody (codomain ty))
                 | NONE => false)
      val sg = { isProofConst = isProofConst, abbrevBody = abbrevBody }
      (* the proofs as the files write them: written theorem proofs and the bodies of abbrevPrf *)
      val proofs =
        List.mapPartial
          (fn (p, PedestalTermReader.SourceTheorem { name, proof = SOME pr, ... }) => SOME (baseName p, name, pr)
            | (p, PedestalTermReader.SourceAbbrev { kind = PedestalTermReader.KPrf, name, term, ... }) => SOME (baseName p, name, term)
            | _ => NONE) entries
      val { across, within } =
        Repetitions.fragments markedView countedNode (List.map (fn (f, d, t) => (f, d, mark sg [] t)) proofs)
      (* theorems of one statement up to bound names, from the statements with abbreviations expanded *)
      val files = List.mapPartial (fn (p, PedestalTermReader.SourceTheorem { name, ... }) => SOME (name, baseName p) | _ => NONE) entries
      fun fileOf n = getOpt (Option.map #2 (List.find (fn (m, _) => m = n) files), "?")
      val keyed = List.map (fn (r : LibraryBase.TheoremRecord) => (canonical [] (#statement r), r)) VerifiedTheorems.allTheorems
      fun groups [] = []
        | groups ((k, r) :: rest) =
            let val (same, others) = List.partition (fn (k', _) => k' = k) rest
            in if List.null same then groups others else (r :: List.map #2 same) :: groups others end
      val equal = groups keyed
      fun groupLines (rs : LibraryBase.TheoremRecord list) =
        [String.concatWith ", " (List.map (fn r => #name r ^ " (" ^ fileOf (#name r) ^ ")") rs) ^ ":",
         "    " ^ termToString (#statement (hd rs))]
      val min = Int.toString Repetitions.minSymbols
    in
      ("Repeated proof fragments: " ^ Int.toString (List.length across) ^ " in two or more declarations, " ^
         Int.toString (List.length within) ^ " inside one; theorems of one statement: " ^
         Int.toString (List.length equal) ^ " groups") ::
      ("(a fragment: a subterm of a written proof that is a proof and no cast (typed T e), " ^ min ^
         " or more symbols, variables abstracted; the most text first)") :: "" ::
      ("In two or more declarations: " ^ Int.toString (List.length across)) :: "" ::
      List.concat (List.map Repetitions.rowLines across) @
      ["", "Inside one declaration: " ^ Int.toString (List.length within), ""] @
      List.concat (List.map Repetitions.rowLines within) @
      ["", "Theorems with the same statement up to the names of bound variables: " ^ Int.toString (List.length equal), ""] @
      List.concat (List.map groupLines equal)
    end
end;
