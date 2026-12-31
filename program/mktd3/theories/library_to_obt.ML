(**
  set_theory_prover/program/mktd3/theories/library_to_obt.ML
  Writes the MKTD3 library as one theory file, which obt_type_checker.ML then checks without the MKTD3 pedestal:
  the records of VerifiedTheorems.allTheorems (translate), or the .mktd3 files of the term layer, checked
  by the pedestal first (translateNbg). Run by tools/mktd3_library_to_obt.py.
  translateNbg writes the abbreviations of the term layer as abbreviations of the theory file, in their
  places, and the terms as the files write them: an abbreviation is used by its name, each parameter is a
  premise without parameters, and the pedestal is asked about the expanded term only for types (decision
  mktd3/no-repetition). The notations that a theory file writes in its own way (Impl, And, Not, Exists,
  ex_intro) are expanded.

  [WHY] Not trusted, as mktd3_to_obt.ML, whose declarations it uses: a mistake here gives a theorem that
  obt_type_checker.ML rejects, or one whose statement is there to read. What cannot be written is returned by name.
**)

structure LibraryToObt =
struct
  open Mktd3ToObt

  fun reason (NotTranslated m) = m
    | reason (K.TypeError m) = m
    | reason e = raise e

  type Theorem = { name : string, statement : Term, proof : Term }

  (* What a theory file declares in order: a theorem, or an abbreviation of the term layer with its word
     (abbrevFm, ...), its parameters and its type as the file writes them, and its body; or a heading with its level, written
     as the comment "# = Title" that the pages read (program/obt/site/mktd3_pages.ML). *)
  datatype Item =
      ThmItem of Theorem
    | AbbrevItem of { word : string, name : string, params : (string * Term) list, ty : Term option, body : Term }
    | HeadingItem of int * string
    | TypeItem of string        (* the place of a type of mktd3_types.obt; Prop is its block prop *)

  type Folding = { abbrevs : (string * (string * Term) list) list, expand : Term -> Term }

  (* theorems: name, statement, proof, in order. origin: where they come from, for the heading.
     originsOf: the systems that checked an entry, each with the axioms that its proof uses; each is written as a label "checked"
     (program/obt/obt_labels.ML). labels: the entries whose use is discouraged. defined: symbols that are declared even if no entry uses them.
     definitionOf: a symbol as its .mktd3 file defines it, if that uses abbreviations: the names and types of its parameters, and the body.
     written: the number of theorems; leftOut: the constants and theorems that are not written, with the reason *)
  fun translateItems { items : Item list, folding : Folding, origin : string, typesFile : string, target : string,
                       originsOf : string -> (string * string list) list, labels : (string * DiscouragedUsage.Advice) list, defined : string list,
                       definitionOf : string -> ((string * Term) list * Term) option }
        : { written : int, leftOut : (string * string) list } =
    let
      val own = ProofExpressionToPedestal.constantsContext
      fun isOwn n = List.exists (fn (m, _) => m = n) own
      val records = List.mapPartial (fn ThmItem r => SOME r | _ => NONE) items
      (* a theorem may cite another one by its name *)
      val cited = List.filter (not o isOwn o #1) (List.map (fn r : Theorem => (#name r, (#expand folding) (#statement r))) records)
      val constants = own @ cited
      val abbrevNames = List.map #1 (#abbrevs folding)
      val (used, needed) = (ref (keywords @ abbrevNames @ List.map #1 constants), ref [])
      fun state needed part : State = { constants = part, used = used, needed = needed, abbrevs = #abbrevs folding, expand = #expand folding }
      val st = state needed
      val X = #expand folding
      (* the term t in the notation of the file, below the local variables ctx *)
      fun shownWith needed column ctx t expected =
        withPart constants (List.map X (t :: List.map #2 ctx @ (case expected of SOME a => [a] | NONE => [])))
          (fn part => pretty column (term (state needed part) (ctx @ part) t expected))
      val shown = shownWith needed
      val leftOut = ref ([] : (string * string) list)
      fun attempt name f = SOME (f ()) handle e as NotTranslated _ => (leftOut := (name, reason e) :: !leftOut; NONE)
                                            | e as K.TypeError _ => (leftOut := (name, reason e) :: !leftOut; NONE)
      fun words ws = String.concatWith " " ws
      fun checked name =
        String.concat (List.map (fn (system, axioms) =>
          "checked " ^ name ^ " : " ^ words (system :: (if null axioms then [] else "axioms" :: axioms)) ^ " ;\n") (originsOf name))
      fun discouraged (name, { reason, use, allowed } : DiscouragedUsage.Advice) =
        "discouraged " ^ words (name :: ":" :: DiscouragedUsage.reasonName reason ::
          (if null use then [] else "use" :: use) @ (if null allowed then [] else "allowed" :: allowed)) ^ " ;\n"
      (* an axiom is a record whose proof is its own name: declared below as Axm *)
      fun theorem (r : Theorem) =
        if #proof r = Const (#name r) then (need (st constants) (#name r); NONE)
        else attempt (#name r) (fn () =>
          "Thm " ^ #name r ^ " :\n  " ^ shown 2 [] (#statement r) NONE ^ "\n  := " ^
          shown 5 [] (#proof r) (SOME (X (#statement r))) ^ " ;\n" ^ checked (#name r))
      (* each parameter becomes a premise without parameters, as TermToObt writes its arguments *)
      fun abbreviation needed { word, name, params, ty, body } =
        attempt name (fn () =>
          let
            val shown = shownWith needed
            fun premise ((x, a), (ctx, out)) =
              ((x, X a) :: ctx, out @ ["(" ^ x ^ " : " ^ shown 6 ctx a NONE ^ ")"])
            val (ctx, premises) = List.foldl premise ([], []) params
            val expected = case ty of SOME a => SOME (X a) | NONE => if word = "abbrevFm" then SOME TProp else NONE
          in
            word ^ " " ^ name ^ String.concat (List.map (fn t => "\n    " ^ t) premises) ^
            (case ty of SOME a => " :\n  " ^ shown 2 ctx a NONE | NONE => "") ^
            "\n  := " ^ shown 5 ctx body expected ^ " ;\n" ^ checked name
          end)
      (* Abbreviation: its name, and what it is, written when it is known where it stands *)
      datatype piece = Text of string | Place of string | Abbreviation of string * string
      val theorems = List.mapPartial (fn ThmItem r => Option.map Text (theorem r) | AbbrevItem a => Option.map (fn s => Abbreviation (#name a, s)) (abbreviation needed a)
                                         | HeadingItem (level, title) => SOME (Text ("# " ^ CharVector.tabulate (level, fn _ => #"=") ^ " " ^ title ^ "\n"))
                                         | TypeItem "Prop" => SOME (Place "prop")
                                         | TypeItem t => SOME (Place t)) items
      val () = List.app (need (st constants)) defined
      val types = readFile typesFile
      val known = "fn" :: List.map #1 (blocks types) @ List.map #1 cited
      (* [WHY] A definition whose file writes it with abbreviations is written with them, so that the pages show it as the file has it, and
         not unfolded (decision mktd3/shown-statements). The abbreviations then stand before it, and not under their heading. *)
      fun abbreviationsIn ts = List.filter (fn n => member n abbrevNames) (List.concat (List.map E.constsOf ts))
      fun declarationOf needed c =
        case (List.find (fn AbbrevItem a => #name a = c | _ => false) items, definitionOf c) of
            (SOME (AbbrevItem a), _) => (abbreviation needed a, abbreviationsIn (#body a :: List.map #2 (#params a)))
          | (_, SOME (params, body)) =>
              let
                val ctx = List.map (fn (x, a) => (x, X a)) params
                val a = K.infer (ctx @ constants) (applied (Const c, List.map (Var o #1) params))
                val (word, ty) = case a of TProp => ("abbrevFm", NONE) | _ => ("abbrevTerm", SOME a)
              in (abbreviation needed { word = word, name = c, params = params, ty = ty, body = body }, abbreviationsIn (body :: List.map #2 params)) end
          | _ => (Option.map (fn s => s ^ checked c)
                    (attempt c (fn () => declaration { constants = constants, used = used, needed = needed, abbrevs = [], expand = fn t => t } c)), [])
      (* as Mktd3ToObt.declarations, but a constant that cannot be written does not stop the others *)
      fun visit (c, (done, out)) =
        if member c done orelse member c known then (done, out)
        else
          let
            val inner = ref []
            val (text, abbreviations) = declarationOf inner c
            val mentions = abbreviations @ List.rev (!inner)
            val (done', out') = List.foldl visit (c :: done, out) mentions
          in (done', case text of SOME s => out' @ [(c, s, mentions)] | NONE => out') end
      val (_, declared) = List.foldl visit ([], []) (List.rev (!needed))
      val theorems = List.mapPartial (fn Abbreviation (n, s) => if List.exists (fn (m, _, _) => m = n) declared then NONE else SOME (Text s)
                                       | piece => SOME piece) theorems
      (* The types stand where the lines "type NAME;" are, and the others first. A constant stands at the first place at which the types and
         the constants that its declaration mentions stand above it. *)
      val typeBlocks = blocks types
      val places = List.mapPartial (fn Place t => SOME t | _ => NONE) theorems
      val () = List.app (fn t => case List.filter (fn u => u = t) places of
          [_] => if List.exists (fn (n, _) => n = t) typeBlocks then () else raise Fail ("type " ^ t ^ ": " ^ typesFile ^ " has no such type")
        | _ => raise Fail ("type " ^ t ^ ": the declaration has two places")) places
      fun ready (above, waiting) =
        let
          val declaredNames = List.map #1 declared
          fun one ((c, text, mentions), (above, out, waiting)) =
            if List.all (fn n => n = c orelse member n above orelse not (member n places orelse member n declaredNames)) mentions
            then (c :: above, text :: out, waiting) else (above, out, (c, text, mentions) :: waiting)
          val (above, out, waiting) = List.foldl one (above, [], []) waiting
        in (above, List.rev out, List.rev waiting) end
      fun assembled ([], _, []) = []
        | assembled ([], _, (c, _, _) :: _) = raise Fail ("the declaration of " ^ c ^ " mentions what is never declared")
        | assembled (Text s :: rest, above, waiting) = s :: assembled (rest, above, waiting)
        | assembled (Abbreviation (_, s) :: rest, above, waiting) = s :: assembled (rest, above, waiting)
        | assembled (Place t :: rest, above, waiting) =
            let
              (* [WHY] Types that follow each other stay together; the constants come after the last of them. *)
              val more = case rest of Place _ :: _ => true | _ => false
              val (above, out, waiting) = if more then (t :: above, [], waiting) else ready (t :: above, waiting)
            in #2 (valOf (List.find (fn (n, _) => n = t) typeBlocks)) :: out @ assembled (rest, above, waiting) end
      val first = if null places then [types] else List.mapPartial (fn (n, s) => if member n places then NONE else SOME s) typeBlocks
      val (above, out, waiting) = ready ([], declared)
      val os = TextIO.openOut target
      val _ = (TextIO.output (os, String.concatWith "\n"
                 ("# GENERATED FILE - DO NOT EDIT BY HAND. From " ^ origin ^ " by tools/mktd3_library_to_obt.py." :: "" ::
                  first @ out @ assembled (theorems, above, waiting) @ List.map discouraged labels)); TextIO.closeOut os)
    in { written = List.length (List.filter (fn ThmItem r => #proof r <> Const (#name r) | _ => false) items)
                   - List.length (List.filter (fn (n, _) => List.exists (fn r : Theorem => #name r = n) records) (!leftOut)),
         leftOut = List.rev (!leftOut) } end

  fun translateTheorems { theorems : Theorem list, origin : string, typesFile : string, target : string } =
    translateItems { items = List.map ThmItem theorems, folding = { abbrevs = [], expand = fn t => t },
                     origin = origin, typesFile = typesFile, target = target, originsOf = fn _ => [], labels = [], defined = [],
                     definitionOf = fn _ => NONE }

  (* the records of VerifiedTheorems.allTheorems *)
  fun translate { typesFile : string, target : string } =
    translateTheorems
      { theorems = List.map (fn r : VerifiedTheorems.TheoremRecord => { name = #name r, statement = #statement r, proof = #proofProgram r })
                     VerifiedTheorems.allTheorems,
        origin = "program/mktd3/library/verified_theorems.ML", typesFile = typesFile, target = target }

  (* The theorems and abbreviations of a .mktd3 file of the term layer and the files it uses, each checked by
     the MKTD3 pedestal first (stage 1, decision mktd3/two-stages). [WHY] The terms are written as the files
     write them, each abbreviation used by its name (decision mktd3/no-repetition); only the notations that
     a theory file writes in its own way are expanded. *)
  fun translateNbg { source : string, shown : string, typesFile : string, target : string } =
    let
      val checked = PedestalTermReader.checkEntries LibraryBase.globalTheoremContext (PedestalTermReader.readEntries source)
      val all = PedestalTermReader.abbreviationsOf source
      fun isNotation n = List.exists (fn m => m = n) PedestalTermReader.notations
      fun N t = PedestalTermReader.expand source (List.filter (isNotation o #1) all) t
      fun X t = PedestalTermReader.expand source all t
      fun peel 0 t acc = (List.rev acc, t)
        | peel k (Lam (x, a, b)) acc = peel (k - 1) b ((x, a) :: acc)
        | peel _ t acc = (List.rev acc, t)
      fun item (_, PedestalTermReader.SourceAbbrev { kind, name, params, ty, term }) =
            if isNotation name then NONE
            else
              let
                val k = List.length params
                val (ps, body) = peel k (N term) []
              in SOME (AbbrevItem { word = PedestalTermReader.kindWord kind, name = name, params = ps,
                                    ty = Option.map (fn t => #2 (peel k (N t) [])) ty, body = body }) end
        | item (_, PedestalTermReader.SourceTheorem { name, statement, proof }) =
            let
              val proof' = case proof of
                               SOME p => N p
                             | NONE => #proof (valOf (List.find (fn th => #name th = name) checked))
            in SOME (ThmItem { name = name, statement = N statement, proof = proof' }) end
        | item (_, PedestalTermReader.SourceSection heading) = SOME (HeadingItem heading)
        | item (_, PedestalTermReader.SourceType t) = SOME (TypeItem t)
        | item _ = NONE
      val items = List.mapPartial item (PedestalTermReader.sourceEntries source)
      val abbrevs = List.mapPartial (fn AbbrevItem { name, params, ... } => SOME (name, params) | _ => NONE) items
      (* The axioms that docs/generated/MKTD3_AXIOM_FOOTPRINT.txt lists; an axiom that is no record uses itself. The pedestal checked the
         definitions and the abbreviations too, and a record is in MKTD2 if its statement and its proof keep the rules of MKTD2. *)
      fun originsOf name =
        let
          val axioms = List.filter VerifiedTheorems.startsWithAx
            (case VerifiedTheorems.recordNamed name of
                 SOME r => VerifiedTheorems.axiomsUsed r
               | NONE =>
                   if VerifiedTheorems.startsWithAx name then [name]
                   else case List.find (fn AbbrevItem a => #name a = name | _ => false) items of
                            SOME (AbbrevItem { body, ... }) => VerifiedTheorems.axiomsBehind (X body)
                          | _ => [])
        in List.map (fn system => (system, axioms)) (nameMKTD3 :: (if MKTD2Classification.inMKTD2 name then [nameMKTD2] else [])) end
      val definitions = List.mapPartial
        (fn (_, PedestalTermReader.SourceDefinition { form = PedestalTermReader.Equation, name, params, term, ... }) =>
              let val (ps, body) = peel (List.length params) (N term) []
              in if List.exists (fn n => List.exists (fn (m, _) => m = n) abbrevs) (E.constsOf body) then SOME (name, (ps, body)) else NONE end
          | _ => NONE) (PedestalTermReader.sourceEntries source)
      (* [WHY] If the equation of the file, unfolded, were not the one of the pedestal, the one of the pedestal would be written. *)
      fun definitionOf name =
        case (List.find (fn (n, _) => n = name) definitions, List.mapPartial (fn d => if E.definitionHead d = name then SOME d else NONE) (E.definitionTable ())) of
            (SOME (_, (ps, body)), [_]) =>
              (case equations { constants = ProofExpressionToPedestal.constantsContext, used = ref [], needed = ref [], abbrevs = [], expand = fn t => t } name of
                   [(xs, _, right)] =>
                     if length xs = length ps andalso
                        DependentSubstitution.alphaEq (X body) (ListPair.foldl (fn ((x, _), (p, _), t) => E.subst x (Var p) t) right (xs, ps))
                     then SOME (ps, body) else NONE
                 | _ => NONE)
          | _ => NONE
    in
      translateItems { items = items, folding = { abbrevs = abbrevs, expand = X }, originsOf = originsOf, definitionOf = definitionOf,
                       labels = VerifiedTheorems.discouraged, defined = List.map DependentEval.definitionHead (DependentEval.definitionTable ()), origin = shown, typesFile = typesFile, target = target }
    end

  (* The library as one .mktd3 file, the "mktd3" download of the outline: each line use "f.mktd3"; is replaced by the file f (its own use
     lines first), a file at most once, under one "theory MKTD3;" line. The line "# ---- f ----" stands right before the lines of f itself,
     after the files f uses, so that the file begins with the first definitions. *)
  fun writeBundle { source : string, target : string } =
    let
      val dir = OS.Path.dir source
      val seen = ref ([] : string list)
      fun used line =
        case String.tokens (fn c => c = #"\"") line of
            [u, f, ";"] => if String.isPrefix "use" (String.concat (String.tokens Char.isSpace u)) andalso
                              String.isSuffix ".mktd3" f then SOME f else NONE
          | _ => NONE
      fun file f =
        if List.exists (fn g => g = f) (!seen) then []
        else
          let val _ = seen := f :: !seen
              val lines = String.fields (fn c => c = #"\n") (readFile (OS.Path.concat (dir, f)))
              val uses = List.concat (List.map file (List.mapPartial used lines))
          in uses @ ["# ---- " ^ f ^ " ----"] @ List.filter (not o Option.isSome o used) lines end
      val header = "theory MKTD3;\n# The MKTD3 library in one file, with every proof; MKTD3.obt is the same as a theory file."
      fun theoryLine l = String.concat (String.tokens Char.isSpace l) = "theoryMKTD3;"
      val text = String.concatWith "\n" (header :: List.filter (not o theoryLine) (file (OS.Path.file source)))
      val os = TextIO.openOut target
      val () = (TextIO.output (os, text); TextIO.closeOut os)
      fun theorems entries = List.mapPartial
        (fn PedestalTermReader.Theorem { name, statement, proof, ... } => SOME (name, statement, proof) | _ => NONE) entries
      val (readBack, checked) = (theorems (PedestalTermReader.readEntries target), theorems (PedestalTermReader.readEntries source))
    in
      (* [WHY] Read back, the bundle must hold every checked theorem of the library, in its order, with the statement and proof that
         translateNbg checks, and nothing else: then it needs no second check. *)
      if readBack = checked then ()
      else raise Fail (target ^ ": its theorems are not the checked records of the library (" ^
                       Int.toString (List.length readBack) ^ " read back, " ^ Int.toString (List.length checked) ^ " checked)")
    end
end;
