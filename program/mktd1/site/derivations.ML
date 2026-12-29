(**
  program/mktd1/site/derivations.ML
  The derivations that this export publishes: their names, their addresses and their data. MKTD1A/proofs/NAME.json is
  the data of one, and js/derivation.js of the site draws it on the page derivation.html?name=NAME.
  Loaded by MKTD1A_html_generator.ML, after the files it loads before this one.

  [WHY] (operator, 2026-12-27) A wrong link or colour must be impossible, not found by a check. So the sort of every
  part is a constructor here and a type of JSON value in the file, never something read from the characters of a text:
  a string is text and never becomes a link; a number is the position of a step or of a name among the lines
  of the same file. The types result and alias are abstract, and their values come only from the tables of the pages
  that this export writes, so a citation of a page that does not exist cannot be written down.
**)

signature DERIVATIONS =
sig
  type result                                    (* a theorem or library lemma with a derivation *)
  val lemmas : (string * Thm) list               (* the library lemmas that are not entries of the index *)
  val all : (result * Thm) list
  val find : string -> result option
  val the : string -> result                     (* raises Fail if there is no such derivation *)
  val name : result -> string

  datatype place = Conclusion | StepNumber of int
  val page : string
  val address : result -> string                 (* from the folder of the page *)
  val place_id : place -> string                 (* the id of a place on the page, for js/derivation.js the same *)
  val place_address : result * place -> string

  type rule
  val rule : Prf -> rule                         (* the constructor or the proof alias at the root of a proof *)

  type text = DerivationNames.piece list
  datatype premise = Step of int | Result of result
  type step = {rule : rule, premises : premise list, theory : text, context : text, formula : text}
  datatype line = NameLine of DerivationNames.name | StepLine of step
  type derivation = {postulates : string list, lines : line list}
  val read_rule : rule -> DerivationReader.rule             (* what the reader gives for the rule and the premise *)
  val read_premise : premise -> DerivationReader.premise
  val json : derivation -> string
  val file : result -> string                    (* the file of the data, in the stage of the export *)
end;

structure Derivations :> DERIVATIONS =
struct
  type result = string
  (* [WHY] A lemma with the statement of a theorem of the index is that entry; it is listed once, as the entry.
     A lemma with the statement of a definition (lem_dunaev_pair_marks) is listed: a definition has no derivation
     page, and proofs cite the lemma. #8220: a lemma verified twice is recorded the second time as the citation of its
     own name; its pages show the lemma with its own proof. *)
  val theorems =
    List.mapPartial (fn ((num, _, status, _, _, _), _) =>
        if String.isPrefix "Theorem" (clean_plain_text status) then
          let val n = lookup_entry_name (clean_plain_text num) in Option.map (fn th => (n, th)) (EntryProofs.witness n) end
        else NONE) all_pedestal_entries
  val lemmas =
    let
      val statements = List.map (Thm.Stmt_Expression o #2) theorems
      fun isEntry th = let val st = Thm.Stmt_Expression th in List.exists (fn st' => st' = st) statements end
    in List.filter (not o isEntry o #2) (List.map (fn (l, th) => (l, EntryProofs.own_proof th)) (DefGen.lemmas ())) end
  val all = theorems @ lemmas
  val table : result HashArray.hash = HashArray.hash 2048
  val _ = List.app (fn (n, _) =>
            case HashArray.sub (table, n) of
                NONE => HashArray.update (table, n, n)
              | SOME _ => raise Fail ("two derivations have the name " ^ n)) all
  fun find n = HashArray.sub (table, n)
  fun the n = case find n of SOME r => r | NONE => raise Fail ("no derivation has the name " ^ n)
  fun name r = r

  datatype place = Conclusion | StepNumber of int
  val page = "derivation.html"
  fun address r = page ^ "?name=" ^ r
  fun place_id Conclusion = "conclusion"
    | place_id (StepNumber n) = "step-" ^ Int.toString n
  fun place_address (r, p) = address r ^ "#" ^ place_id p

  datatype rule = Constructor of string * string option | Alias of string
  fun rule (p as Prf_id raw) =
    case raw of
        PAlias_prf (nm, _, _) =>
          if List.exists (fn (a, _) => a = nm) (!SeqKitBase.alias_notes) then Alias nm
          else raise Fail ("no page is written for the proof alias " ^ nm)
      | PPedestalDef_prf (id, _) => Constructor (ProofPasses.ctor_name raw, SOME id)
      | PBinderDef_prf (id, _, _, _) => Constructor (ProofPasses.ctor_name raw, SOME id)
      | _ => Constructor (ProofPasses.ctor_name raw, NONE)

  type text = DerivationNames.piece list
  datatype premise = Step of int | Result of result
  type step = {rule : rule, premises : premise list, theory : text, context : text, formula : text}
  datatype line = NameLine of DerivationNames.name | StepLine of step
  type derivation = {postulates : string list, lines : line list}
  fun read_rule (Constructor c) = DerivationReader.Constructor c | read_rule (Alias a) = DerivationReader.Alias a
  fun read_premise (Step n) = DerivationReader.Step n | read_premise (Result r) = DerivationReader.Result r

  fun str s = "\"" ^ json_escape s ^ "\""
  fun list f xs = "[" ^ String.concatWith "," (List.map f xs) ^ "]"
  (* one element on a line, so that a changed step is a changed line *)
  fun lines f [] = "[]"
    | lines f xs = "[\n" ^ String.concatWith ",\n" (List.map f xs) ^ "\n]"
  (* a text without names is a string, any other a list of strings and numbers; -5: name 5 in brackets *)
  fun text [DerivationNames.Text s] = str s
    | text pieces = list (fn DerivationNames.Text s => str s
                           | DerivationNames.Name (n, brackets) => (if brackets then "-" else "") ^ Int.toString n) pieces
  fun rule_json (Alias nm) = "\"alias\":" ^ str nm
    | rule_json (Constructor (c, NONE)) = "\"rule\":" ^ str c
    | rule_json (Constructor (c, SOME id)) = "\"rule\":" ^ str c ^ ",\"definition\":" ^ str id
  fun step ({rule, premises, theory, context, formula} : step) =
    "{" ^ rule_json rule ^
    (case premises of [] => "" | _ => ",\"premises\":" ^ list (fn Step n => Int.toString n | Result r => str r) premises) ^
    ",\"sequent\":[" ^ text theory ^ "," ^ text context ^ "," ^ text formula ^ "]}"
  fun sort_word DerivationNames.Context = "context"
    | sort_word DerivationNames.Formula = "formula"
    | sort_word DerivationNames.Term = "term"
  fun line (NameLine (sort, t)) = "{" ^ str (sort_word sort) ^ ":" ^ text t ^ "}"
    | line (StepLine s) = step s
  fun json ({postulates, lines = ls} : derivation) =
    "{\n\"postulates\":" ^ list str postulates ^ ",\n\"lines\":" ^ lines line ls ^ "\n}\n"
  (* the folder of the published site, so tools/publish_pages.py keeps the path *)
  fun file r = nameMKTD1A ^ "/proofs/" ^ r ^ ".json"
end;
