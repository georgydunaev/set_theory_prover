(* program/obt/site/library_rows.ML: what the outlines of the libraries (texts/) say of each block of a theory file, in the notation of the
   MKTD3 outline. Run by tools/library_outlines.py, which makes the pages of these rows.

   [WHY] type_theory_pages.ML prints one theory file with everything that it uses. The files of a library cannot be joined to one file, because
   two files that do not use each other may declare the same name; so each is read here after the files that it uses, as obt_files.ML does.
   Nothing is checked: that is done by tools/check_texts.py (decision mktd3/texts).
   Loaded after html_common.ML, minimal_system_pages.ML, obt_type_checker.ML, obt_files.ML and mktd3_pages.ML. *)

structure LibraryRows =
struct
local
  open ObtTypeChecker
  structure P = TypeTheoryPages
  val N = MKTD3Pages.notation
  val term = #term N

  fun under premises shown =
    if List.null premises then shown
    else String.concatWith ", " (List.map (P.premise N) premises) ^ " " ^ s_derives ^ " " ^ shown

  (* (kind, name, the block, the symbol that the row gives a type or a meaning, or "", statement) *)
  fun rules_of (block, rules) =
    ListPair.map (fn (name, (section, r as { subject, ... } : Rule)) =>
        ("Rul", name, block, case subject of Sym (f, _) => if section = "Computation" orelse section = "Uniqueness" then "" else f | _ => "",
         P.rule_text N r))
      (P.distinct (List.map P.rule_name rules), rules)
  fun rows (TypeBlock (b, sections)) = rules_of (b, List.concat (List.map (fn (s, rs) => List.map (fn r => (s, r)) rs) sections))
    | rows (ConstBlock (typings, computations)) =
        List.map (fn (n, r) => ("Def", n, n, n, P.rule_text N r)) typings @
        rules_of (#1 (hd typings), List.map (fn r => ("Computation", r)) computations)
    | rows (AxiomBlock (n, premises, t)) = [("Axm", n, n, n, under premises (term t))]
    | rows (TheoremBlock (n, t, _)) = [("Thm", n, n, n, term t)]
    | rows (SchemaBlock (n, premises, t, _)) = [("Thm", n, n, n, under premises (term t))]
    | rows (AbbrevBlock ("abbrevPrf", n, premises, SOME t, _)) = [("Thm", n, n, n, under premises (term t))]
    | rows (AbbrevBlock (_, n, premises, _, body)) = [("Def", n, n, n, #definition N (n, premises, body))]

  fun content path = let val file = TextIO.openIn path in TextIO.inputAll file before TextIO.closeIn file end
in
  (* files: each file with the numbers of the files that it uses, which stand before it. A row is a line of five fields: kind, name, block, symbol
     and the html of the statement, in which the address of a sign is "@" and its symbol. *)
  fun write (output : string) (files : (string * int list) list) =
    let
      val out = TextIO.openOut output
      fun one ((path, used), (number, cited)) =
        let
          val blocks = readAfter (List.concat (List.map (fn i => Vector.sub (Vector.fromList (List.rev cited), i)) used)) (content path)
          fun row (kind, name, block, symbol, text) =
            TextIO.output (out, String.concatWith "\t"
              [Int.toString number, kind, name, block, symbol, MarkedSigns.html (fn e => SOME ("@" ^ e)) text] ^ "\n")
        in List.app (fn b => List.app row (rows b)) blocks;
           (number + 1, List.mapPartial ObtFiles.cited blocks :: cited)
        end
    in ignore (List.foldl one (0, []) files); TextIO.closeOut out end
end
end;
