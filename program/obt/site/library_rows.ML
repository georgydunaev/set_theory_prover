(* program/obt/site/library_rows.ML: what the outlines of the libraries (texts/) say of each block of a theory file, in the notation of the
   outline of its system, MKTD3 or ZFCT. Run by tools/library_outlines.py, which makes the pages of these rows.

   [WHY] type_theory_pages.ML prints one theory file with everything that it uses. The files of a library cannot be joined to one file, because
   two files that do not use each other may declare the same name; so each is read here after the files that it uses, as obt_files.ML does.
   Nothing is checked: that is done by tools/check_texts.py (decision mktd3/texts).
   Loaded after html_common.ML, minimal_system_pages.ML, obt_type_checker.ML, obt_files.ML, mktd3_pages.ML and zfct_notation.ML. *)

structure LibraryRows =
struct
local
  open ObtTypeChecker
  structure P = TypeTheoryPages
  (* [WHY] The libraries over one system are written in one call, and the notation of that system holds for the call. *)
  val current = ref MKTD3Pages.notation
  fun term t = #term (!current) [] t

  fun under premises t = let val N = !current in P.under N premises (fn scope => #term N scope t) end

  (* (kind, name, the block, the symbol that the row gives a type or a meaning, or "", statement). The rules of a TypeDeclaration follow it as
     rows of the kinds Rule, Empty (a section without a rule, with its comment) and Remark; they are lines of its row, no rows of their own.
     The remark above a block is left to the tool, which also knows examples and laws. *)
  fun rows written (TypeBlock (b, sections)) =
        let
          val w : TypeDeclarations.written = written b
          val (parameters, parts) = P.declaration (!current) (b, sections, {above = [], parameters = #parameters w, items = #items w})
          (* the symbol that a rule gives a type *)
          val symbols = List.concat (List.map (fn (s, rs) => ListPair.map (fn (n, { subject, ... } : Rule) =>
            (n, case subject of Sym (f, _) => if s = "Computation" orelse s = "Uniqueness" then "" else f | _ => "")) (TypeDeclarations.names (b, s, rs), rs)) sections)
          fun symbol n = case List.find (fn (m, _) => m = n) symbols of SOME (_, f) => f | NONE => ""
          fun row (MinimalSystemPages.RulePart (n, text)) = [("Rule", n, b, symbol n, text)]
            | row (MinimalSystemPages.EmptyPart (n, said)) = List.map (fn line => ("Empty", n, b, "", line)) said
            | row (MinimalSystemPages.RemarkPart line) = [("Remark", "", b, "", line)]
          val declared = if List.exists (fn (_, f) => f = b) symbols then b else ""
        in (MinimalSystemPages.type_declaration, b, b, declared, parameters) :: List.concat (List.map row parts) end
    | rows _ (ConstBlock (typings, computations)) =
        List.map (fn (n, r) => ("Def", n, n, n, P.rule_text (!current) r)) typings @
        List.mapPartial (fn (n, section, r) => if section = "Typing" then NONE else SOME ("Rul", n, #1 (hd typings), "", P.rule_text (!current) r))
          (P.constant_rules (typings, computations))
    | rows _ (AxiomBlock (n, premises, t)) = [("Axm", n, n, n, under premises t)]
    | rows _ (TheoremBlock (n, t, _)) = [("Thm", n, n, n, term t)]
    | rows _ (SchemaBlock (n, premises, t, _)) = [("Thm", n, n, n, under premises t)]
    | rows _ (AbbrevBlock ("abbrevPrf", n, premises, SOME t, _)) = [("Thm", n, n, n, under premises t)]
    | rows _ (AbbrevBlock (_, n, premises, _, body)) = [("Def", n, n, n, #definition (!current) (n, premises, body))]

  fun content path = let val file = TextIO.openIn path in TextIO.inputAll file before TextIO.closeIn file end
in
  (* The text of an Empty or a Remark is the plain comment.
     files: each file with the numbers of the files that it uses, which stand before it. A row is a line of five fields: kind, name, block, symbol
     and the html of the statement, in which the address of a sign is "@" and its symbol. *)
  fun write (notation : P.notation) (output : string) (files : (string * int list) list) =
    let
      val () = current := notation
      val out = TextIO.openOut output
      fun one ((path, used), (number, cited)) =
        let
          val text = content path
          val blocks = readAfter (List.concat (List.map (fn i => Vector.sub (Vector.fromList (List.rev cited), i)) used)) text
          val found = TypeDeclarations.read ["Type"] text
          fun written b = case List.find (fn (_, name, _) => name = b) found of
              SOME (_, _, w) => w | NONE => raise Fail (path ^ ": the block " ^ b ^ " does not begin a line")
          fun row (kind, name, block, symbol, text) =
            TextIO.output (out, String.concatWith "\t"
              [Int.toString number, kind, name, block, symbol, if kind = "Empty" orelse kind = "Remark" then text else MarkedSigns.html (fn e => SOME ("@" ^ e)) text] ^ "\n")
        in List.app (fn b => List.app row (rows written b)) blocks;
           (number + 1, List.mapPartial ObtFiles.cited blocks :: cited)
        end
    in ignore (List.foldl one (0, []) files); TextIO.closeOut out end
end
end;
