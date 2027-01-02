(**
  set_theory_prover/program/mktd2/site/MKTD2_html_generator.ML
  The pages and data files of MKTD2, the strict part of the shared dependent-type pedestal (every
  type is a predicate on classes; FACTBOOK.md, docs/reference/models/mktd2_model.tex, #8231): one page per
  MKTD2 record and per checked proof, the outline, the list of entries, the index, and the data
  files MKTD2_library.json, MKTD2.mktd2 and MKTD2_outline.txt. Membership: mktd2_classification.ML.
  Symbols are those of the shared pedestal. [WHY] Their pages, under MKTD3/symbols/, are written here: the pages
  of MKTD3 are printed from its theory file (obt/site/mktd3_pages.ML), without the pedestal.
  Rendering: mktd3/site/dependent_html_common.ML. Published by tools/publish_pages.py (owner MKTD2).

  Run alone: cd set_theory_prover/program && poly -q --use mktd2/site/MKTD2_html_generator.ML </dev/null
  (the site export runs it through export_MKTD2.ML, which checks the pedestal pass first).
**)

use "mktd3/site/dependent_html_common.ML";
val () = new_stage ();
val () = page_system := nameMKTD2;
val () = page_generator := "mktd2/site/MKTD2_html_generator.ML";
(* links to MKTD2 records stay in MKTD2/ (mktd3_symbol_references.ML: recordSystem) *)
val () = References.strictPages := true;

val _ =
  let
    val (recRows, declRows) = outline_parts ()
    val row = outline_row
    val declsOf = outline_decls_of declRows
    val records2 = List.filter (fn th => MKTD2Classification.inMKTD2 (#name th)) VerifiedTheorems.allTheorems
    val () = check_shared_theorems nameMKTD2 (fn n =>
               List.exists (fn th => #name th = n) records2 orelse
               List.exists (fn d => #kind d = References.Axiom andalso MKTD2Classification.declarationInMKTD2 (#name d)
                                    andalso "pedestal__" ^ #name d = n) (#declarationPages index))
    val _ = List.app write_record records2
    (* [WHY] #8233: the axioms and postulates of the pedestal that are in MKTD2 have pages under MKTD2/
       (References.declarationHref); symbols stay MKTD3's (one pedestal signature). *)
    val _ = List.app write_declaration
              (List.filter (fn d => (#kind d = References.Postulate orelse #kind d = References.Axiom) andalso
                                    MKTD2Classification.declarationInMKTD2 (#name d)) (#declarationPages index))
    (* [WHY] #8231: the MKTD2 outline lists the records of MKTD2 and the types, type formers,
       symbols and strict constants of the shared signature, in the sections of the MKTD3 spec;
       sections left empty are dropped. *)
    fun recName (_, _, name, _, _, _) = name
    val recRows2 = List.filter (MKTD2Classification.inMKTD2 o recName) recRows
    fun strictDecl (_, _, name, _, _, _) = not (isSome (MKTD2Classification.constantFault name))
    val declRows2 = List.filter (fn r => strictDecl r andalso not (is_type_row (recName r))) (declsOf "Typ" @ declsOf symbolWord)
    val names2 = List.map recName (recRows2 @ declRows2)
    fun keep (OlsEntry e) = List.exists (fn n => n = e) names2
      | keep _ = true
    fun prune nodes =
      List.mapPartial (fn OlSection {title, expanded, mark, children} =>
                            (case prune children of
                               [] => NONE
                             | cs => SOME (OlSection {title = title, expanded = expanded,
                                                      mark = mark, children = cs}))
                        | n => SOME n) nodes
    val isAxiom = fn (r : outline_row) => hd (String.tokens Char.isSpace (#kind r)) = "Axm"
    val (axiomRows, rows2) = List.partition isAxiom (List.map row recRows2)
    val tree2 = outline_with_assumptions
                  {axiomRows = axiomRows, declsOf = fn k => List.filter strictDecl (declsOf k),
                   tree = prune (outline_tree {spec = List.filter keep (read_nbg_outline_spec "mktd3/theories/library.mktd3"),
                                               items = rows2 @ type_rows @ List.map row declRows2,
                                               lemmas = [], places = [], follows = fn _ => NONE, extra = fn _ => NONE})}
    (* What MKTD2 leaves out of the library and of the postulates of MKTD3, each with the reason of the classification. *)
    val leftOut = List.mapPartial (fn (name, MKTD2Classification.MKTD3Only why) => SOME (name, why) | _ => NONE) (MKTD2Classification.all ()) @
                  List.mapPartial (fn r => Option.map (fn why => (recName r, why)) (MKTD2Classification.constantFault (recName r))) (declsOf "Pst")
    fun leftOutNote (name, why) =
      let val page = case References.lookup name of SOME d => References.declarationHref d | NONE => References.recordPage name
      in OlNote {html = outline_comment_span (htAA [htAttr "href" page] (html_escape name) ^ html_escape (": " ^ why)) ^ "\n",
                 text = outline_comment_text (name ^ ": " ^ why) ^ "\n"} end
    val tree2 = tree2 @ [OlSection {title = "Only in " ^ nameMKTD3 ^ ", with the rule of " ^ nameMKTD2 ^ " that each breaks", expanded = true, mark = Unmarked,
                                    children = List.map leftOutNote leftOut}]
    val note = "The restrictions of " ^ nameMKTD2 ^ " are not in the rules of the types: docs/reference/rules/mktd2_rules.tex."
    val tree2 = OlNote {html = outline_comment_html note ^ "\n", text = outline_comment_text note ^ "\n"} :: prepare_dependent_outline tree2
    val _ = write_both (outline_text_file nameMKTD2) (outline_text
      {system = nameMKTD2,
       source = "set_theory_prover/program/mktd3/library/verified_theorems.ML; membership: program/mktd2/mktd2_classification.ML",
       generator = "set_theory_prover/program/mktd2/site/MKTD2_html_generator.ML (outline2_rows)",
       sections = SOME "set_theory_prover/program/mktd3/theories/library.mktd3",
       kinds = "Def Axm Thm, with Schema for a schema; declarations: TypeDeclaration Typ Symb Axm Pst Notation",
       tree = tree2})
    (* [WHY] (operator, 2026-12-20) MKTD2.mktd2: the MKTD3 source with only the MKTD2 records. Read back,
       every theorem in it must be an MKTD2 record with the statement and proof that the MKTD3 library
       checked, so the file needs no second check. *)
    val mktd2Source = PedestalTermReader.subsetSource nameMKTD2 TheorySource.library MKTD2Classification.inMKTD2
    val checked = List.mapPartial (fn PedestalTermReader.Theorem { name, statement, proof, ... } => SOME (name, (statement, proof)) | _ => NONE)
                    VerifiedTheorems.libraryEntries
    val tmp = OS.FileSys.tmpName () ^ ".mktd2"  (* the extension names the theory *)
    val () = let val os = TextIO.openOut tmp in TextIO.output (os, mktd2Source); TextIO.closeOut os end
    val readBack = PedestalTermReader.readEntries tmp before OS.FileSys.remove tmp
    fun sameAsChecked (PedestalTermReader.Theorem { name, statement, proof, ... }) =
          MKTD2Classification.inMKTD2 name andalso
          (case List.find (fn (n, _) => n = name) checked of SOME (_, sp) => sp = (statement, proof) | NONE => false)
      | sameAsChecked _ = true
    val () = case List.filter (not o sameAsChecked) readBack of
                 [] => ()
               | PedestalTermReader.Theorem { name, ... } :: _ => raise Fail (outline_mktd2_file ^ ": " ^ name ^ " is not the checked MKTD2 record")
               | _ => raise Fail outline_mktd2_file
    val _ = write_both outline_mktd2_file mktd2Source
    val _ = write_both (outline_mktd2_stem ^ ".html")
              (outline_document (nameMKTD2, outline_number_width tree2, outline_tree_html tree2))
    (* the entries of MKTD2: number, kind (with Schema), name; and the same records as JSON *)
    fun kindLabel th =
      (case VerifiedTheorems.proofKind th of
         VerifiedTheorems.Derived => "Thm" | VerifiedTheorems.Definitional => "Def" | VerifiedTheorems.Axiomatic => "Axm") ^
      (if MKTD2Classification.isSchema (#name th) then " " ^ schemaWord else "")
    val _ = write_both mktd2_entries_page (make_page ("Entries",
      Int.toString (List.length records2) ^ " of " ^ Int.toString (List.length VerifiedTheorems.allTheorems) ^
      " records of the shared library are " ^ nameMKTD2 ^ " records; each is also an " ^ nameMKTD3 ^ " record.",
      htUlA [htAttr "class" "entry-index"] (
        String.concat (List.map (fn th =>
          htLi (htCode ("NBG-" ^ pad3 (#id th)) ^ " " ^ htSpan (kindLabel th) ^ " " ^
                htAA [htAttr "href" (References.recordPage (#name th))] (htCode (html_escape (#name th))))) records2))))
    val _ = write_both (mktd2_library_stem ^ ".json")
      ("{\n" ^
       "  \"_provenance\": \"AUTO-GENERATED by set_theory_prover/program/mktd2/site/MKTD2_html_generator.ML from verified_theorems.ML and mktd2_classification.ML. DO NOT EDIT BY AI OR HAND.\",\n" ^
       "  \"system\": \"" ^ nameMKTD2 ^ "\",\n" ^
       "  \"total_count\": " ^ Int.toString (List.length records2) ^ ",\n" ^
       "  \"schemata\": [" ^ String.concatWith ", " (List.map (fn th => "\"" ^ #name th ^ "\"")
                                (List.filter (fn th => MKTD2Classification.isSchema (#name th)) records2)) ^ "],\n" ^
       "  \"theorems\": [\n" ^ String.concatWith ",\n" (List.map thm_to_json records2) ^ "\n  ]\n}\n")
    val _ = write_both (UsedBy.page nameMKTD2) (make_page (UsedBy.page_title, "read off the proofs of the records", most_used_body ()))
    val _ = write_both (system_index_page nameMKTD2) (make_page ("Index", "Strict dependent types: every type is a predicate on classes",
      htP ("The records of the shared pedestal that satisfy the strict rules of " ^ nameMKTD2 ^
           " (no " ^ DependentSyntax.largeTypeWord ^ " as a value, data functions only over set-elemented domains, small W arities). " ^
           "A schema has metavariables for types, predicates or operations. The other records are " ^ nameMKTD3 ^ " only.") ^
      htUl (String.concat (map (fn (href, label) => htLi (htAA [htAttr "href" href] label))
        [(outline_mktd2_stem ^ ".html", nameMKTD2 ^ " outline"), (mktd2_entries_page, nameMKTD2 ^ " entries"),
         (UsedBy.page nameMKTD2, UsedBy.page_title),
         (mktd2_library_stem ^ ".json", nameMKTD2 ^ " records (JSON)"), (outline_mktd3_stem ^ ".html", nameMKTD3 ^ " outline"),
         ("../syntaxes/mktd2_syntax.pdf", nameMKTD2 ^ " syntax (PDF)"),
         ("../syntaxes/mktd2_file_syntax.pdf", "Syntax of .mktd2 files (PDF)"),
         ("../rules/mktd2_rules.pdf", nameMKTD2 ^ " rules (PDF)"),
         ("../models/mktd2_model.pdf", nameMKTD2 ^ " model (PDF)")]))))
    val _ = print ("Successfully generated the " ^ nameMKTD2 ^ " pages (" ^ Int.toString (List.length records2) ^ " records)\n")
  in
    ()
  end;

(* the pages of the symbols of the pedestal, and their index: pages of MKTD3, which link to its records *)
val () = page_system := nameMKTD3;
val () = References.strictPages := false;
val _ =
  let
    fun write_reference {href, title, explanation, target, related} =
      let val decl = case target of NONE => ""
                | SOME name => htP (htAA [htAttr "href" (declaration_page name)] name)
      in write_both href (entity_page (title, htSectionA [htAttr "class" "entries-section"]
           (htP explanation ^ decl ^ evidence related))) end
    fun index_list link_class entries = htUl (String.concat (map (fn (href, label) =>
      htLi (htAA [htAttr "class" link_class, htAttr "href" href] (html_escape label))) entries))
    val symbols = map (fn d => (#href d, #name d)) (#symbols index)
    val notation = map (fn n => (#href n, #title n)) (#notation index)
    val shared = map (fn stem => ("symbols/" ^ stem ^ ".html", stem)) (#shared index)
    val _ = write_both (References.symbolPage "index") (make_page ("Symbol index", "Pedestal symbols and notation",
      htH2 "Pedestal symbols" ^ index_list "pedestal-symbol" symbols ^
      htH2 "Notation" ^ index_list "sym-link" (notation @ shared)))
    val _ = List.app write_declaration (#symbols index)
  in List.app write_reference (#notation index) end;

val _ = publish_pages nameMKTD2 (!stage_dir);
