(**
  program/mktd1/site/latex_statements.ML
  The statement of every MKTD1A entry as plain LaTeX, for the book (foundations, \pedestalstmt; #8088).
  The pages of the site show no LaTeX.
**)

structure LatexStatements =
struct

  (* Emit plain LaTeX statement files <EntryId>.tex (#8088) for the book's \pedestalstmt.
     [WHY] Only the book reads them (the site keeps no copy), so they go to
     foundations/generated/latex; with an overridden output directory (heap debugging, tests)
     they go to <override>/latex instead and the book is left alone. *)
  fun emit_latex_statement_files entries_and_asts : int =
    let
      val (gen_dir, ltx_dir) =
        case generated_out_dir_override of
            SOME _ => (generated_out_dir, generated_out_dir ^ "/latex")
          | NONE => ("../../foundations/generated", "../../foundations/generated/latex")
      val _ = (OS.FileSys.mkDir gen_dir handle _ => ())
      val _ = (OS.FileSys.mkDir ltx_dir handle _ => ())
      fun emit_one (((_, title, status, _, _, _), proof_status), (_, ename, _, _, _)) =
        let
          val c_title = clean_plain_text title
          val c_status = clean_plain_text status
          val c_proof = clean_plain_text proof_status
          val ltx_stmt = TreePrinter.latex (#formula (texts_of ename))
          val _ = if ltx_stmt = "" then raise Fail ("no LaTeX statement for " ^ ename) else ()
          val tex_content =
            "% AUTO-GENERATED FILE -- DO NOT EDIT BY HAND (GitLab #8088)\n" ^
            "% Entry: " ^ ename ^ " (" ^ c_title ^ ")\n" ^
            "% Kind: " ^ c_status ^ " | Verification: " ^ c_proof ^ "\n" ^
            "% Generator: set_theory_prover/program/mktd1/site/latex_statements.ML via export_MKTD1A.ML\n" ^
            "\\ensuremath{" ^ ltx_stmt ^ "}%\n"
          val filename = ename ^ ".tex"
        in
          write_file (ltx_dir ^ "/" ^ filename) tex_content;
          filename
        end
      val written = map emit_one entries_and_asts
      val dir = OS.FileSys.openDir ltx_dir
      fun collect acc =
        case OS.FileSys.readDir dir of
            NONE => acc
          | SOME name => collect (name :: acc)
      val files = collect []
      val _ = OS.FileSys.closeDir dir
      fun retire name =
        if String.isSuffix ".tex" name andalso not (List.exists (fn f => f = name) written) then
          let
            val path = ltx_dir ^ "/" ^ name
            val input = TextIO.openIn path
            val first = TextIO.inputLine input
            val _ = TextIO.closeIn input
          in
            case first of
                SOME line => if String.isPrefix "% AUTO-GENERATED FILE -- DO NOT EDIT BY HAND" line
                             then OS.FileSys.remove path else ()
              | NONE => ()
          end
        else ()
      val _ = List.app retire files
    in
      List.length written
    end

end;
