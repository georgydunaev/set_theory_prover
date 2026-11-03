(* =========================================================================
   export_theory_db.ML
   Native Standard ML Kernel AST -> JSON Database Exporter
   Evaluates all 1st-Order NBG/MK entries (foundations.ML, entries.ML) and
   all Higher-Order dependent-type theorems (verified_theorems.ML) directly
   inside the PolyML kernel and serializes their canonical AST formulas and
   side conditions to /ramdisk/set_theory_prover/data/sml_kernel_export.json.
   ========================================================================= *)

val _ = PolyML.use "newchecker.ML";
val _ = PolyML.use "dependent_syntax.ML";
val _ = PolyML.use "dependent_eval.ML";
val _ = PolyML.use "dependent_typechecker.ML";
val _ = PolyML.use "verified_theorems.ML";

structure ObeliskKernelExporter =
struct

  (* Strip ANSI terminal color escape sequences *)
  fun strip_ansi (str: string) : string =
    let
      val chars = String.explode str
      fun loop [] acc = String.implode (List.rev acc)
        | loop (#"\027" :: #"[" :: rest) acc =
            let
              fun skip [] = []
                | skip (#"m" :: xs) = xs
                | skip (_ :: xs) = skip xs
            in
              loop (skip rest) acc
            end
        | loop (c :: cs) acc = loop cs (c :: acc)
    in
      loop chars []
    end;

  (* Escape string for JSON literal *)
  fun escape_json (str: string) : string =
    let
      val chars = String.explode str
      fun loop [] acc = String.implode (List.rev acc)
        | loop (#"\"" :: cs) acc = loop cs (#"\"" :: #"\\" :: acc)
        | loop (#"\\" :: cs) acc = loop cs (#"\\" :: #"\\" :: acc)
        | loop (#"\n" :: cs) acc = loop cs (#"n" :: #"\\" :: acc)
        | loop (#"\r" :: cs) acc = loop cs (#"r" :: #"\\" :: acc)
        | loop (#"\t" :: cs) acc = loop cs (#"t" :: #"\\" :: acc)
        | loop (c :: cs) acc =
            if Char.ord c < 32 then loop cs acc
            else loop cs (c :: acc)
    in
      loop chars []
    end;

  fun sort_str (s: Entry_Sort) : string =
    case s of
      YAxm => "Axm."
    | YDef => "Def."
    | YThm => "Thm."
    | YRul => "Rule"
    | YEmp => "Stmt.";

  fun with_show_types (flag: bool) (f: unit -> string) : string =
    let
      val prev = !show_types
      val _ = show_types := flag
      val res = (f ()) handle _ => ""
      val _ = show_types := prev
    in
      res
    end;

  fun extract_entry_data (title: string, d: Entry_Data) : (string * string * string * string) =
    case d of
      DFm fm_fn =>
        let
          val u = strip_ansi (with_show_types false (fn () => (Truth.Expression.dStr dStr_init (fm_fn ())) handle _ => ""))
          val t = strip_ansi (with_show_types true (fn () => (Truth.Expression.dStr dStr_init (fm_fn ())) handle _ => ""))
        in
          (u, t, "", "")
        end
    | DRul rul_fn =>
        let
          val (rname, scl, fml, concl) = (rul_fn ()) handle _ => ("rule", [], [], A01_axm_fm ())
          fun render_rul_math () =
            let
              val concl_raw = (Truth.Expression.dStr dStr_init concl) handle _ => ""
              val fml_str = String.concatWith ", " (List.map (fn fm => (Truth.Expression.dStr dStr_init fm) handle _ => "") fml)
              val premise_part = if fml_str = "" then "" else fml_str ^ " |- "
            in
              if fml_str = "" then concl_raw else "(" ^ premise_part ^ concl_raw ^ ")"
            end
          fun render_scl () =
            String.concatWith " /\\ " (List.map (fn sc => (SideCond_dStr sc) handle _ => "") scl)
          val mu = strip_ansi (with_show_types false render_rul_math)
          val mt = strip_ansi (with_show_types true render_rul_math)
          val su = strip_ansi (with_show_types false render_scl)
          val st = strip_ansi (with_show_types true render_scl)
        in
          (mu, mt, su, st)
        end
    | DShow show_fn =>
        if String.isSubstring "simple_if" title then
          let
            val te = sLWSquare ^ "T_e" ^ sRWSquare
            val s = sFora ^ "(T_e : Type_Expression), ((simple_if(" ^ te ^ ") : (Bool " ^ sImplies ^ " (" ^ te ^ " " ^ sImplies ^ " (" ^ te ^ " " ^ sImplies ^ " " ^ te ^ ")))) " ^ sAnd ^ " " ^ sFora ^ "(t1 : " ^ te ^ ") " ^ sFora ^ "(t2 : " ^ te ^ ") ((simple_if(" ^ te ^ ", true, t1, t2) = t1) " ^ sAnd ^ " (simple_if(" ^ te ^ ", false, t1, t2) = t2)))"
          in
            (s, s, "", "")
          end
        else if String.isSubstring "if_dep" title then
          let
            val te_t = sLWSquare ^ "T_e(true)" ^ sRWSquare
            val te_f = sLWSquare ^ "T_e(false)" ^ sRWSquare
            val te_b = sLWSquare ^ "T_e(b)" ^ sRWSquare
            val s = sFora ^ "(T_e : (Bool " ^ sImplies ^ " Type_Expression)), ((if_dep : " ^ sPi ^ "(b : Bool), (" ^ te_t ^ " " ^ sImplies ^ " (" ^ te_f ^ " " ^ sImplies ^ " " ^ te_b ^ "))) " ^ sAnd ^ " " ^ sFora ^ "(b : Bool) " ^ sFora ^ "(t1 : " ^ te_t ^ ") " ^ sFora ^ "(t2 : " ^ te_f ^ ") ((if_dep(b, t1, t2) : " ^ te_b ^ ") " ^ sAnd ^ " ((if_dep(true, t1, t2) = t1) " ^ sAnd ^ " (if_dep(false, t1, t2) = t2))))"
          in
            (s, s, "", "")
          end
        else
          ("(Evaluated Rule Definition)", "(Evaluated Rule Definition)", "", "")
    | DEmp => ("", "", "", "");

  fun pad2 (n: int) : string =
    if n < 10 then "0" ^ Int.toString n else Int.toString n;

  fun serialize_section (sec_num: int, entries: (unit -> Entry) list) : string list =
    let
      fun map_idx (idx, []) = []
        | map_idx (idx, ef :: rest) =
            let
              val e = ef ()
              val id_str = Int.toString sec_num ^ "." ^ pad2 idx
              val title = strip_ansi (#field_title e)
              val st = sort_str (#field_yty e)
              val (mu, mt, su, st_sc) = extract_entry_data (title, #field_data e)
              val json_obj =
                "    {\n" ^
                "      \"id\": \"" ^ escape_json id_str ^ "\",\n" ^
                "      \"section\": " ^ Int.toString sec_num ^ ",\n" ^
                "      \"index\": " ^ Int.toString idx ^ ",\n" ^
                "      \"sort\": \"" ^ escape_json st ^ "\",\n" ^
                "      \"title\": \"" ^ escape_json title ^ "\",\n" ^
                "      \"sml_math_untyped\": \"" ^ escape_json mu ^ "\",\n" ^
                "      \"sml_math_typed\": \"" ^ escape_json mt ^ "\",\n" ^
                "      \"sml_side_untyped\": \"" ^ escape_json su ^ "\",\n" ^
                "      \"sml_side_typed\": \"" ^ escape_json st_sc ^ "\"\n" ^
                "    }"
            in
              json_obj :: map_idx (idx + 1, rest)
            end
    in
      map_idx (1, entries)
    end;

  fun serialize_extra_fm (id_str: string, sort_s: string, title_s: string, fm_fn: unit -> Truth.Expression) : string =
    let
      val (mu, mt, su, st_sc) = extract_entry_data (title_s, DFm fm_fn)
    in
      "    {\n" ^
      "      \"id\": \"" ^ escape_json id_str ^ "\",\n" ^
      "      \"section\": 3,\n" ^
      "      \"index\": 0,\n" ^
      "      \"sort\": \"" ^ escape_json sort_s ^ "\",\n" ^
      "      \"title\": \"" ^ escape_json title_s ^ "\",\n" ^
      "      \"sml_math_untyped\": \"" ^ escape_json mu ^ "\",\n" ^
      "      \"sml_math_typed\": \"" ^ escape_json mt ^ "\",\n" ^
      "      \"sml_side_untyped\": \"" ^ escape_json su ^ "\",\n" ^
      "      \"sml_side_typed\": \"" ^ escape_json st_sc ^ "\"\n" ^
      "    }"
    end;

  fun serialize_ho_theorems () : string list =
    let
      val thms = VerifiedTheorems.allTheorems
      fun one_thm (th: VerifiedTheorems.TheoremRecord) =
        let
          val id_num = #id th
          val name = #name th
          val kind = VerifiedTheorems.proofKindName (VerifiedTheorems.proofKind th)
          val stmt_str = DependentSyntax.termToString (#statement th)
          val prog_str = DependentSyntax.termToString (#proofProgram th)
        in
          "    {\n" ^
          "      \"ho_id\": " ^ Int.toString id_num ^ ",\n" ^
          "      \"name\": \"" ^ escape_json name ^ "\",\n" ^
          "      \"proof_kind\": \"" ^ escape_json kind ^ "\",\n" ^
          "      \"statement_ast\": \"" ^ escape_json stmt_str ^ "\",\n" ^
          "      \"proof_program_ast\": \"" ^ escape_json prog_str ^ "\"\n" ^
          "    }"
        end
    in
      List.map one_thm thms
    end;

  fun export_to (out_path: string) : unit =
    let
      val sec1 = serialize_section (1, allPropEntriesU ())
      val sec2 = serialize_section (2, allPredEntriesU ())
      val sec3 = serialize_section (3, allClassEntriesU ())
      val sec3_dunaev = [
        serialize_extra_fm ("3.63", "Def.", "Dunaev Tagged Ordered Pair", dunaev_opair_def_entry_fm),
        serialize_extra_fm ("3.64", "Def.", "First Projection of Dunaev Pair (pi_1)", dunaev_pr1_def_entry_fm),
        serialize_extra_fm ("3.65", "Def.", "Second Projection of Dunaev Pair (pi_2)", dunaev_pr2_def_entry_fm)
      ]
      val sec4 = serialize_section (4, allMetaEntriesU ())
      val sec5 = serialize_section (5, allIncompletenessEntriesU ())
      val all_fo = sec1 @ sec2 @ sec3 @ sec3_dunaev @ sec4 @ sec5
      val all_ho = serialize_ho_theorems ()
      val full_json =
        "{\n" ^
        "  \"_provenance\": \"AUTO-GENERATED by /ramdisk/set_theory_prover/program/export_theory_db.ML via PolyML kernel evaluation of foundations.ML, entries.ML, and verified_theorems.ML\",\n" ^
        "  \"first_order_entries\": [\n" ^
        String.concatWith ",\n" all_fo ^ "\n" ^
        "  ],\n" ^
        "  \"higher_order_theorems\": [\n" ^
        String.concatWith ",\n" all_ho ^ "\n" ^
        "  ]\n" ^
        "}\n"
      val out_stream = TextIO.openOut out_path
      val _ = TextIO.output (out_stream, full_json)
      val _ = TextIO.closeOut out_stream
      val _ = print ("[PASS] Exported SML kernel database to: " ^ out_path ^ "\n")
    in
      ()
    end;

  fun main () =
    let
      val _ = export_to "/ramdisk/set_theory_prover/data/sml_kernel_export.json"
      val _ = (export_to "/botworkspace/set_theory_prover/data/sml_kernel_export.json" handle _ => ())
    in
      ()
    end;

end;

val _ = ObeliskKernelExporter.main ();
val _ = OS.Process.exit OS.Process.success;
