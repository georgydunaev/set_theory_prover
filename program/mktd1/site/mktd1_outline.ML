(**
  program/mktd1/site/mktd1_outline.ML
  The outline page and the library theorem pages.
  Loaded by MKTD1_html_generator.ML, after the files it loads before this one.
**)

(* ---------------- Outline ----------------
   [WHY] One compact list of every statement in the look of the old terminal demo: number, kind,
   name, statement, side condition. The displayed position is assigned after arranging the declarations,
   index entries and checked library lemmas in reading order. *)
fun outline_kind (status: string) : string =
  let val s = clean_plain_text status
  in
    if s = "Definition Schema" then "Def Schema"
    else if String.isPrefix "Definition" s then "Def"
    else if String.isPrefix "Axiom" s then "Axm"
    else if String.isPrefix "Theorem" s then "Thm"
    else if String.isPrefix "Inference Rule" s then "Rul"
    else "Stm"
  end;

fun outline_pad (n: int) (s: string) : string =
  if String.size s >= n then s ^ " " else s ^ CharVector.tabulate (n - String.size s, fn _ => #" ");

(* (num, kind, name, formula, side) for the index and the lemmas; formula/side are raw (ANSI) *)
fun outline_rows () =
  let
    val cat =
      List.map (fn ((num, _, status, formula, side_cond, _), _) =>
                  let val n = clean_plain_text num
                      val hide = is_trivial_side_condition side_cond
                  in (n, outline_kind status, lookup_entry_name n, formula, if hide then "" else side_cond) end)
               all_kernel_entries
    (* [WHY] A lemma that is the kernel witness of an index entry is that entry; it is listed
       once, as the entry. (Until 2026-12-05 the filter compared labels with entry names, which
       hid the generated lemmas of every definition and showed only those of its aliases.) *)
    val entry_stmts =
      List.mapPartial (fn (n, _) => Option.map Thm.Stmt_Expression (EntryProofs.witness n)) entry_registry
    fun isEntry (th: Thm) = List.exists (fn st => st = Thm.Stmt_Expression th) entry_stmts
    (* [WHY] #8220: a lemma verified twice is recorded the second time as the citation of its
       own name; its pages show the lemma with its own proof *)
    val lems = List.filter (fn (_, th) => not (isEntry th))
                 (List.map (fn (l, th) => (l, EntryProofs.own_proof th)) (DefGen.lemmas ()))
    (* [WHY] A library lemma is named lem_<lowercase snake_case>, and each
       name names one lemma. All violations are reported at once. *)
    fun good_name l =
      String.isPrefix "lem_" l andalso one_kind_marker l andalso
      List.all (fn c => Char.isLower c orelse Char.isDigit c orelse c = #"_") (String.explode l)
    val labels = List.map #1 lems
    fun dup l = List.length (List.filter (fn x => x = l) labels) > 1
    val bad = List.filter (fn l => not (good_name l) orelse dup l) labels
    val _ = if List.null bad then ()
            else raise Fail ("outline: library lemma names must be unique lem_<snake_case> with no second kind marker: " ^
                             String.concatWith ", " bad)
    fun lemRow (i, (label, th)) =
      let
        (* [WHY] Thm.Stmt_Expression is a Stmt.Expression term, not a pair: the
           conclusion is the quoted formula in ApStmt (theory, context, conclusion),
           as in mktd1/main/09_entries.ML; other shapes print the whole statement. *)
        val se = Thm.Stmt_Expression th
        fun print () = with_show_types false (fn () =>
                   (case se of
                      EInject (HA (ApStmt (_, _, EInject (HQuote c)))) =>
                        Truth.Expression.dStr dStr_init c
                    | _ => Stmt.Expression.dStr dStr_init se) handle _ => "")
        val fm = print ()
        val marked = capture_occurrences (fn () => (print (), ""))
        val _ = entry_occurrences := (label,marked) :: !entry_occurrences
      in
        ("L." ^ Int.toString i, "Lem", label, fm, "")
      end
    fun number _ [] = []
      | number i (x :: xs) = (i, x) :: number (i + 1) xs
  in
    (cat @ List.map lemRow (number 1 lems), lems)
  end;

fun outline_evidence (num, kind) =
  if kind = "Lem" then "checked library proof"
  else if kind = "Thm" then
    (case List.find (fn ((n, _, _, _, _, _), _) => clean_plain_text n = num) all_kernel_entries of
       SOME (_, status) => if status = "Verified" then "kernel proof"
                           else clean_plain_text status
     | NONE => raise Fail ("Missing entry status for " ^ num))
  else "";

fun outline_plain (rows) : string =
  String.concat (List.map (fn (num, kind, name, fm, side) =>
    outline_pad 7 num ^ outline_pad 4 kind ^ name ^
    (case outline_evidence (num, kind) of "" => "" | status => "   " ^ outline_comment_text status) ^ "\n" ^
    "         " ^ clean_plain_text fm ^ "\n" ^
    (if clean_plain_text side = "" then "" else "         side condition: " ^ clean_plain_text side ^ "\n"))
    rows);

fun outline_html_rows (rows) : string =
  String.concat (List.map (fn (num, kind, name, fm, side) =>
    let
      val numHtml = htSpanA [htAttr "class" "ol-num"] (outline_pad 7 num)
      (* an entry with another evidence (unchecked postulates) shows it and no proof *)
      val proved = List.exists (fn s => s = outline_evidence (num, kind)) ["kernel proof", "checked library proof"]
    in
      numHtml ^ htSpanA [htAttr "class" ("ol-kind ol-" ^ hd (String.tokens Char.isSpace kind))] (outline_pad 4 kind) ^
      htAA [htAttr "class" "ol-name", htAttr "href" (if kind = "Lem" then lemma_statement_page name else entry_proof_page name)] (html_escape name) ^
      (if outline_evidence (num, kind) = "" orelse proved then ""
       else "   [" ^ html_escape (outline_evidence (num, kind)) ^ "]") ^ "\n" ^
      "         " ^ render_occurrences UnicodeView "" name false fm ^ "\n" ^
      (if clean_plain_text side = "" then ""
       else "         " ^ htSpanA [htAttr "class" "ol-side"] ("side condition: " ^ (if name = "rul_in_t" then transfer_condition_html "" else format_unicode_html_base "" side)) ^ "\n") ^
      (if proved then outline_proof_line "         " ("proofs/" ^ derivation_page name) else "")
    end) rows);

fun theorem_page (number, title, name, row) =
  let val heading = "Theorem " ^ number ^ " &mdash; " ^ title
      val header = make_html_header (heading, htCode name ^ " &middot; " ^
        htAA [htAttr "href" ("../" ^ outline_mktd1_stem ^ ".html")] (nameMKTD1 ^ " outline"), "../", false)
  in header ^ render_sections [("theorem", "Theorem details", "", [row])] ^ html_footer_sub end;

(* The first section of the outline: the kernel's rules, in the groups of docs/reference/proof_constructors.tsv.
   [WHY] The pages of the constructors show the same texts, and tools/render_proof_constructors.py refuses the
   file when its constructors are not those of Prf_p. The group Axioms is left out: each of its rows is an
   entry in the section Axioms of the outline. *)
val kernel_rules_file = "docs/reference/proof_constructors.tsv";
fun kernel_rules () : outline_node list =
  let
    val input = TextIO.openIn ("../" ^ kernel_rules_file)
    val lines = String.tokens (fn c => c = #"\n") (TextIO.inputAll input) before TextIO.closeIn input
    val heading = "# = "
    (* a backtick marks mathematics for the pages of the constructors *)
    val plain = String.translate (fn #"`" => "" | c => String.str c)
    fun row line =
      case String.fields (fn c => c = #"\t") line of
          stem :: _ :: schema :: reading :: _ =>
            let
              val name = "P" ^ stem ^ "_prf"
              val page = if name = #constructor in_context_rule then #page in_context_rule else "rule_" ^ name ^ ".html"
              val (number, kind, indent) = (outline_pad 7 "", outline_pad 4 "Rul", "         ")
            in
              OlItem ({name = name, kind = "Rul",
                html = htSpanA [htAttr "class" "ol-num"] number ^ htSpanA [htAttr "class" "ol-kind ol-Rul"] kind ^
                       htAA [htAttr "class" "ol-name", htAttr "href" ("proofs/" ^ page)] name ^ "\n" ^
                       indent ^ html_escape (plain schema) ^ "\n" ^ indent ^ outline_comment_html (plain reading) ^ "\n",
                text = number ^ kind ^ name ^ "\n" ^ indent ^ plain schema ^ "\n" ^
                       indent ^ outline_comment_text (plain reading) ^ "\n"}, [])
            end
        | _ => raise Fail (kernel_rules_file ^ ": not a row: " ^ line)
    (* from the last line to the first: the rows below the heading, the groups below them *)
    fun add (line, (rows, groups)) =
      if String.isPrefix heading line then
        ([], OlSection {title = String.extract (line, size heading, NONE), expanded = true, namespace = NONE,
                        children = rows} :: groups)
      else if String.isPrefix "#" line then (rows, groups)
      else (row line :: rows, groups)
    val (_, groups) = List.foldr add ([], []) lines
  in List.filter (fn OlSection {title, ...} => title <> "Axioms" | OlItem _ => true) groups end;
val kernel_rules_title = "Rules of the kernel";
val kernel_rules_notes =
  ["In a rule the premises stand before the double arrow and the conclusion after it. C and D are lists of assumptions.",
   "The axioms of the kernel are in the section Axioms.",
   "Every formula, term and context given to a rule must satisfy restriction R (docs/reference/models/mktd1_model.tex)."];
fun kernel_rules_html rules =
  htDetailsA [htAttr "class" "ol-sec", htFlag "open"]
    (htSummaryA [htAttr "class" "ol-head"] kernel_rules_title ^
     String.concat (List.map (fn n => outline_comment_html n ^ "\n") kernel_rules_notes) ^ outline_tree_html rules);
fun kernel_rules_text rules =
  "\n# = " ^ kernel_rules_title ^ "\n\n" ^
  String.concat (List.map (fn n => outline_comment_text n ^ "\n") kernel_rules_notes) ^
  outline_tree_text_below 1 rules;

(* [WHY] MKTD1.mktd1, the "mktd1" download of the outline (#8483): the .mktd1 files that the library
   chain read (Mktd1Reader.chain), in that order, under one "theory MKTD1;" line. Until PLAN 12
   (#8480) is done the rest of the library is SML, so the file says it is a part. *)
fun mktd1_source_bundle () : string =
  let
    fun lines path =
      let val ins = TextIO.openIn path
          val text = TextIO.inputAll ins before TextIO.closeIn ins
      in String.fields (fn c => c = #"\n") text end
    fun theoryLine l = String.concat (String.tokens Char.isSpace l) = "theoryMKTD1;"
    fun file path = ("# ---- " ^ path ^ " ----") :: List.filter (not o theoryLine) (lines path)
    val header =
      ["theory MKTD1;",
       "# The part of the MKTD1 library written as source text (PLAN 12, #8480), in the order of the",
       "# library chain (mktd1/library/foundations.ML); the rest of the library is still SML."]
  in String.concatWith "\n" (header @ List.concat (List.map file (!Mktd1Reader.chain))) end;

fun write_outline () : int =
  let
    val (rows, lemmas) = outline_rows ()
    (* A proof tree can repeat a shared subproof millions of times. Each distinct sequent is
       printed once, on the first page that needs it, and every later use links to that line.
       [WHY] A line is identified by the text of its sequent, not by pointer sharing: sharing
       differs between a fresh load and a saved heap, which renumbered hundreds of pages per
       export (#8214), and a sequent derived twice in different ways was printed twice with its
       whole subderivation. *)
    type derivation_step = {page: string, line: int, statement: Stmt.Expression}
    type node = {statement: Stmt.Expression, key: string option ref}
    val nodes = NodeMemo.new Thm.node_hash : (Prf, node) NodeMemo.table
    val printed : derivation_step HashArray.hash = HashArray.hash 65536
    (* one string per distinct sequent, however many proof nodes state it *)
    val keys : string HashArray.hash = HashArray.hash 65536
    fun intern text =
      case HashArray.sub (keys, text) of
          SOME key => key
        | NONE => (HashArray.update (keys, text, text); text)
    fun rule_name (Prf_id raw : Prf) = ProofPasses.ctor_name raw
    fun sequent stmt = html_escape (strip_ansi (with_show_types false (fn () =>
                            Stmt.Expression.dStr dStr_init stmt)))
    fun example beforeStmt added afterStmt =
      htP "Premise" ^ htPre (sequent beforeStmt) ^
      htP ("Append " ^ htElem "mark" (htCode (html_escape (strip_ansi
        (with_show_types false (fn () => Ctx.Expression.dStr dStr_init added)))))) ^
      htP "Conclusion" ^ htPre (sequent afterStmt)
    fun plain show = strip_ansi (with_show_types false show)
    (* The conclusion of an inference, computed once per shared proof object.
       [WHY] #8214: NodeMemo compares nodes by identity; it is only a cache here and cannot influence the pages. A node
       holds nothing but the conclusion and its text, which are functions of the proof alone; a
       missed hit computes them again with the same result. Which step a reference names is
       decided in visit from that text. Only proofs outside alias bodies come here (visit passes
       the premises of an alias, never its body), so every key is derived in the empty
       environment; bodies go through Thm.derive_in with their own premises. *)
    fun node_of (p : Prf) : node =
      NodeMemo.lookup nodes p (fn () =>
        {key = ref NONE,
         statement =
           case p of
               (* [WHY] an alias body reads its premises through slots, so it is derived with
                  the premises' conclusions bound to them *)
               Prf_id (PAlias_prf (_, ps, body)) =>
                 Thm.derive_in (List.map (fn q => #statement (node_of q)) ps) body
             | _ => Thm.inference_conclusion (fn q => #statement (node_of q)) p})
    fun sequent_parts st =
      case st of
          EInject (HA (ApStmt (thy, ctx, fm))) =>
            SOME (plain (fn () => Theory.Expression.dStr dStr_init thy),
                  plain (fn () => Ctx.Expression.dStr dStr_init ctx),
                  plain (fn () => Truth.Expression.Expression.dStr dStr_init fm))
        | _ => NONE
    fun sequent_key st =
      case sequent_parts st of
          SOME (t, c, f) => String.concatWith "\n" [t, c, f]
        | NONE => plain (fn () => Stmt.Expression.dStr dStr_init st)
    (* [WHY] A step whose sequent is the statement of another named result (an index theorem or a
       library lemma with a derivation page) is cited by that name and not expanded: each page
       shows its own proof down to the named results it uses, as a written proof would. *)
    val named : string HashArray.hash = HashArray.hash 1024
    fun name_result (name, th) = HashArray.update (named, sequent_key (Thm.Stmt_Expression th), name)
    val _ = List.app (fn (_, "Thm", name, _, _) => Option.app (fn th => name_result (name, th)) (EntryProofs.witness name)
                       | _ => ()) rows
    val _ = List.app name_result lemmas
    val library_example = ref NONE : string option ref
    (* [WHY] #8224, define then generate: the worked example of each proof constructor (the
       step with the shortest sequent among all derivation pages, and its premises) is recorded
       here while the derivations are written, and saved as data (MKTD1_constructor_examples.json),
       which tools/render_proof_constructors.py reads. It used to parse the derivation HTML,
       which broke when the page format changed. *)
    fun sequent_text st =
      case sequent_parts st of
          SOME (t, c, f) => "(" ^ t ^ "," ^ c ^ s_derives ^ f ^ ")"
        | NONE => plain (fn () => Stmt.Expression.dStr dStr_init st)
    fun step_anchor ({line = 0, ...} : derivation_step) = "conclusion"
      | step_anchor {line, ...} = "step-" ^ Int.toString line
    type constructor_example = {size: int, step: derivation_step, premises: derivation_step list}
    val constructor_examples : (string * constructor_example) list ref = ref []
    fun record_example (rule, size, step, premises) =
      let val better = case List.find (fn (r, _) => r = rule) (!constructor_examples) of
                           NONE => true
                         | SOME (_, old : constructor_example) => size < #size old
      in if better then
           constructor_examples := (rule, {size = size, step = step, premises = premises}) ::
                                   List.filter (fn (r, _) => r <> rule) (!constructor_examples)
         else ()
      end
    fun constructor_examples_json () =
      let
        fun str s = "\"" ^ json_escape s ^ "\""
        fun stepJson (st : derivation_step) =
          "{\"page\": " ^ str (#page st) ^ ", \"step\": " ^ str (step_anchor st) ^
          ", \"sequent\": " ^ str (sequent_text (#statement st)) ^ "}"
        fun entry (rule, {step, premises, ...} : constructor_example) =
          "  " ^ str rule ^ ": {\"example\": " ^ stepJson step ^ ",\n    \"premises\": [" ^
          String.concatWith ", " (List.map stepJson premises) ^ "]}"
      (* the order of first use, which the fixed order of the derivation pages makes stable *)
      in "{\n" ^ String.concatWith ",\n" (List.map entry (List.rev (!constructor_examples))) ^ "\n}\n" end
    (* Proof aliases: the page of an alias shows its rule and the body of
       its shortest use on the derivation pages, with that use's premises as the slots. *)
    type alias_example = {size: int, step: derivation_step, premises: Stmt.Expression list, body: Prf}
    val alias_examples : (string * alias_example) list ref = ref []
    fun record_alias_example (nm, size, step, premises, body) =
      let val better = case List.find (fn (r, _) => r = nm) (!alias_examples) of
                           NONE => true
                         | SOME (_, old : alias_example) => size < #size old
      in if better then
           alias_examples := (nm, {size = size, step = step, premises = premises, body = body}) ::
                             List.filter (fn (r, _) => r <> nm) (!alias_examples)
         else ()
      end
    fun alias_body_html (env : Stmt.Expression list, body : Prf) : string =
      let
        val lines = ref ([] : string list)
        val count = ref 0
        val slots = Array.array (List.length env, 0)
        fun emit rule_html refs st =
          let val _ = count := !count + 1
              val n = Int.toString (!count)
              val refs_html = case refs of [] => ""
                    | _ => " (" ^ String.concatWith ", " (List.map (fn k =>
                             htAA [htAttr "href" ("#step-" ^ Int.toString k)] (Int.toString k)) refs) ^ ")"
              val _ = lines := htElemA "li" [htAttr "id" ("step-" ^ n)]
                                 (htCode rule_html ^ refs_html ^ htPre (html_escape (sequent_text st))) :: !lines
          in !count end
        fun go (q as Prf_id raw) : int =
          case raw of
              PSlot_prf i =>
                if Array.sub (slots, i) > 0 then Array.sub (slots, i)
                else let val k = emit ("premise " ^ Int.toString (i + 1)) [] (List.nth (env, i))
                     in Array.update (slots, i, k); k end
            | PAlias_prf (nm, ps, _) =>
                let val refs = List.map go ps
                in emit (htAA [htAttr "href" (alias_page nm)] (html_escape nm)) refs (Thm.derive_in env q) end
            | _ =>
                let val refs = List.map go (Thm.prev_proofs q)
                in emit (html_escape (rule_name q)) refs (Thm.derive_in env q) end
        val _ = go body
      in htOl (String.concat (List.rev (!lines))) end
    fun write_alias_page (nm, note) =
      let
        val header = make_html_header ("Proof alias " ^ nm, htAA [htAttr "href" "aliases.html"] "All proof aliases", "../", false)
        val example = case List.find (fn (r, _) => r = nm) (!alias_examples) of
            NONE => htP "Not used on any derivation page."
          | SOME (_, {step, premises, body, ...}) =>
              htH2 "Body at its shortest use" ^
              htP ("Used at " ^ htAA [htAttr "href" (#page step ^ "#" ^ step_anchor step)]
                     (html_escape (String.substring (#page step, 0, String.size (#page step) - String.size "_derivation.html")) ^
                      " / " ^ Int.toString (#line step)) ^
                   ". Each premise of that use fills a slot; the kernel checks this body at every use.") ^
              alias_body_html (premises, body)
      in write_both ("proofs/" ^ alias_page nm)
           (header ^ htH2 "Rule" ^ htPre (html_escape note) ^ example ^ html_footer_sub) end
    fun write_alias_index () =
      let val header = make_html_header ("Proof aliases", "Derived rules shown as one step on the derivation pages", "../", false)
          fun item (nm, note) = htLiA [] (htAA [htAttr "href" (alias_page nm)] (htCode (html_escape nm)) ^
                                          " &middot; " ^ html_escape note)
      in write_both "proofs/aliases.html"
           (header ^ htUl (String.concat (List.map item (List.rev (!SeqKitBase.alias_notes)))) ^ html_footer_sub) end
    fun write_derivation (name, th) =
      let
        val page = derivation_page name
        val lines = ref ([] : (string * string * string) list)   (* number, rule, sequent *)
        val count = ref 0
        (* Each nonempty context is listed once per page as Gamma_n; lines refer to it. *)
        val contexts = ref ([] : (string * string) list)
        (* a formula that occurs again on a long page gets a name; the lines are written after all were seen *)
        val names = FormulaNames.table ()
        val context_numbers : int HashArray.hash = HashArray.hash 1024
        val context_count = ref 0
        fun context_number c =
          case HashArray.sub (context_numbers, c) of
                  SOME n => n
                | NONE =>
                  let val _ = context_count := !context_count + 1
                      val n = !context_count
                      val _ = HashArray.update (context_numbers, c, n)
                      val _ = contexts := (Int.toString n, FormulaNames.add names c) :: !contexts
                  in n end
        fun context_link number =
          let val n = Int.toString number
          in htAA [htAttr "href" ("#ctx-" ^ n)] (s_context_variable ^ htSub n) end
        (* the key of a sequent (page independent) and its line *)
        fun render st =
          case sequent_parts st of
              SOME (t, c, f) =>
                let
                    (* [WHY] the empty context prints as two characters; a label would be longer *)
                    fun show () = "(" ^ t ^ "," ^
                                  (if String.size c <= 2 then c else FormulaNames.link (context_number c)) ^
                                  s_derives ^ f ^ ")"
                in (String.concatWith "\n" [t, c, f], show) end
            | NONE => let val whole = plain (fn () => Stmt.Expression.dStr dStr_init st)
                      in (whole, fn () => whole) end
        fun reference ({page=target, line=0, ...}: derivation_step) =
              htAA [htAttr "href" (target ^ "#conclusion")]
                (String.substring (target, 0, String.size target - String.size "_derivation.html"))
          | reference ({page=target, line, ...}: derivation_step) =
          let val n = Int.toString line
          in htAA [htAttr "href" ((if page = target then "" else target) ^ "#step-" ^ n)]
                  (if target = page then n else String.substring (target, 0,
                     String.size target - String.size "_derivation.html") ^ " / " ^ n)
          end
        val at_root = ref true
        fun visit (p : Prf) : derivation_step =
          let val nd = node_of p
              val conclusion = #statement nd
              val is_root = !at_root
              val _ = at_root := false
              val (key, show) =
                case !(#key nd) of
                    SOME key => (key, fn () => #2 (render conclusion) ())
                  | NONE => let val (text, show) = render conclusion
                                val key = intern text
                                val _ = #key nd := SOME key
                            in (key, show) end
              fun derive () = visit_new p conclusion key show
              (* [WHY] #8220: a kernel citation PThm_prf nm is shown as a link to the
                 derivation of nm, like a sequent that states a named result *)
              val cited = case (HashArray.sub (named, key), p) of
                              (* the page of the result with this statement: a lemma
                                 label that names an index entry has the entry's page *)
                              (SOME page_name, _) => SOME page_name
                            | (NONE, Prf_id (PThm_prf nm)) => SOME nm
                            | _ => NONE
          in if is_root then derive () else
             case (cited, HashArray.sub (printed, key)) of
                 (SOME other, earlier) =>
                   if other <> name then {page = derivation_page other, line = 0, statement = conclusion}
                   else (* the result's own statement inside its proof: derived once on its page *)
                     (case earlier of
                          SOME step => if #page step = page then step else derive ()
                        | NONE => derive ())
               | (NONE, SOME step) => step
               | (NONE, NONE) => derive ()
          end
        and visit_new (p as Prf_id raw) conclusion key show : derivation_step =
                  let
                    (* a proof alias is one step citing its premises; its body is on its page *)
                    val premises = List.map visit (case raw of PAlias_prf (_, ps, _) => ps
                                                             | _ => Thm.prev_proofs p)
                    val _ = count := !count + 1
                    val n = Int.toString (!count)
                    val step = {page=page, line= !count, statement=conclusion}
                    val rule = rule_name p
                    val label = case raw of PKernelDef_prf (id, _) => rule ^ " " ^ id
                                          | PBinderDef_prf (id, _, _, _) => rule ^ " " ^ id
                                          | _ => rule
                    val refs = case premises of [] => ""
                             | _ => " (" ^ String.concatWith ", " (List.map reference premises) ^ ")"
                    val rule_html = case raw of PInCtx_prf _ => in_context_link ()
                                              | PAlias_prf (nm, _, _) =>
                                                  htAA [htAttr "href" (alias_page nm)] (html_escape nm)
                                              | _ => html_escape label
                    val _ = case (!library_example, raw) of
                        (NONE, PInCtx_prf (added as EInject (HX (XCtx (_ :: _))), child)) =>
                          if List.null (Thm.prev_proofs child) then () else
                            library_example := SOME (example (#statement (node_of child)) added conclusion ^
                              htP (htAA [htAttr "href" (page ^ "#step-" ^ n)]
                                  (html_escape name ^ ", step " ^ n)))
                      | _ => ()
                    val row = (n, htCode rule_html ^ refs, FormulaNames.add names (show ()))
                    val _ = case raw of
                                PAlias_prf (nm, ps, body) =>
                                  record_alias_example (nm, String.size key, step,
                                                        List.map (fn q => #statement (node_of q)) ps, body)
                              | _ => record_example (rule, String.size key, step, premises)
                    val _ = HashArray.update (printed, key, step)
                    val _ = lines := row :: !lines
                  in step end
        val root = visit (Thm.prf th)
        val _ = if #statement root = Thm.Stmt_Expression th then ()
                else raise Fail ("Derivation conclusion differs from " ^ name)
        val back = htAA [htAttr "href" (name ^ ".html")] (html_escape name)
        val header = make_html_header ("Kernel derivation", back, "../", false)
        val assumptions = Thm.unchecked_assumptions (Thm.prf th)
        val evidence = if null assumptions then "" else
          htP (htStrong "Assumes unchecked postulates" ^ " &mdash; " ^
               String.concatWith ", " (List.map (htCode o html_escape) assumptions) ^ ".")
        val shown = FormulaNames.shownNumbers names
        val formula = FormulaNames.html names shown context_link
        fun context_row (n, c) = htElemA "li" [htAttr "id" ("ctx-" ^ n)] (htCode (s_context_variable ^ htSub n) ^ htPre (formula c))
        fun step_row (n, rule, sequent) = htElemA "li" [htAttr "id" ("step-" ^ n)] (rule ^ htPre (formula sequent))
        val context_list = if null (!contexts) then "" else
          htP (htStrong "Contexts" ^ " &mdash; a line " ^ htCode ("(&hellip;, " ^ s_context_variable ^ htSub "n" ^ html_escape s_derives ^ "&hellip;)") ^
               " has the context " ^ s_context_variable ^ htSub "n" ^ " listed here.") ^
          htUl (String.concat (List.map context_row (List.rev (!contexts))))
        (* [WHY] a citation of this result links to #conclusion (its last step);
           tools/render_proof_constructors.py reads it the same way *)
        val body = htDivA [htAttr "id" proof_id] (evidence ^ htPA [htAttr "id" "conclusion"] ("Conclusion at step " ^ reference root ^ ". Premise numbers link to the inferences used; a sequent that occurs again links to its first derivation, and the statement of another named result links to that result.") ^
                   context_list ^ htOl (String.concat (List.map step_row (List.rev (!lines)))) ^
                   FormulaNames.entries names shown context_link)
      in write_both ("proofs/" ^ page) (header ^ body ^ html_footer_sub) end
    fun index_proof (_, "Thm", name, _, _) =
          Option.app (fn th => write_derivation (name, th)) (EntryProofs.witness name)
      | index_proof _ = ()
    val _ = List.app index_proof rows
    val _ = List.app write_derivation lemmas
    val _ = write_both (system_file nameMKTD1 "constructor_examples.json") (constructor_examples_json ())
    val _ = List.app write_alias_page (List.rev (!SeqKitBase.alias_notes))
    val _ = write_alias_index ()
    val _ =
      let
        val initial = Thm.Ident Fau (EAnti (EVar GlobVar.valpha))
        val added = Ctx_EQuote (XCtx_of_formulas [EAnti (EVar GlobVar.vbeta)])
        val extended = Thm.InCtx added initial
        val header = make_html_header (#title in_context_rule, htCode (#constructor in_context_rule), "../", false)
        val body = htP (#description in_context_rule) ^
          htH2 "Inference rule" ^ htPre "T, &Gamma; &#8866; A\n&mdash;&mdash;&mdash;&mdash;&mdash;&mdash;&mdash;&mdash;&mdash;&mdash;&mdash;&mdash;\nT, &Gamma; ++ &Delta; &#8866; A" ^
          htP "Here ++ concatenates the two lists of assumptions." ^
          htH2 "Starting from identity" ^ example (Thm.Stmt_Expression initial) added (Thm.Stmt_Expression extended) ^
          (case !library_example of NONE => "" | SOME ex => htH2 "In the library" ^ ex) ^
          htH2 "Defined in the kernel" ^ htP (htCode "InCtx_Stmt_Expression" ^ " in " ^ htCode "program/mktd1/kernel/05_rules.ML" ^
            " computes the extended sequent. " ^ htCode "Thm.InCtx" ^ " and the proof replay in " ^ htCode "program/mktd1/kernel/07_theorems.ML" ^
            " record the constructor and reconstruct its conclusion from its single premise.")
      in write_both ("proofs/" ^ #page in_context_rule)
           (header ^ body ^ html_footer_sub) end
    val _ = if OS.FileSys.isDir (generated_out_dir ^ "/theorems") handle OS.SysErr _ => false
            then () else OS.FileSys.mkDir (generated_out_dir ^ "/theorems")
    fun write_lemma (name, th) =
      let
        val back = htAA [htAttr "href" ("../" ^ outline_mktd1_stem ^ ".html")] (nameMKTD1 ^ " outline")
        val header = make_html_header (html_escape name, "Checked library lemma &middot; " ^ back, "../", false)
        val statement = with_show_types false (fn () => Stmt.Expression.dStr dStr_init (Thm.Stmt_Expression th))
        val key = name ^ "-statement"
        val marked = capture_occurrences (fn () => (with_show_types false (fn () =>
                       Stmt.Expression.dStr dStr_init (Thm.Stmt_Expression th)), ""))
        val _ = entry_occurrences := (key,marked) :: !entry_occurrences
        val body = htPreA [htAttr "class" "outline"] (render_occurrences UnicodeView ("../" ^ entries_page) key false statement) ^
                   htH2 "Proof" ^ htP (htAA [htAttr "href" (derivation_page name)] "All kernel inference steps") ^
                   htPre (proof_summary_html (Thm.prf_tree_summary 4 (Thm.prf th)))
        val statement_key = case Thm.Stmt_Expression th of
            EInject (HA (ApStmt (_, ctx, EInject (HQuote _)))) =>
              if ctx = Ctx_EQuote (XCtx []) then name else key
          | _ => key
        val number = outline_position name
        fun field label value = htTr (htThA [htAttr "class" "field-name"] label ^
                                      htTdA [htAttr "class" "field-value"] value)
        fun formula label view cls =
          let val text = render_occurrences view ("../" ^ entries_page) statement_key false statement
              val display = case view of LatexView => "\\(" ^ text ^ "\\)" | _ => text
          in field label (htDivA [htAttr "class" cls] display) end
        val reading = if name = "lem_omega_pigeonhole" then
          field "In plain words" "For every natural number n, there is no injection from omega into n." else ""
        val fields = field "Classification" "Library lemma" ^ reading ^
          formula "Formula (Unicode)" UnicodeView "formula-unicode" ^
          formula "Formula (LaTeX)" LatexView "formula-latex" ^
          formula "Formula (ASCII)" AsciiView "formula-ansii" ^
          field "Proof Term" (htAA [htAttr "href" ("../" ^ entry_proof_page name)] "Outline of the proof tree") ^
          field "Derivation" (htAA [htAttr "href" ("../proofs/" ^ derivation_page name)] "Every kernel inference step") ^
          field "Verification" "Checked library proof"
        val row = htTrA [htAttr "class" "external-row"] (htTdA [htAttr "class" "external-entity"]
          (htTableA [htAttr "class" "internal-entity-table"] (htTbody fields)))
      in
        write_both (lemma_statement_page name) (theorem_page (number, html_escape name, name, row));
        write_both (entry_proof_page name) (header ^ body ^ html_footer_sub)
      end
    (* [WHY] The outline is a tree of collapsible sections
       (program/mktd1/outline.txt). A membership lemma lem_X_membership belongs to its
       definition def_X; congruence lemmas form the collapsed section "Congruence rules"; the
       spec lists the lemmas proved for one theorem under it. Every axiom sits in "Axioms". *)
    val spec = read_outline_spec "mktd1/outline.txt"
    fun one (r as (_, kind, name, _, _)) =
      {name = name, kind = kind, html = outline_html_rows [r], text = outline_plain [r]}
    val (lemRows, entryRows) = List.partition (fn (_, kind, _, _, _) => kind = "Lem") rows
    (* [WHY] The sorts ("Sort", not "Typ"; a sort family is "Sort Schema")
       and the constants come first in the outline (operator
       2026-12-08). The types are the MKTD1 sorts of the symbol registry (symbol_systems.ML,
       RoleSort); the non-logical primitives are membership and class comprehension, every other
       symbol is defined (FACTBOOK section 3, "Predefined symbols"). *)
    (* [WHY] A symbol is declared with its type at the metalevel
       ("Symb In : Class x Class -> Fm", with the glyphs of shared/libs/notation.ML); its notation is a separate command after the
       declaration ("Notation In infix "in"", with the membership glyph; the forms: html_common.ML, NotationForm); an explanation is a comment, starting with "#"
       (outline_comment in html_common.ML). *)
    fun declaration_shown kind shown (name, slug, metaType, notation, gloss) =
      let val typed = if metaType = "" then "" else " : " ^ metaType
          val typedHtml = if metaType = "" then "" else " : " ^ html_escape metaType
          (* a notation row shows its glyph itself; it has no separate Notation row *)
          val inline = kind = notationWord
          val form = if inline then "   " ^ notation else ""
          val hasNotation = notation <> "" andalso not inline
      in
      {name = name, kind = shown,
       html = htSpanA [htAttr "class" "ol-num"] (outline_pad 7 "") ^
              htSpanA [htAttr "class" ("ol-kind ol-" ^ kind)] (outline_pad 4 shown) ^
              htAA [htAttr "class" "ol-name", htAttr "href" ("symbols/" ^ slug)] (html_escape name) ^
              typedHtml ^ html_escape form ^ "\n" ^
              (if not hasNotation then "" else
                 htSpanA [htAttr "class" "ol-num"] (outline_pad 7 "") ^
                 htSpanA [htAttr "class" "ol-kind ol-Notation"] (outline_pad 4 notationWord) ^
                 html_escape name ^ "   " ^ html_escape notation ^ "\n") ^
              "         " ^ outline_comment_html gloss ^ "\n",
       text = outline_pad 7 "" ^ outline_pad 4 shown ^ name ^ typed ^ form ^ "\n" ^
              (if not hasNotation then "" else
                 outline_pad 7 "" ^ outline_pad 4 notationWord ^ name ^ "   " ^ notation ^ "\n") ^
              "         " ^ outline_comment_text gloss ^ "\n"}
      end
    fun declaration kind = declaration_shown kind kind
    val types =
      List.mapPartial (fn (slug, roles, system) =>
        if List.exists (fn r => r = RoleSort orelse r = RoleSortFamily) roles
           andalso (system = InMKTD1 orelse system = InBoth) then
          case List.find (fn p => #1 p = slug) personal_symbol_pages of
              SOME p => SOME (declaration_shown "Sort"
                                (if List.exists (fn r => r = RoleSortFamily) roles
                                 then "Sort " ^ schemaWord else "Sort") (#2 p, slug, "", "", #4 p))
            | NONE => NONE
        else NONE) symbol_roles
    (* the metalevel signatures are those of the kernel constructors (TpIn, CpKappa:
       symbol_ontology_registry.ML, "Syntactic Signature") *)
    val constants =
      [declaration symbolWord ("In", "in-pred.html", "Class " ^ g_multiplication_sign ^ " Class " ^ g_rightwards_arrow ^ " Fm",
                   notation_form (NfInfix g_element_of), "membership: the only primitive predicate"),
       declaration symbolWord ("class_comprehension", "class-comprehension.html",
                   "Variable " ^ g_multiplication_sign ^ " Fm " ^ g_rightwards_arrow ^ " Class", notation_form (NfMixfix "{_ | _}"),
                   "the class of all sets x satisfying a formula (binder)")]
    (* A registered definition may be cited by an index entry before it has an
       index entry of its own. Its outline row displays the same checked formula. *)
    fun registeredRow (OlsEntry name) =
          if not (KernelDefinitions.is_registered name) orelse
             List.exists (fn (_,_,entry,_,_) => entry = name) entryRows then NONE
          else let val fm = KernelDefinitions.def_formula (KernelDefinitions.lookup_cert name)
                   fun printFm () = with_show_types false (fn () => Truth.Expression.dStr dStr_init fm)
                   val _ = entry_occurrences := (name, capture_occurrences (fn () => (printFm (), ""))) :: !entry_occurrences
               in SOME (one ("", "Def", name, printFm (), "")) end
      | registeredRow _ = NONE
    val definitions = List.mapPartial registeredRow spec
    val statements = definitions @ List.map one entryRows
    val lemmaItems = List.map one lemRows
    (* The occurrence printer gives each defined head its kernel registration key.
       Map the notation-page spelling of the same head back to that definition. *)
    fun definingRow (key,name) =
      let val entry = if KernelDefinitions.is_binder_definition name then name ^ "_binder" else name
      in if List.exists (fn r => #name r = entry) statements then SOME (reference_page key, entry)
         else NONE end
    val aliases = List.mapPartial definingRow symbol_definitions @
      List.mapPartial (fn r => if String.isPrefix "Def" (#kind r) then SOME ("definitions/" ^ #name r ^ ".html", #name r)
                               else NONE) statements @
      [("symbols/class-if-then-else.html", "def_class_conditional")]
    val paths = HashArray.hash 256 : bool HashArray.hash
    fun mark path = (HashArray.update (paths, path, true); path)
    val _ = List.app (fn r => ignore (outline_map_hrefs mark (#html r))) (statements @ lemmaItems)
    (* the form of a notation with the glyph of its symbol page *)
    fun form_of_page (slug, glyph) =
      let
        fun one_of xs = List.exists (fn x => x ^ ".html" = slug) xs
        (* "l ... r": the two brackets *)
        fun brackets () = case String.tokens Char.isSpace glyph of
            [l, "...", r] => NfBrackets (l, r) | _ => raise Fail ("outline: not a pair of brackets: " ^ glyph)
      in notation_form (
        if one_of ["formula-metavariables", "variables"] then NfLetters (String.concatWith " " (String.tokens Char.isSpace glyph))
        else if one_of ["quotation", "antiquotation", "metalevel-brackets"] then brackets ()
        else if one_of ["impl-conn", "iff-conn", "and-conn", "or-conn", "eq-pred", "turnstile-derivability"] then NfInfix glyph
        else if one_of ["neg-conn"] then NfPrefix glyph
        else if one_of ["enc", "eval", "ifv-pred", "ffi-pred", "nfv-pred"] then NfCall glyph
        else if one_of ["forall-binder", "exists-binder", "eps-binder", "eps-class-binder"] then NfBinder glyph
        else if one_of ["top-const", "bot-const", "empty-list-const", "theory-tau", "theory-fau"] then NfSymbol glyph
        else if one_of ["let-binder"] then NfMixfix "let _ = _ in _"
        else if one_of ["implicit-substitution"] then NfMixfix "_[_/_]"
        else if one_of ["explicit-substitution"] then NfMixfix ("_" ^ g_z_notation_left_image_bracket ^ "_/_" ^ g_z_notation_right_image_bracket)
        else raise Fail ("outline: state the form of the notation " ^ slug ^ " (form_of_page): " ^ glyph)) end
    fun syntax (slug, glyph, _, gloss, _, signatureText, _, _, _, _) =
      let val href = "symbols/" ^ slug
          val name = OS.Path.base slug
          val kind = case slug of
              "formula-metavariables.html" => "Metavar"
            | "variables.html" => "Var"
            | _ => symbolWord
      in if Option.isSome (HashArray.sub (paths, href)) andalso
            not (List.exists (fn (path,_) => path = href) aliases) andalso
            not (List.exists (fn r => outline_name_href r = href) (types @ constants))
         then SOME (declaration kind (name, slug, clean_plain_text signatureText,
                                      form_of_page (slug, clean_plain_text glyph), gloss))
         else NONE end
    val entryItems = types @ constants @ List.mapPartial syntax personal_symbol_pages @ statements
    fun owner l =
      if String.isPrefix "lem_" l andalso String.isSuffix "_membership" l then
        let val d = "def_" ^ String.substring (l, 4, String.size l - 4 - String.size "_membership")
        in if List.exists (fn r => #name r = d) entryItems then SOME d else NONE end
      else NONE
    fun extra l = if String.isSuffix "_congruence" l then SOME "Congruence rules" else NONE
    (* An axiom sits in the top-level section Axioms or in a structure ({Name}), which may
       hold its own axioms. open_: the headings enclosing the current line (level, title,
       structure?). *)
    val misplacedAxioms =
      let
        fun allowed open_ = List.exists (fn (lv, t, st) => (lv = 1 andalso t = "Axioms") orelse st) open_
        fun walk [] _ acc = acc
          | walk (OlsHeading (n, t, _, st) :: r) open_ acc =
              walk r ((n, t, Option.isSome st) :: List.filter (fn (lv, _, _) => lv < n) open_) acc
          | walk (OlsEntry e :: r) open_ acc =
              walk r open_ (if not (allowed open_) andalso
                               List.exists (fn (_, k, n, _, _) => n = e andalso k = "Axm") entryRows
                            then e :: acc else acc)
          | walk (OlsLemma _ :: r) open_ acc = walk r open_ acc
      in walk spec [] [] end
    val _ = if List.null misplacedAxioms then ()
            else raise Fail ("outline: axioms outside the section Axioms and outside every structure: " ^ String.concatWith ", " misplacedAxioms)
    val tree = outline_prepare {aliases = aliases, definitions = [], tree = outline_tree
      {spec = spec, items = entryItems, lemmas = lemmaItems, owner = owner, extra = extra}}
    fun remember (OlSection {children,...}) = List.app remember children
      | remember (OlItem (row, children)) =
          (HashArray.update (outline_positions, #name row,
             Substring.string (Substring.takel Char.isDigit (Substring.full (#text row))));
           List.app remember children)
    val _ = List.app remember tree
    val _ = List.app write_lemma lemmas
    val rules = kernel_rules ()
    val plain = outline_theory_text
      {system = nameMKTD1,
       source = "set_theory_prover/program/mktd1/library/entries.ML and the library lemmas (DefGen.verify)",
       generator = "set_theory_prover/program/mktd1/site/MKTD1_html_generator.ML (write_outline)",
       sections = SOME "set_theory_prover/program/mktd1/outline.txt",
       kinds = "Sort Var Metavar Param Symb Notation Def Axm Thm Lem Rul Stm; Schema marks a family",
       rules = kernel_rules_text rules, tree = tree}
    val page =
      outline_document (nameMKTD1, kernel_rules_html rules ^ outline_tree_html tree)
    val _ = write_both (outline_theory_file nameMKTD1) plain
    val _ = write_both (outline_source_file nameMKTD1) (mktd1_source_bundle ())
    val _ = write_both (outline_mktd1_stem ^ ".html") page
  in
    List.length rows
  end;
