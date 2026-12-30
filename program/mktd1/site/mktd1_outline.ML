(**
  program/mktd1/site/mktd1_outline.ML
  The outline page and the library theorem pages.
  Loaded by MKTD1A_html_generator.ML, after the files it loads before this one.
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
               all_pedestal_entries
    val lems = Derivations.lemmas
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
        val fm = remember_statement label print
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
    (case List.find (fn ((n, _, _, _, _, _), _) => clean_plain_text n = num) all_pedestal_entries of
       SOME (_, status) => if status = "Verified" then "pedestal proof"
                           else clean_plain_text status
     | NONE => raise Fail ("Missing entry status for " ^ num))
  else "";

val outline_spec = read_outline_spec "mktd1/outline.txt";

(* The first entry of the outline whose label names the same entries to use instead, if that is not name itself.
   [WHY] The definitions that make the ordered pair have one list of six theorems. It stands once, and the others link to
   it. The labels of unplaced lemmas come last, as those lemmas do in the outline. *)
fun same_advice_above name use =
  let
    val placed = List.mapPartial (fn OlsEntry e => SOME e | _ => NONE) outline_spec
    fun same e = case DiscouragedUsage.advice e of SOME a => #use a = use | NONE => false
  in case List.find same (placed @ List.map #1 (DiscouragedUsage.labels ())) of
         SOME e => if e = name then NONE else SOME e
       | NONE => NONE
  end;

(* the comment under a discouraged entry, "" for the others; with the markup of LinkedComment *)
fun discouraged_comment name =
  case DiscouragedUsage.advice name of
      NONE => ""
    | SOME {reason, use, ...} =>
        let
          fun link e = if LinkedComment.has_page e then "<<" ^ e ^ ">>" else e
          (* one name is no longer than the reference to it *)
          val home = if length use > 1 then same_advice_above name use else NONE
          val instead = case (use, home) of
              ([], _) => ""
            | (_, SOME e) => "; use instead: the same as for " ^ link e
            | _ => "; use instead: " ^ String.concatWith ", " (List.map link use)
        in "usage discouraged: [[discouraged-usage|" ^ DiscouragedUsage.reasonName reason ^ "]]" ^ instead end;

fun outline_plain (rows) : string =
  String.concat (List.map (fn (num, kind, name, fm, side) =>
    outline_pad 4 kind ^ name ^
    (case outline_evidence (num, kind) of "" => "" | status => "   " ^ outline_comment_text status) ^ "\n" ^
    "  " ^ clean_plain_text fm ^ "\n" ^
    (if clean_plain_text side = "" then "" else "  side condition: " ^ clean_plain_text side ^ "\n") ^
    (case discouraged_comment name of "" => "" | c => "  " ^ LinkedComment.outline_text name c ^ "\n"))
    rows);

fun outline_html_rows (rows) : string =
  String.concat (List.map (fn (num, kind, name, fm, side) =>
    let
      (* an entry with another evidence (unchecked postulates) shows it and no proof *)
      val proved = List.exists (fn s => s = outline_evidence (num, kind)) ["pedestal proof", "checked library proof"]
    in
      htSpanA [htAttr "class" ("ol-kind ol-" ^ hd (String.tokens Char.isSpace kind))] (outline_pad 4 kind) ^
      htAA [htAttr "class" "ol-name", htAttr "href" (if kind = "Lem" then lemma_statement_page name else entry_proof_page name)] (html_escape name) ^
      (if outline_evidence (num, kind) = "" orelse proved then ""
       else "   [" ^ html_escape (outline_evidence (num, kind)) ^ "]") ^ "\n" ^
      "  " ^ render_formula "" name ^ "\n" ^
      (if clean_plain_text side = "" then ""
       else "  " ^ htSpanA [htAttr "class" "ol-side"] ("side condition: " ^ (if name = "rul_in_t" then transfer_condition_html "" else render_captured "" name (#side (texts_of name)))) ^ "\n") ^
      (case discouraged_comment name of "" => "" | c => "  " ^ LinkedComment.outline_html name c ^ "\n") ^
      (if proved then outline_proof_line (Derivations.address (Derivations.the name)) else "")
    end) rows);

fun theorem_page (number, title, row) =
  page_start ("Theorem " ^ number ^ " &mdash; " ^ title, "../") ^
  render_sections [("theorem", "Theorem details", "", [row])] ^ html_footer_sub;

(* The section at the line [pedestal] of outline.txt: the pedestal's rules, in the groups of docs/reference/proof_constructors.tsv.
   [WHY] The pages of the constructors show the same texts, and tools/render_proof_constructors.py refuses the
   file when its constructors are not those of Prf_p. The group Axioms is left out: each of its rows is an
   entry in the section Axioms of the outline. *)
val pedestal_rules_file = "docs/reference/proof_constructors.tsv";
fun pedestal_rule_groups () : outline_node list =
  let
    val input = TextIO.openIn ("../" ^ pedestal_rules_file)
    val lines = String.tokens (fn c => c = #"\n") (TextIO.inputAll input) before TextIO.closeIn input
    val heading = "# = "
    (* a backtick marks mathematics for the pages of the constructors *)
    val plain = String.translate (fn #"`" => "" | c => String.str c)
    fun row line =
      case String.fields (fn c => c = #"\t") line of
          stem :: _ :: schema :: reading :: _ =>
            let
              val kind = outline_pad 4 "Rul"
            in
              OlItem (unnumbered_row {name = stem, kind = "Rul",
                html = htSpanA [htAttr "class" "ol-kind ol-Rul"] kind ^
                       htAA [htAttr "class" "ol-name", htAttr "href" ("proofs/" ^ rule_page (rule_constructor stem))] stem ^ "\n" ^
                       "  " ^ html_escape (plain schema) ^ "\n" ^ "  " ^ outline_comment_html (plain reading) ^ "\n",
                text = kind ^ stem ^ "\n  " ^ plain schema ^ "\n  " ^ outline_comment_text (plain reading) ^ "\n"})
            end
        | _ => raise Fail (pedestal_rules_file ^ ": not a row: " ^ line)
    (* from the last line to the first: the rows below the heading, the groups below them *)
    fun add (line, (rows, groups)) =
      if String.isPrefix heading line then
        ([], OlSection {title = String.extract (line, size heading, NONE), expanded = true, mark = Unmarked,
                        children = rows} :: groups)
      else if String.isPrefix "#" line then (rows, groups)
      else (row line :: rows, groups)
    val (_, groups) = List.foldr add ([], []) lines
  in List.filter (fn OlSection {title, ...} => title <> "Axioms" | _ => true) groups end;
val pedestal_rules_title = "Rules of the pedestal";
val pedestal_rules_notes =
  let val (gamma, delta) = (g_greek_cap_gamma, g_greek_cap_delta)
      val (phi, psi, chi) = (g_greek_small_phi, g_greek_small_psi, g_greek_small_chi)
  in
  ["Before the double arrow stand the statements that the premises prove, after it the statement that the rule proves. The premises are proofs.",
   gamma ^ " and " ^ delta ^ " are contexts, that is, lists of formulas. " ^ phi ^ ", " ^ psi ^ " and " ^ chi ^ " are names of formulas, A and B names of class terms. " ^
   gamma ^ " ++ " ^ delta ^ " is " ^ gamma ^ " concatenated with " ^ delta ^ ", and " ^ delta ^ " minus " ^ phi ^ " is " ^ delta ^ " without the occurrences of " ^ phi ^ ".",
   "Double square brackets around a letter insert the expression that the letter names into the quotation around them.",
   "stmt(E, p) is the statement that the proof p proves when Slot(i) proves the statement E(i). Outside the body of an alias the list E is empty.",
   "The axioms of the pedestal are in the section Axioms.",
   "Every formula, term and context given to a rule must satisfy restriction R ([site:models/mktd1_model.pdf|model of " ^ nameMKTD1A ^ "])."]
  end;
fun pedestal_rules () : outline_node =
  OlSection {title = pedestal_rules_title, expanded = true, mark = Unmarked,
             children = List.map (fn n => OlNote {html = LinkedComment.outline_html pedestal_rules_title n ^ "\n",
                                                  text = LinkedComment.outline_text pedestal_rules_title n ^ "\n"}) pedestal_rules_notes @
                        pedestal_rule_groups ()};

(* [WHY] MKTD1A.mktd1, the "mktd1" download of the outline (#8483): the .mktd1 files that the library
   chain read (Mktd1Reader.chain), in that order, under one "theory MKTD1A;" line. Until PLAN 12
   (#8480) is done the rest of the library is SML, so the file says it is a part. *)
fun mktd1_source_bundle () : string =
  let
    fun lines path =
      let val ins = TextIO.openIn path
          val text = TextIO.inputAll ins before TextIO.closeIn ins
      in String.fields (fn c => c = #"\n") text end
    fun theoryLine l = String.concat (String.tokens Char.isSpace l) = "theoryMKTD1A;"
    (* [WHY] one file has no other files to use *)
    fun useLine l = String.isPrefix "use \"mktd1/" l
    fun file path = ("# ---- " ^ path ^ " ----") :: List.filter (fn l => not (theoryLine l orelse useLine l)) (lines path)
    val header =
      ["theory MKTD1A;",
       "# The part of the MKTD1A library written as source text (PLAN 12, #8480), in the order of the",
       "# library chain (mktd1/library/foundations.ML); the rest of the library is still SML."]
  in String.concatWith "\n" (header @ List.concat (List.map file (!Mktd1Reader.chain))) end;

(* show () without the colours of shared/libs/colors.ML.
   [WHY] A printer puts a colour around every sign, and the text of a derivation has none: writing the colours and removing
   them again took more time than the text (GitHub #107). The signs with a colour of their own still have it. *)
fun without_colours show =
  let
    val colours = [USUAL_COLOR, BOUND_OBJ_VAR_COLOR, FREE_OBJ_VAR_COLOR, BOUND_FM_VAR_COLOR, FREE_FM_VAR_COLOR, FM_VAR_COLOR,
                   SMALL_TYPE_COLOR, LARGE_TYPE_COLOR, HUGE_TYPE_COLOR, TYPE_COLOR, PRED_SYMB_COLOR, FUNC_SYMB_COLOR,
                   PRED_CONST_COLOR, FUNC_CONST_COLOR]
    val saved = List.map ! colours
    fun back () = ListPair.app op:= (colours, saved)
    val _ = List.app (fn c => c := "") colours
  in (show () before back ()) handle e => (back (); raise e) end;

fun write_outline () : int =
  let
    val (rows, lemmas) = outline_rows ()
    (* A proof tree can repeat a shared subproof millions of times. Each distinct sequent is
       printed once on a page, and every other use there links to that line.
       [WHY] A line is identified by the text of its sequent, not by pointer sharing: sharing
       differs between a fresh load and a saved heap, which renumbered hundreds of pages per
       export (#8214), and a sequent derived twice in different ways was printed twice with its
       whole subderivation. *)
    type derivation_step = {result: Derivations.result, place: Derivations.place, statement: Stmt.Expression}
    (* one key per distinct sequent, however many proof nodes state it: its number and its text.
       [WHY] The tables of a derivation use the number: a text has hundreds of characters, and a table reads all of them. *)
    type key = {number: int, text: string}
    datatype node = Node of {statement: Stmt.Expression, key: key option ref, premise: Prf -> node}
    fun statement_of (Node {statement, ...}) = statement
    (* the nodes and keys of one derivation, and the keys of the named results, which serve every derivation.
       [WHY] Derivations share almost no step, because a named result is cited. Kept for all of them, the nodes and keys
       filled the memory, and the garbage collection took a third of the time (GitHub #107). *)
    fun new_nodes () = NodeMemo.new Thm.node_hash : (Prf, node) NodeMemo.table
    val nodes = ref (new_nodes ())
    (* a citation states a named result, so its key is one of named_keys and serves every derivation *)
    val citations : node HashArray.hash = HashArray.hash 1024
    val named_keys : key HashArray.hash = HashArray.hash 4096
    val keys = ref named_keys   (* the named results are entered first *)
    val key_count = ref 0
    fun intern text =
      case (HashArray.sub (named_keys, text), HashArray.sub (!keys, text)) of
          (SOME key, _) => key
        | (NONE, SOME key) => key
        | (NONE, NONE) =>
                  let val key = {number = !key_count, text = text}
                  in key_count := !key_count + 1; HashArray.update (!keys, text, key); key end
    fun rule_name (Prf_id raw : Prf) = ProofPasses.ctor_name raw
    (* the text that says which sequents are the same: the names are those of the syntax tree *)
    fun plain show = strip_ansi (without_colours (fn () => with_show_types false show))
    (* the text for the reader. [WHY] Printing again costs time, and a text that may_occur excludes has nothing to change. *)
    fun shown_as key show = if DisplayName.may_occur key then plain (fn () => TreePrinter.names_shown show) else key
    fun shown show = shown_as (plain show) show
    fun sequent stmt = html_escape (shown (fn () => Stmt.Expression.dStr dStr_init stmt))
    fun example beforeStmt added afterStmt =
      htP "Premise" ^ htPre (sequent beforeStmt) ^
      htP ("Append " ^ htElem "mark" (htCode (html_escape (shown (fn () => Ctx.Expression.dStr dStr_init added))))) ^
      htP "Conclusion" ^ htPre (sequent afterStmt)
    (* The conclusion of an inference, computed once per shared proof object.
       [WHY] #8214: NodeMemo compares nodes by identity; it is only a cache here and cannot influence the pages. A node
       holds nothing but the conclusion and its text, which are functions of the proof alone; a
       missed hit computes them again with the same result. Which step a reference names is
       decided in visit from that text. Only proofs outside alias bodies come here (visit passes
       the premises of an alias, never its body), so every key is derived in the empty
       environment; bodies go through Thm.derive_in with their own premises. *)
    (* [WHY] A node keeps the nodes of its premises: NodeMemo does not store a small subproof, so its conclusion was derived
       again for every step above it. A citation has no subproof; its node is kept by the cited name. *)
    fun new_node p =
      let
        val premises = NodeMemo.new (fn _ => SOME 0) : (Prf, node) NodeMemo.table   (* few nodes: one bucket is enough *)
        fun premise q = NodeMemo.lookup premises q (fn () => node_of q)
        val conclusion = statement_of o premise
      in
        Node {key = ref NONE, premise = premise,
              statement =
                case p of
                    (* [WHY] an alias body reads its premises through slots, so it is derived with
                       the premises' conclusions bound to them *)
                    Prf_id (PAlias_prf (_, ps, body)) => Thm.derive_in (List.map conclusion ps) body
                  | _ => Thm.inference_conclusion conclusion p}
      end
    and node_of (p : Prf) : node =
      case p of
          Prf_id (PThm_prf nm) =>
            (case HashArray.sub (citations, nm) of
                 SOME nd => nd
               | NONE => let val nd = new_node p in HashArray.update (citations, nm, nd); nd end)
        | _ => NodeMemo.lookup (!nodes) p (fn () => new_node p)
    fun sequent_parts text st =
      case st of
          EInject (HA (ApStmt (thy, ctx, fm))) =>
            SOME (text (fn () => Theory.Expression.dStr dStr_init thy),
                  text (fn () => Ctx.Expression.dStr dStr_init ctx),
                  text (fn () => Truth.Expression.Expression.dStr dStr_init fm))
        | _ => NONE
    (* [WHY] The steps of a proof have the same few theories and contexts, so the texts printed last are kept. The trees are
       compared, not their places in memory: the result is the same however a proof shares them. *)
    fun recent print =
      let val known = ref []
          fun text tree =
            case List.find (fn (other, _) => other = tree) (!known) of
                SOME (_, t) => t
              | NONE => let val t = plain (fn () => print dStr_init tree)
                        in known := (tree, t) :: List.take (!known, Int.min (List.length (!known), 7)); t end
      in text end
    val theory_text = recent Theory.Expression.dStr
    val context_text = recent Ctx.Expression.dStr
    fun sequent_key st =
      case st of
          EInject (HA (ApStmt (thy, ctx, fm))) =>
            String.concatWith "\n" [theory_text thy, context_text ctx, plain (fn () => Truth.Expression.Expression.dStr dStr_init fm)]
        | _ => plain (fn () => Stmt.Expression.dStr dStr_init st)
    (* [WHY] A step whose sequent is the statement of another named result (an index theorem or a
       library lemma with a derivation page) is cited by that name and not expanded: each page
       shows its own proof down to the named results it uses, as a written proof would. *)
    val named =
      let val results = List.map (fn (r, th) => (#number (intern (sequent_key (Thm.Stmt_Expression th))), r)) Derivations.all
          val table = Array.array (!key_count, NONE)
      in List.app (fn (k, r) => Array.update (table, k, SOME r)) results; table end
    fun named_result ({number, ...} : key) = if number < Array.length named then Array.sub (named, number) else NONE
    val library_example = ref NONE : string option ref
    (* [WHY] #8224, define then generate: the worked example of each proof constructor (the
       step with the shortest sequent among all derivation pages, and its premises) is recorded
       here while the derivations are written, and saved as data (MKTD1A_constructor_examples.json),
       which tools/render_proof_constructors.py reads. It used to parse the derivation HTML,
       which broke when the page format changed. *)
    fun sequent_text st =
      case sequent_parts shown st of
          SOME (t, c, f) => "(" ^ t ^ "," ^ c ^ s_derives ^ f ^ ")"
        | NONE => shown (fn () => Stmt.Expression.dStr dStr_init st)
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
          "{\"derivation\": " ^ str (Derivations.name (#result st)) ^ ", \"place\": " ^ str (Derivations.place_id (#place st)) ^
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
        val header = page_start ("Proof alias " ^ nm, "../")
        val example = case List.find (fn (r, _) => r = nm) (!alias_examples) of
            NONE => htP "Not used on any derivation page."
          | SOME (_, {step, premises, body, ...}) =>
              htH2 "Body at its shortest use" ^
              htP ("Used at " ^ htAA [htAttr "href" ("../" ^ Derivations.place_address (#result step, #place step))]
                     (html_escape (Derivations.name (#result step)) ^
                      (case #place step of Derivations.StepNumber n => " / " ^ Int.toString n | Derivations.Conclusion => "")) ^
                   ". Each premise of that use fills a slot; the pedestal checks this body at every use.") ^
              alias_body_html (premises, body)
      in write_both ("proofs/" ^ alias_page nm)
           (header ^ htH2 "Rule" ^ htPre (html_escape note) ^ example ^ html_footer_sub) end
    fun write_alias_index () =
      let val header = make_html_header ("Proof aliases", "Derived rules shown as one step on the derivation pages", "../", false)
          fun item (nm, note) = htLiA [] (htAA [htAttr "href" (alias_page nm)] (htCode (html_escape nm)) ^
                                          " &middot; " ^ html_escape note)
      in write_both "proofs/aliases.html"
           (header ^ htUl (String.concat (List.map item (List.rev (!SeqKitBase.alias_notes)))) ^ html_footer_sub) end
    (* The data of a derivation (mktd1/site/derivations.ML): its steps, and the names that they use. The page
       shows them as lines, without prose (decision mktd1/derivation-lines; shared/html/outline_format.md). The steps are
       collected first and written when it is known which of them the conclusion uses. A sequent has one step on its
       page; a premise is a step of the same page or a named result.
       [WHY] A step used to be cited from whatever page printed its sequent first, so a proof cited steps of
       unrelated proofs. *)
    datatype premise = Step of int | Result of Derivations.result   (* the index of a step; a named result *)
    type step = {proof : Prf, statement : Stmt.Expression, key : key, premises : (premise * Stmt.Expression) list}
    val read_back = ref 0
    fun write_derivation (result, th) =
      let
        val _ = (nodes := new_nodes (); keys := HashArray.hash 1024)
        val name = Derivations.name result
        val steps = ref ([] : step list)   (* the last one first *)
        val count = ref 0
        val printed : (int * int) list Array.array = Array.array (1024, [])   (* the number of a key and its step *)
        fun step_of ({number, ...} : key) =
          Option.map #2 (List.find (fn (k, _) => k = number) (Array.sub (printed, number mod Array.length printed)))
        fun print_step ({number, ...} : key, i) =
          let val b = number mod Array.length printed in Array.update (printed, b, (number, i) :: Array.sub (printed, b)) end
        fun key_of (Node {key, statement, ...}) =
          case !key of
              SOME known => known
            | NONE => let val new = intern (sequent_key statement) in key := SOME new; new end
        (* the step or the result that proves the conclusion of p, and that conclusion *)
        fun visit is_root (p : Prf, nd as Node {premise, statement, ...}) : premise * Stmt.Expression =
          let
            val key = key_of nd
            (* [WHY] #8220: a pedestal citation PThm_prf nm is a link to the derivation of nm, like a sequent that
               states a named result; a lemma label that names an index entry has the page of the entry *)
            val cited = if is_root then NONE else
                          case (named_result key, p) of
                              (SOME other, _) => if Derivations.name other = name then NONE else SOME other
                            | (NONE, Prf_id (PThm_prf nm)) => SOME (Derivations.the nm)
                            | _ => NONE
            val place =
              case (cited, step_of key) of
                  (SOME other, _) => Result other
                | (NONE, SOME i) => Step i
                | (NONE, NONE) =>
                    let
                      (* a proof alias is one step citing its premises; its body is on its page *)
                      val children = case p of Prf_id (PAlias_prf (_, ps, _)) => ps | _ => Thm.prev_proofs p
                      val premises = List.map (fn q => visit false (q, premise q)) children
                    in
                      (* the sequent of this step may have been derived for one of its premises *)
                      case step_of key of
                          SOME i => Step i
                        | NONE =>
                            let val i = !count
                            in count := i + 1;
                               steps := {proof = p, statement = statement, key = key, premises = premises} :: !steps;
                               print_step (key, i);
                               Step i end
                    end
          in (place, statement) end
        val (conclusion, proved_statement) = visit true (Thm.prf th, node_of (Thm.prf th))
        val root = case conclusion of Step i => i | Result other => raise Fail (name ^ " cites " ^ Derivations.name other)
        val _ = if proved_statement = Thm.Stmt_Expression th then ()
                else raise Fail ("Derivation conclusion differs from " ^ name)
        val all = Vector.fromList (List.rev (!steps))
        (* the number of a step; 0: the conclusion does not use it. The premises of a step come before it. *)
        val numbers = Array.array (Vector.length all, 0)
        val _ = Array.update (numbers, root, 1)
        val _ = List.app (fn i =>
                  if Array.sub (numbers, i) = 0 then () else
                    List.app (fn (Step k, _) => Array.update (numbers, k, 1) | _ => ()) (#premises (Vector.sub (all, i))))
                  (List.tabulate (root + 1, fn i => root - i))
        val _ = Array.foldli (fn (i, used, n) => if used = 0 then n else (Array.update (numbers, i, n + 1); n + 1)) 0 numbers
        val kept = List.filter (fn i => Array.sub (numbers, i) > 0) (List.tabulate (root + 1, fn i => i))
        (* theory, context and formula of a step: the texts from its key (sequent_key), with the names as they are shown *)
        fun parts ({key, statement, ...} : step) =
          case (statement, Substring.position "\n" (Substring.full (#text key))) of
              (EInject (HA (ApStmt (thy, ctx, fm))), (t, rest)) =>
                let val (c, f) = Substring.position "\n" (Substring.triml 1 rest)
                    fun part text show = shown_as (Substring.string text) show
                in {theory = part t (fn () => Theory.Expression.dStr dStr_init thy),
                    context = (ctx, part c (fn () => Ctx.Expression.dStr dStr_init ctx)),
                    formula = (fm, part (Substring.triml 1 f) (fn () => Truth.Expression.Expression.dStr dStr_init fm))} end
            | _ => raise Fail (name ^ ": a step does not state a sequent")
        val names = DerivationNames.table ()
        fun grouped print = without_colours (fn () => TreePrinter.grouped (DerivationNames.add names) (fn () => with_show_types false print))
        (* [WHY] many steps have the same context; it is printed once *)
        val context_lines : (Ctx.Expression * DerivationNames.line) list HashArray.hash = HashArray.hash 1024
        fun context_line (ctx, text) =
          let val known = getOpt (HashArray.sub (context_lines, text), [])
          in case List.find (fn (other, _) => other = ctx) known of
                 SOME (_, line) => line
               | NONE =>
                   let val shown = grouped (fn () => Ctx.Expression.dStr dStr_init ctx)
                       val line = DerivationNames.line
                                    (DerivationNames.add names (DerivationNames.Context, TreePrinter.ContextTree ctx, shown))
                   in HashArray.update (context_lines, text, (ctx, line) :: known); line end end
        val kept_parts = List.map (fn i => (i, parts (Vector.sub (all, i)))) kept
        (* the conclusion is written without names: it is the statement of the result *)
        fun sequent_lines (i, {theory, context as (_, c), formula = (fm, f)}) =
          ( if i = root then List.map DerivationNames.line [theory, c, f]
             else [DerivationNames.line theory, context_line context,
                   DerivationNames.line (grouped (fn () => Truth.Expression.Expression.dStr dStr_init fm))])
        fun number i = Array.sub (numbers, i)
        fun step_at (i, statement) : derivation_step =
          {result = result, place = Derivations.StepNumber (number i), statement = statement}
        fun premise_step (Step i, statement) = step_at (i, statement)
          | premise_step (Result other, statement) = {result = other, place = Derivations.Conclusion, statement = statement}
        fun record i =
          let
            val {proof as Prf_id raw, statement, key, premises} = Vector.sub (all, i)
            val step = step_at (i, statement)
          in
            (case (!library_example, raw) of
                 (NONE, PInCtx_prf (added as EInject (HX (XCtx (_ :: _))), child)) =>
                   if List.null (Thm.prev_proofs child) then () else
                     library_example := SOME (example (statement_of (node_of child)) added (#statement step) ^
                       htP (htAA [htAttr "href" ("../" ^ Derivations.place_address (result, #place step))]
                           (html_escape name ^ ", step " ^ Int.toString (number i))))
               | _ => ());
            (case raw of
                 PAlias_prf (nm, _, body) => record_alias_example (nm, String.size (#text key), step, List.map #2 premises, body)
               | _ => record_example (rule_name proof, String.size (#text key), step, List.map premise_step premises))
          end
        val _ = List.app record kept
        (* the names are known after every text was added *)
        val sequents = DerivationNames.written names (List.concat (List.map sequent_lines kept_parts))
        fun step_lines (i :: rest, (n1, theory) :: (n2, context) :: (n3, formula) :: sequents) =
              let val {proof, premises, ...} : step = Vector.sub (all, i)
                  fun premise (Step k, _) = Derivations.Step (number k) | premise (Result r, _) = Derivations.Result r
              in List.map Derivations.NameLine (n1 @ n2 @ n3) @
                 Derivations.StepLine {rule = Derivations.rule proof, premises = List.map premise premises,
                                       theory = theory, context = context, formula = formula} :: step_lines (rest, sequents) end
          | step_lines _ = []
        val lines = step_lines (kept, sequents)
        val postulates = Thm.unchecked_assumptions (Thm.prf th)
        val data = Derivations.json {postulates = postulates, lines = lines}
        (* [WHY] (#8531) The file must say what the pedestal has derived. So it is read back, with every name written out, and
           compared with the rules, the premises and the printed sequents of the proof. *)
        val read = DerivationReader.read data handle DerivationReader.Refused why => raise Fail (name ^ ": " ^ why)
        val steps = List.mapPartial (fn Derivations.StepLine s => SOME s | _ => NONE) lines
        val proved = ListPair.mapEq (fn ((_, {theory, context = (_, c), formula = (_, f)}), {rule, premises, ...}) =>
              {rule = Derivations.read_rule rule, premises = List.map Derivations.read_premise premises,
               theory = theory, context = c, formula = f}) (kept_parts, steps)
        val _ = if #postulates read = postulates andalso #steps read = proved then ()
                else raise Fail (name ^ ": the data of the derivation does not read back as its proof")
        val _ = read_back := !read_back + 1
      in write_file (generated_out_dir ^ "/" ^ Derivations.file result) data end
    val _ = List.app write_derivation Derivations.all
    val _ = print ("[STP EXPORT] derivations that read back as their proofs: " ^ Int.toString (!read_back) ^ " of " ^
                   Int.toString (List.length Derivations.all) ^ "\n")
    val _ = write_both Derivations.page
      (page_start ("Derivation", "") ^
       htDivA [htAttr "id" "derivation-page"]
         (htNoscript "This page needs JavaScript. The data of the derivation of NAME is the file proofs/NAME.json.") ^
       htScriptA [htAttr "src" "../js/derivation.js", htAttr "type" "module"] "" ^ html_footer)
    val _ = write_both (system_file nameMKTD1A "constructor_examples.json") (constructor_examples_json ())
    val _ = List.app write_alias_page (List.rev (!SeqKitBase.alias_notes))
    val _ = write_alias_index ()
    val _ =
      let
        val initial = Thm.Ident Fau (EAnti (EVar GlobVar.valpha))
        val added = Ctx_EQuote (XCtx_of_formulas [EAnti (EVar GlobVar.vbeta)])
        val extended = Thm.InCtx added initial
        val header = page_start (#title in_context_rule, "../")
        val body = htP (#description in_context_rule) ^
          htH2 "Inference rule" ^ htPre "T, &Gamma; &#8866; &phi;\n&mdash;&mdash;&mdash;&mdash;&mdash;&mdash;&mdash;&mdash;&mdash;&mdash;&mdash;&mdash;\nT, &Gamma; ++ &Delta; &#8866; &phi;" ^
          htP "&Gamma; ++ &Delta; is the context &Gamma; concatenated with the context &Delta;. A context is a list of formulas." ^
          htH2 "Starting from identity" ^ example (Thm.Stmt_Expression initial) added (Thm.Stmt_Expression extended) ^
          (case !library_example of NONE => "" | SOME ex => htH2 "In the library" ^ ex) ^
          htH2 "Defined in the pedestal" ^ htP (htCode "InCtx_Stmt_Expression" ^ " in " ^ htCode "program/mktd1/pedestal/05_rules.ML" ^
            " computes the extended sequent. " ^ htCode "Thm.InCtx" ^ " and the proof replay in " ^ htCode "program/mktd1/pedestal/07_theorems.ML" ^
            " record the constructor and compute the statement that it proves from the statement that its single premise proves.")
      in write_both ("proofs/" ^ #page in_context_rule)
           (header ^ body ^ html_footer_sub) end
    val _ = if OS.FileSys.isDir (generated_out_dir ^ "/theorems") handle OS.SysErr _ => false
            then () else OS.FileSys.mkDir (generated_out_dir ^ "/theorems")
    fun write_lemma (name, th) =
      let
        val header = page_start (html_escape name, "../")
        val key = name ^ "-statement"
        val _ = remember_statement key (fn () => Stmt.Expression.dStr dStr_init (Thm.Stmt_Expression th))
        val body = htPreA [htAttr "class" "outline"] (render_formula ("../" ^ entries_page) key) ^
                   htH2 "Proof" ^ htP (htAA [htAttr "href" ("../" ^ Derivations.address (Derivations.the name))] "All pedestal inference steps") ^
                   htPre (proof_summary_html (Thm.prf_tree_summary 4 (Thm.prf th)))
        val statement_key = case Thm.Stmt_Expression th of
            EInject (HA (ApStmt (_, ctx, EInject (HQuote _)))) =>
              if ctx = Ctx_EQuote (XCtx []) then name else key
          | _ => key
        val number = outline_position name
        fun field label value = htTr (htThA [htAttr "class" "field-name"] label ^
                                      htTdA [htAttr "class" "field-value"] value)
        val {unicode, ascii} = both_forms ("../" ^ entries_page) statement_key (#formula (texts_of statement_key))
        fun formula label form cls = field label (htDivA [htAttr "class" cls] form)
        val reading = if name = "lem_omega_pigeonhole" then
          field "In plain words" "For every natural number n, there is no injection from omega into n." else ""
        val fields = field "Classification" "Library lemma" ^ reading ^ discouraged_row "../" name ^
          formula "Formula (Unicode)" unicode "formula-unicode" ^
          formula "Formula (ASCII)" ascii "formula-ansii" ^
          field "Proof Term" (htAA [htAttr "href" ("../" ^ entry_proof_page name)] "Outline of the proof tree") ^
          field "Derivation" (htAA [htAttr "href" ("../" ^ Derivations.address (Derivations.the name))] "Every pedestal inference step") ^
          Mktd1UsedBy.row "../" name
        val row = htTrA [htAttr "class" "external-row"] (htTdA [htAttr "class" "external-entity"]
          (htTableA [htAttr "class" "internal-entity-table"] (htTbody fields)))
      in
        write_both (lemma_statement_page name) (theorem_page (number, html_escape name, row));
        write_both (entry_proof_page name) (header ^ body ^ html_footer_sub)
      end
    (* [WHY] The outline is a tree of collapsible sections
       (program/mktd1/outline.txt). A membership lemma lem_X_membership belongs to its
       definition def_X and follows it, or stands at the line [membership]; congruence lemmas form the collapsed section "Congruence rules"; the
       spec places the other lemmas. Every axiom sits in "Axioms". *)
    val spec = outline_spec
    fun one (r as (_, kind, name, _, _)) =
      unnumbered_row {name = name, kind = kind, html = outline_html_rows [r], text = outline_plain [r]}
    val (lemRows, entryRows) = List.partition (fn (_, kind, _, _, _) => kind = "Lem") rows
    (* [WHY] The sorts ("Sort", not "Typ"; a sort family is "Sort Schema")
       and the constants come first in the outline (operator
       2026-12-08). The types are the MKTD1A sorts of the symbol registry (symbol_systems.ML,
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
      unnumbered_row {name = name, kind = shown,
       html = htSpanA [htAttr "class" ("ol-kind ol-" ^ kind)] (outline_pad 4 shown) ^
              htAA [htAttr "class" "ol-name", htAttr "href" ("symbols/" ^ slug)] (html_escape name) ^
              typedHtml ^ html_escape form ^ "\n" ^
              (if not hasNotation then "" else
                 htSpanA [htAttr "class" "ol-kind ol-Notation"] (outline_pad 4 notationWord) ^
                 html_escape name ^ "   " ^ html_escape notation ^ "\n") ^
              "  " ^ outline_comment_html gloss ^ "\n",
       text = outline_pad 4 shown ^ name ^ typed ^ form ^ "\n" ^
              (if not hasNotation then "" else
                 "  " ^ outline_pad 4 notationWord ^ name ^ "   " ^ notation ^ "\n") ^
              "  " ^ outline_comment_text gloss ^ "\n"}
      end
    fun declaration kind = declaration_shown kind kind
    val types =
      List.mapPartial (fn (slug, roles, system) =>
        if List.exists (fn r => r = RoleSort orelse r = RoleSortFamily) roles
           andalso (system = InMKTD1A orelse system = InBoth) then
          case List.find (fn p => #1 p = slug) personal_symbol_pages of
              SOME p => SOME (declaration_shown "Sort"
                                (if List.exists (fn r => r = RoleSortFamily) roles
                                 then "Sort " ^ schemaWord else "Sort") (#2 p, slug, "", "", #3 p))
            | NONE => NONE
        else NONE) symbol_roles
    (* the metalevel signatures are those of the pedestal constructors (TpIn, CpKappa:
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
          if not (PedestalDefinitions.is_registered name) orelse
             List.exists (fn (_,_,entry,_,_) => entry = name) entryRows then NONE
          else let val fm = PedestalDefinitions.def_formula (PedestalDefinitions.lookup_cert name)
                   fun printFm () = with_show_types false (fn () => Truth.Expression.dStr dStr_init fm)
               in SOME (one ("", "Def", name, remember_statement name printFm, "")) end
      | registeredRow _ = NONE
    val definitions = List.mapPartial registeredRow spec
    val statements = definitions @ List.map one entryRows
    val lemmaItems = List.map one lemRows
    (* The occurrence printer gives each defined head its pedestal registration key.
       Map the notation-page spelling of the same head back to that definition. *)
    fun definingRow (key,name) =
      if List.exists (fn r => #name r = name) statements then SOME (reference_page key, name) else NONE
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
        else if one_of ["impl-conn", "iff-conn", "and-conn", "or-conn", "eq-pred", "neq-pred", "notin-pred", "turnstile-derivability"] then NfInfix glyph
        else if one_of ["neg-conn"] then NfPrefix glyph
        else if one_of ["enc", "ifv-pred", "ffi-pred", "nfv-pred"] then NfCall glyph
        else if one_of ["forall-binder", "exists-binder", "eps-binder", "eps-class-binder"] then NfBinder glyph
        else if one_of ["top-const", "bot-const", "empty-list-const", "theory-tau", "theory-fau"] then NfSymbol glyph
        else if one_of ["let-binder"] then NfMixfix "let _ = _ in _"
        else if one_of ["implicit-substitution"] then NfMixfix "_[_/_]"
        else if one_of ["explicit-substitution"] then NfMixfix ("_" ^ g_z_notation_left_image_bracket ^ "_/_" ^ g_z_notation_right_image_bracket)
        else raise Fail ("outline: state the form of the notation " ^ slug ^ " (form_of_page): " ^ glyph)) end
    fun syntax (slug, glyph, gloss, _, signatureText, _, _, _, _) =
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
    fun follows l =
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
              walk r ((n, t, case st of Structure _ => true | _ => false) :: List.filter (fn (lv, _, _) => lv < n) open_) acc
          | walk (OlsPlace _ :: r) open_ acc = walk r open_ acc
          | walk (OlsEntry e :: r) open_ acc =
              walk r open_ (if not (allowed open_) andalso
                               List.exists (fn (_, k, n, _, _) => n = e andalso k = "Axm") entryRows
                            then e :: acc else acc)
      in walk spec [] [] end
    val _ = if List.null misplacedAxioms then ()
            else raise Fail ("outline: axioms outside the section Axioms and outside every structure: " ^ String.concatWith ", " misplacedAxioms)
    val prepared = outline_prepare {aliases = aliases, definitions = [], tree = outline_tree
      {spec = spec, items = entryItems, lemmas = lemmaItems, places = [("pedestal", [pedestal_rules ()])],
       follows = follows, extra = extra}}
    val tree = DefiningAxioms.with_comments nameMKTD1A prepared
    val _ = defining_axioms := List.concat (List.map (fn (symbol, names) =>
      case List.find (fn r => #name r = symbol) entryItems of
          SOME r => [(symbol, names), (OS.Path.file (outline_name_href r), names)]
        | NONE => raise Fail symbol) (DefiningAxioms.of_tree nameMKTD1A prepared))
    fun remember (OlSection {children,...}) = List.app remember children
      | remember (OlItem row) =
          HashArray.update (outline_positions, #name row, #shown (#number row))
      | remember (OlNote _) = ()
    val _ = List.app remember tree
    val _ = List.app write_lemma lemmas
    val plain = outline_text
      {system = nameMKTD1A,
       source = "set_theory_prover/program/mktd1/library/entries.ML and the library lemmas (DefGen.verify)",
       generator = "set_theory_prover/program/mktd1/site/MKTD1A_html_generator.ML (write_outline)",
       sections = SOME "set_theory_prover/program/mktd1/outline.txt",
       kinds = "Sort Var Metavar Param Symb Notation Def Axm Thm Lem Rul Stm; Schema marks a family",
       rules = "", tree = tree}
    val page =
      outline_document (nameMKTD1A, outline_number_width tree, outline_tree_html tree)
    val _ = write_both (outline_text_file nameMKTD1A) plain
    val _ = write_both (outline_source_file nameMKTD1A) (mktd1_source_bundle ())
    val _ = write_both (outline_mktd1_stem ^ ".html") page
  in
    List.length rows
  end;
