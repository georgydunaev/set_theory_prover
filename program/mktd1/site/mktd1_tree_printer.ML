(**
  program/mktd1/site/mktd1_tree_printer.ML
  The recursion over the syntax tree that the pages and the book use (#8530).
  Loaded by MKTD1A_html_generator.ML, after the files it loads before this one.

  capture prints a tree and returns the text and the list of its marks. A mark says what a piece of the text is: a sign with
  its page, a named symbol, the declaration of a bound variable, a bound variable, a free variable, a schema letter. The
  constructor of the tree gives the mark; no character of the text is read to find it. Unicode, ASCII and LaTeX are
  written from the same marks (html, ascii, latex). How a variable is shown is computed from its name by DisplayName
  (shared/libs/display_name.ML); names_shown does it for plain text.
**)

structure TreePrinter =
struct

  (* page, title, LaTeX; a sign with an empty page is no link *)
  type sign = string * string * string
  datatype mark =
      Sign of sign
    | Occurrence of PrintOccurrence.role
    | Letter of string                                        (* a free variable that is no class variable: its sort *)
    | RuleOpen | RuleComma | RuleBar | RuleClose              (* the parts of a rule: premises above, conclusion below *)
    | NoPremise                                               (* the empty place above the line *)
  type captured = string * (mark * string) vector

  val emit : (mark * string -> string) option ref = ref NONE
  fun mark m text = case !emit of NONE => text | SOME f => f (m, text)

  (* ------------------------------ signs ------------------------------ *)

  fun sign_of text : sign option =
    case lookup_word_symbol text of
        SOME s => SOME s
      | NONE => Option.map (fn (_, href, title, latex) => (href, title, latex))
                           (List.find (fn (s, _, _, _) => s = text) utf8_operators)
  (* one sign or word of the notation, with its page from the table of symbols; blanks around it stay *)
  fun sign text = case sign_of (trim_spaces text) of SOME s => mark (Sign s) text | NONE => mark (Sign ("", "", "")) text
  fun part (href, title, latex) text = mark (Sign (href, title, latex)) text

  val comprehension_page = "symbols/class-comprehension.html"
  val comprehension_title = "Class comprehension { x | " ^ g_greek_kai_symbol ^ " } (AST constructor: CpKappa, binder)"
  val separator_title = "Class comprehension separator | in { x | " ^ g_greek_kai_symbol ^ " } (AST constructor: CpKappa, binder)"
  val stored_page = "symbols/stored-type-brackets.html"
  fun stored side = (stored_page, side ^ " stored-type annotation bracket [ ... @ ... ] (TyVariable / Stored AST Type)", "")
  fun substitution side = ("symbols/implicit-substitution.html", side ^ " substitution bracket [t/x]", "")
  val explicit_slash = ("symbols/explicit-substitution.html", "Explicit substitution e(|t/x|) (ESubst)", "/")
  val let_equals = ("symbols/let-binder.html", "Explicit let-binder let x = t in e", "=")
  val conditional = ("symbols/class-if-then-else.html", "Conditional IF-THEN-ELSE-FI")
  val no_page_list = ("", "", "[\\,]")

  (* ------------------------- the recursion --------------------------- *)

  (* [WHY] The printers of the pedestal call each other through references, one for each type of trees. The printers below stand
     in these references while a tree is printed, so one recursion passes through all types, and a constructor that has no
     printer here is still printed by the pedestal. capture compares the text with the text of the pedestal's printers. *)
  val undo : (unit -> unit) list ref = ref []
  fun replace r new = let val old = !r in r := new; undo := (fn () => r := old) :: !undo end
  fun restore () = (List.app (fn f => f ()) (!undo); undo := [])

  val sort = ref ""
  fun sort_name ty =
    if ty = TClass_Expression orelse ty = TClass then ""
    else if ty = TTruth_Expression orelse ty = addexpr TTruth_Expression then "formula variable"
    else if ty = TType orelse ty = addexpr TType then "type variable"
    else if ty = TVariable orelse ty = addexpr TVariable then "variable-name variable"
    else if ty = TTheory orelse ty = addexpr TTheory orelse ty = addexpr (addexpr TTheory) then "theory variable"
    else if ty = TCtx orelse ty = addexpr TCtx orelse ty = addexpr (addexpr TCtx) then "context variable"
    else if ty = TTerm_Expression orelse ty = addexpr TClass_Expression then "term expression variable"
    else "variable"
  fun with_sort s f = let val old = !sort val _ = sort := s in f () before sort := old end

  fun stored_cover text ty dsz =
    colcover_hlp (part (stored "Left") "[") (part (stored "Right") "]") (sign "@") (SOME (ref BIBlue)) (!show_types)
      text (fn () => Huge.Col.Expression.dStr (flagoff (mkfree dsz)) ty)
  fun of_kind k = EInject (HHI (OpConstructor k))
  (* the variable with its type at a binder, and with its stored type in the formula with sorts *)
  fun variable is_binder dsz (tyv as TyVariable_id (v, ty)) =
    let val dsz = mkfree dsz
        val name = with_sort (sort_name ty) (fn () => withtyp_variable_dStr is_binder (SOME tyv) dsz v)
    in colcover_hlp "(" ")" ":" (SOME (ref ICyan)) is_binder
         (stored_cover name (if is_binder then of_kind UVariable else ty) dsz)
         (fn () => stored_cover (Huge.Col.Expression.dStr (flagoff (mkfree dsz)) ty) (of_kind UType) dsz)
    end

  (* a pair of brackets of the notation tables around a text, with a mark on each bracket *)
  fun around quote (left, left_sign) (right, right_sign) s =
    case String.fields (fn c => c = Char.chr 29) (quote (String.str (Char.chr 29))) of
        [a, b] => str_replace left (left_sign left) a ^ s ^ str_replace right (right_sign right) b
      | _ => raise Fail "TreePrinter.around: a bracket contains the separator"
  val antiquote_glyphs = (g_math_left_white_square_bracket, g_math_right_white_square_bracket)

  (* the expressions of a type: a variable, a term, and the constructions that every type has *)
  fun expression plain_antiquote ty quoted_dStr inner_dStr dsz e =
    let val again = expression plain_antiquote ty quoted_dStr inner_dStr dsz
        fun name declare dsz v =
          with_sort "variable-name variable" (fn () =>
            declare (fn () => withtyp_variable_dStr false NONE (flagoff (mkbound dsz)) v))
    in case e of
          EVar v => variable false (alqu dsz) (TyVariable_id (v, ty))
        | EInject c => inner_dStr dsz c
        | EAnti y => string_termantiq (SOME (ref Color_Off)) (quoted_dStr (set_stored_typ ty (flagoff dsz)) y)
        | ELOS y => Large.Obj.Expression.dStr (set_stored_typ TLOE dsz) y
        | ESubst (body, term, v) =>
            let val shown = Large.Obj.Expression.dStr (flagoff dsz) term
            in PrintOccurrence.binding v (fn declare =>
                 let val x = name declare dsz v
                 in again body ^ sign g_z_notation_left_image_bracket ^ shown ^ part explicit_slash "/" ^ x ^
                    sign g_z_notation_right_image_bracket end) end
        | ELet (body, term, v) =>
            let val shown = Large.Obj.Expression.dStr (flagoff dsz) term
            in PrintOccurrence.binding v (fn declare =>
                 let val x = name declare dsz v
                 in "(" ^ sign "let" ^ " " ^ x ^ " " ^ part let_equals "=" ^ " " ^ shown ^ " " ^ sign "in" ^ " " ^ again body ^ ")" end) end
        | EIf (p, a, b) =>
            let val (l, r) = antiquote_glyphs
                fun bracket latex = part (#1 conditional, #2 conditional, latex)
            in around (plain_antiquote (SOME (ref Color_Off))) (l, bracket (latex_of_glyph l)) (r, bracket (latex_of_glyph r))
                 (sign (conditional_word ty) ^ " " ^ Truth.Expression.dStr dsz p ^ " " ^ sign "THEN" ^ " " ^ again a ^ " " ^
                  sign "ELSE" ^ " " ^ again b ^ " " ^ sign "FI") end
    end
  and latex_of_glyph g = case sign_of g of SOME (_, _, latex) => latex | NONE => g

  (* the quotation of an expression, and a substitution in a quoted expression *)
  fun quoted plain_antiquote ty expression_dStr dsz e =
    case e of
        HQuote c => Expression_surround (aqreset dsz) (expression_dStr (flagoff (innerflagoff dsz)) c)
      | HSubst (body, term, v) =>
          expression plain_antiquote ty (fn _ => fn _ => "todolater1") (quoted plain_antiquote ty expression_dStr) dsz body ^
          part (substitution "Left") "[" ^ Large.Term.Expression.dStr dsz term ^ sign "/" ^
          Variable.Expression.dStr (mkbound dsz) v ^ part (substitution "Right") "]"

  fun collection old dsz (c as HHI k) =
    let val small = sco o sign
    in case k of
          OpClass => hco (sign "Class")
        | OpSet => lco (sign "Set")
        | OpFamily => hco (sign "Family")
        | OpConstructor UTruth => small "Truth"
        | OpConstructor UNat => small "Nat"
        | OpConstructor UString => small "String"
        | OpConstructor UCtx => small "Ctx"
        | OpConstructor UPrf => small "Prf"
        | OpConstructor UStmt => small "Stmt"
        | OpConstructor UTheory => small "Theory"
        | OpConstructor UVariable => small "Variable"
        | OpConstructor UType => small "Type"
        | OpConstructor UTerm => small "Term"
        | OpConstructor UName => small "Name"
        | OpConstructor (UExpression t) =>
            if t = TTruth then small "Fm" else Huge.Col.Expression.dStr dsz t ^ "." ^ small "Expression"
        | OpConstructor (Us_Variable t) => Huge.Col.Expression.dStr dsz t ^ "." ^ small "Variable"
        | _ => old dsz c
    end

  fun theory _ (HI t) =
    let val (text, glyph) = case t of IpFau => (s_fau, g_script_cap_f) | IpTau => (s_tau, g_math_script_cap_t)
    in str_replace glyph (sign glyph) text end

  fun red s = Colorise (ref IRed) s
  fun class_binder v symbol dsz body =
    PrintOccurrence.binding v (fn declare =>
      let val dsz = addbind (TyVariable_id (v, TClass_Expression)) dsz
      in Colorise (ref IPurple) symbol ^ declare (fn () => Class.Expression.dStr (mkbound dsz) (EVar v)) ^ red "." ^
         Truth.Expression.dStr (flagoff (innerflagoff dsz)) body end)
  (* the arguments of a symbol, and its look from shared/libs/notation.ML *)
  fun arguments dsz = List.map (Large.Obj.Expression.dStr dsz)

  fun class old dsz (c as HC x) =
    case x of
        CpKappa (Fm_TyBound_id (TyBound_id (TyVariable_id (v, _), body))) =>
          PrintOccurrence.binding v (fn declare =>
            let val dsz = addbind (TyVariable_id (v, TClass_Expression)) dsz
                fun piece latex text =
                  red (part (comprehension_page, if text = "|" then separator_title else comprehension_title, latex) text)
            in piece "\\{" "{" ^ declare (fn () => Class.Expression.dStr (mkbound dsz) (EVar v)) ^ piece " \\mid" "|" ^
               Truth.Expression.dStr (flagoff (innerflagoff dsz)) body ^ piece "\\}" "}" end)
      | CpEps (Fm_TyBound_id (TyBound_id (TyVariable_id (v, _), body))) => class_binder v (sign s_eps_set) dsz body
      | CpEpsClass (Fm_TyBound_id (TyBound_id (TyVariable_id (v, _), body))) => class_binder v (sign s_eps_class) dsz body
      | CpBinder (s, Fm_TyBound_id (TyBound_id (TyVariable_id (v, _), body))) =>
          class_binder v (named_piece (PrintOccurrence.ClassBinder, s, 1) (binder_notation_of s)) dsz body
      | CpFV t =>
          (case lte_sort_prefix_and_body dsz t of
              ("", body) => Colorise_Func_Symb (sign "FV") ^ body
            | (prefix, body) => Colorise_Func_Symb (sign (prefix ^ ".FV")) ^ "(" ^ body ^ ")")
      | CpCtxFV t => Colorise_Func_Symb (sign "Ctx.FV") ^ "(" ^ Ctx.Expression.dStr (flagon dsz) t ^ ")"
      | CpEnc t => Colorise (ref ICyan) (sign "Enc") ^ "(" ^ Large.Obj.Expression.dStr (flagon dsz) t ^ ")"
      (* [WHY] The pedestal marks the pieces of a named operator itself (named_piece). *)
      | CpSymbol _ => old dsz c

  fun formula old outer (e as HP x) =
    let
      val flag = #field_flag outer
      val inner = #field_innerflag outer
      val dsz = innerflagon (flagon outer)
      val show = Truth.Expression.dStr
      fun infix_formula s (a, b) = parenf inner (a ^ sign s ^ b)
      fun quantifier glyph universal (vty as TyVariable_id (v, ty)) body =
        let
          val bodyState = innerflagon (flagoff (addbind (anotherexpr vty) dsz))
          fun guard (EInject (HP (TpIn (index, domain))), rest) =
                if index = EVar v andalso not (Class.Expression.isFree
                     {field_bovar=[], field_x=vty, field_aqtcnt=Nat.zero} domain)
                then SOME (domain, rest) else NONE
            | guard _ = NONE
          val bounded = if ty <> TClass then NONE
            else case (universal, body) of
                (true, EInject (HP (TpImpl pair))) => guard pair
              | (false, EInject (HP (TpConj [a, b]))) => guard (a, b)
              | _ => NONE
        in PrintOccurrence.binding v (fn declare =>
             parenf (flag andalso inner) (sign glyph ^
               (case bounded of
                  SOME (domain, rest) =>
                    "(" ^ declare (fn () => withtyp_variable_dStr true (SOME vty) (mkbound dsz) v)
                    ^ sign s_in ^ Class.Expression.dStr dsz domain ^ ")" ^ show bodyState rest
                | NONE => declare (fn () => variable true (mkbound dsz) vty) ^ show bodyState body)))
        end
      fun connective (prefix, infix_sign) fs =
        case fs of
            [] => sign prefix ^ part no_page_list "[]"
          | [f] => sign prefix ^ "[" ^ show (innerflagoff (flagoff dsz)) f ^ "]"
          | _ =>
              let fun members [f] = [show (flagoff dsz) f]
                    | members (f :: rest) = show (flagon dsz) f :: members rest
                    | members [] = []
              in parenf inner (String.concatWith (sign infix_sign) (members fs)) end
      val variable_state = set_stored_typ (addexpr (of_kind UVariable)) dsz
    in
      case x of
          TpBot => Colorise_Pred_Const (sign s_bot)
        | TpTop => Colorise_Pred_Const (sign s_top)
        | TpNeg (EInject (HP (TpSymbol ("Eq", _, [a, b])))) =>
            infix_formula s_neq (Large.Obj.Expression.dStr dsz a, Large.Obj.Expression.dStr dsz b)
        | TpNeg (EInject (HP (TpIn (a, b)))) =>
            infix_formula s_notin (Class.Expression.dStr dsz a, Class.Expression.dStr dsz b)
        | TpNeg f => parenf (flag andalso inner) (sign s_neg ^ show (flagon dsz) f)
        | TpImpl (a, b) => infix_formula s_impl (show (flagon dsz) a, show (flagoff dsz) b)
        | TpIff (a, b) => infix_formula s_iff (show (flagon dsz) a, show (flagon dsz) b)
        | TpConj fs => connective (s_conj, s_and) fs
        | TpDisj fs => connective (s_disj, s_or) fs
        | TpFora (Fm_TyBound_id (TyBound_id (vty, body))) => quantifier s_fora true vty body
        | TpExis (Fm_TyBound_id (TyBound_id (vty, body))) => quantifier s_exis false vty body
        | TpBinder (s, Fm_TyBound_id (TyBound_id (vty as TyVariable_id (v, _), body))) =>
            PrintOccurrence.binding v (fn declare =>
              parenf (flag andalso inner) (named_piece (PrintOccurrence.FormulaBinder, s, 1) (binder_notation_of s) ^
                declare (fn () => variable true (mkbound dsz) vty) ^
                show (innerflagon (flagoff (addbind (anotherexpr vty) dsz))) body))
        | TpIn (a, b) => infix_formula s_in (Class.Expression.dStr dsz a, Class.Expression.dStr dsz b)
        | TpFFI (target, term, v) =>
            let val (prefix, body) = lte_sort_prefix_and_body (set_stored_typ (addexpr TTruth_Expression) dsz) target
            in Colorise_Pred_Symb (sign (if prefix = "" then "FFI" else prefix ^ ".FFI")) ^ "(" ^
               Large.Term.Expression.dStr (set_stored_typ (addexpr TClass_Expression) dsz) term ^ "," ^
               Variable.Expression.dStr variable_state v ^ "," ^ body ^ ")" end
        | TpIFV (v, target) =>
            let val (prefix, body) = lte_sort_prefix_and_body dsz target
            in Colorise_Pred_Symb (sign (if prefix = "" then "IFV" else prefix ^ ".IFV")) ^ "(" ^
               Variable.Expression.dStr variable_state v ^ "," ^ body ^ ")" end
        | TpCtxIFV (v, target) =>
            let val state = flagon (set_stored_typ (addexpr TCtx) dsz)
            in Colorise_Pred_Symb (sign "Ctx.IFV") ^ "(" ^ Variable.Expression.dStr variable_state v ^ "," ^
               (case target of
                    EInject (HLO (VSmall_Obj (EInject (HSO (SDpCtx c))))) => Ctx.Expression.dStr state c
                  | _ => Large.Obj.Expression.dStr state target) ^ ")" end
        (* [WHY] The pedestal marks the pieces of a named predicate itself; a statement has its own printer. *)
        | TpSymbol _ => old outer e
        | TpHolds _ => old outer e
    end

  fun context dsz (HX (XCtx fs)) =
    if null fs then sign "[]"
    else "[" ^ String.concatWith ";" (List.map (Truth.Expression.Expression.dStr dsz) fs) ^ "]"

  fun statement dsz (HA (ApStmt (thy, ctx, fm))) =
    parenf (#field_innerflag dsz) (Theory.Expression.dStr dsz thy ^ "," ^ Ctx.Expression.dStr dsz ctx ^ sign s_derives ^
                                   Truth.Expression.Expression.dStr dsz fm)

  (* the two printers of one more level of quotation, as Assign1 in mktd1/pedestal/03_printers.ML sets them *)
  fun level antiquote (expre_ref, expression_ref) (ty, dStr, expre_dStr, quoted_dStr) =
    (replace expre_ref (quoted antiquote ty dStr); replace expression_ref (expression antiquote ty quoted_dStr expre_dStr))

  fun install () =
    let
      val antiquote = !string_termantiq_ref
      fun e ty = expression antiquote ty
      fun brackets r (l, r') = let val old = !r in replace r (fn c => around (old c) (l, sign) (r', sign)) end
      val _ = replace Truth.Expre.dStr_ref (formula (!Truth.Expre.dStr_ref))
      val _ = replace Class.Expre.dStr_ref (class (!Class.Expre.dStr_ref))
      val _ = replace Huge.Col.Expre.dStr_ref (collection (!Huge.Col.Expre.dStr_ref))
      val _ = replace Theory.Expre.dStr_ref theory
      val _ = replace Ctx.Expre.dStr_ref context
      val _ = replace Stmt.Expre.dStr_ref statement
      val _ = replace Truth.Expression.dStr_ref (e TTruth_Expression Truth.Expression.Expression.dStr Truth.Expre.dStr)
      val _ = replace Class.Expression.dStr_ref (e (addexpr TClass) Class.Expression.Expression.dStr Class.Expre.dStr)
      val _ = replace Huge.Col.Expression.dStr_ref (fn dsz =>
                e TType Huge.Col.Expression.Expression.dStr Huge.Col.Expre.dStr (set_stored_typ TType dsz))
      val _ = replace Theory.Expression.dStr_ref (e (addexpr TTheory) Theory.Expression.Expression.dStr Theory.Expre.dStr)
      val _ = replace Variable.Expression.dStr_ref (e (addexpr TVariable) Variable.Expression.Expression.dStr Variable.Expre.dStr)
      val _ = replace Ctx.Expression.dStr_ref (e TCtx_Expression Ctx.Expression.Expression.dStr Ctx.Expre.dStr)
      val _ = replace Stmt.Expression.dStr_ref (e TStmt_Expression Stmt.Expression.Expression.dStr Stmt.Expre.dStr)
      val _ = replace Large.Obj.Expression.dStr_ref (e TWoInPr Large.Obj.Expression.Expression.dStr Large.Obj.Expre.dStr)
      val _ = replace Large.Term.Expression.dStr_ref (e TTerm_Expression Large.Term.Expression.Expression.dStr Large.Term.Expre.dStr)
      val _ = level antiquote (Truth.Expression.Expre.dStr_ref, Truth.Expression.Expression.dStr_ref)
                (Truth.Expression.storing_huge_type, Truth.Expression.dStr, Truth.Expression.Expre.dStr, Truth.Expression.Expression.Expression.dStr)
      val _ = level antiquote (Truth.Expression.Expression.Expre.dStr_ref, Truth.Expression.Expression.Expression.dStr_ref)
                (Truth.Expression.Expression.storing_huge_type, Truth.Expression.Expression.dStr, Truth.Expression.Expression.Expre.dStr, Truth.Expression.Expression.Expression.Expression.dStr)
      val _ = level antiquote (Huge.Col.Expression.Expre.dStr_ref, Huge.Col.Expression.Expression.dStr_ref)
                (Huge.Col.Expression.storing_huge_type, Huge.Col.Expression.dStr, Huge.Col.Expression.Expre.dStr, Huge.Col.Expression.Expression.Expression.dStr)
      val _ = level antiquote (Large.Obj.Expression.Expre.dStr_ref, Large.Obj.Expression.Expression.dStr_ref)
                (Large.Obj.Expression.storing_huge_type, Large.Obj.Expression.dStr, Large.Obj.Expression.Expre.dStr, Large.Obj.Expression.Expression.Expression.dStr)
      val _ = level antiquote (Class.Expression.Expre.dStr_ref, Class.Expression.Expression.dStr_ref)
                (Class.Expression.storing_huge_type, Class.Expression.dStr, Class.Expression.Expre.dStr, Class.Expression.Expression.Expression.dStr)
      val _ = level antiquote (Class.Expression.Expression.Expre.dStr_ref, Class.Expression.Expression.Expression.dStr_ref)
                (Class.Expression.Expression.storing_huge_type, Class.Expression.Expression.dStr, Class.Expression.Expression.Expre.dStr, Class.Expression.Expression.Expression.Expression.dStr)
      val _ = level antiquote (Name.Expression.Expre.dStr_ref, Name.Expression.Expression.dStr_ref)
                (Name.Expression.storing_huge_type, Name.Expression.dStr, Name.Expression.Expre.dStr, Name.Expression.Expression.Expression.dStr)
      val _ = level antiquote (Ctx.Expression.Expre.dStr_ref, Ctx.Expression.Expression.dStr_ref)
                (Ctx.Expression.storing_huge_type, Ctx.Expression.dStr, Ctx.Expression.Expre.dStr, Ctx.Expression.Expression.Expression.dStr)
      val _ = brackets string_termantiq_ref antiquote_glyphs
      val _ = brackets string_termquote_ref (g_single_left_pointing_angle_quotation_mark, g_single_right_pointing_angle_quotation_mark)
      val _ = brackets string_variantiq_ref (g_left_white_curly_bracket, g_right_white_curly_bracket)
    in () end

  (* a rule: the premises above the line, the conclusion below it *)
  fun rule (premises, conclusion) =
    mark RuleOpen "(" ^ (if null premises then mark NoPremise "" else String.concatWith (mark RuleComma ", ") premises) ^
    mark RuleBar (" " ^ g_box_drawings_light_horizontal ^ g_box_drawings_light_horizontal ^ g_box_drawings_light_horizontal ^ " ") ^
    conclusion ^ mark RuleClose ")"

  (* Every character outside the marks is punctuation, a blank or a colour. *)
  fun check_unmarked what body =
    let val rest = strip_ansi body
    in if List.all (fn c => Char.isPunct c orelse Char.isSpace c) (String.explode rest) then ()
       else raise Fail ("TreePrinter: a piece of the text has no mark in " ^ what ^ ": " ^ rest) end

  (* print is a function that prints trees with the dStr functions; the text of the result is the text that it gives *)
  fun capture print : captured =
    let
      val plain = print ()
      val (saved_emit, saved_writer) = (!emit, !PrintOccurrence.writer)
      fun finish () = (restore (); emit := saved_emit; PrintOccurrence.writer := saved_writer; sort := "")
      val result as (body, items) =
        (OccurrenceText.capture (fn put =>
           (emit := SOME put;
            PrintOccurrence.writer := SOME (fn role => fn text =>
              put (case role of PrintOccurrence.Free => if !sort = "" then Occurrence role else Letter (!sort)
                              | _ => Occurrence role, text));
            install (); print ())) before finish ())
        handle e => (finish (); raise e)
      val _ = check_unmarked plain (OccurrenceText.expand items (fn _ => "") body)
      val text = OccurrenceText.expand items #2 body
    in if text = plain then result
       else raise Fail ("TreePrinter: the text differs from the text of the pedestal's printer:\n" ^
                        strip_ansi text ^ "\n" ^ strip_ansi plain) end

  fun plain_name role text = case role of PrintOccurrence.Named _ => text | _ => DisplayName.plain text
  (* a captured text without its marks *)
  fun plain ((body, items) : captured) =
    OccurrenceText.expand items (fn (Occurrence role, text) => plain_name role text
                                  | (Letter _, text) => DisplayName.plain text
                                  | (_, text) => text) body
  (* the plain text of print, with each name of a variable as the reader sees it *)
  fun names_shown print =
    let val (saved_writer, saved_serial) = (!PrintOccurrence.writer, !PrintOccurrence.serial)
        fun back () = (PrintOccurrence.writer := saved_writer; PrintOccurrence.serial := saved_serial)
        val _ = PrintOccurrence.writer := SOME plain_name
    in (print () before back ()) handle e => (back (); raise e) end

  (* the text of print without marks, also inside a capture: a key to compare texts *)
  fun unmarked print =
    let val (saved_emit, saved_writer) = (!emit, !PrintOccurrence.writer)
        fun back () = (emit := saved_emit; PrintOccurrence.writer := saved_writer)
        val _ = (emit := NONE; PrintOccurrence.writer := NONE)
    in (print () before back ()) handle e => (back (); raise e) end

  (* ------------- the closed subtrees of a derivation (#8531) ------------- *)

  (* A subtree that can have a name in a derivation: a context, a formula, a class term, and the last two also as expressions
     of formulas and of class terms. *)
  datatype subtree =
      ContextTree of Ctx.Expression
    | FormulaTree of Truth.Expression | FormulaExpression of Truth.Expression.Expression
    | ClassTree of Class.Expression | ClassExpression of Class.Expression.Expression

  (* the text of names_shown print, with add applied to every closed formula and class term and its text, the inner ones first; the text that add gives
     stands in the text around it. Closed: no variable in it is bound by a binder that stands outside it.
     [WHY] A variable is bound here if its name is the name of a binder around it, also inside a quotation. So a subtree
     may be taken for an open one, but never an open one for a closed one. *)
  fun grouped add print =
    let
      val lowest = ref (NONE : int option)       (* the outermost binder of the variables printed so far *)
      fun least (SOME a, SOME b) = SOME (Int.min (a, b)) | least (a, NONE) = a | least (NONE, b) = b
      fun occurrence role text =
        (case role of PrintOccurrence.Bound id => lowest := least (!lowest, SOME id) | _ => (); plain_name role text)
      (* [WHY] the pedestal's printers do not report the binders t/x and let *)
      fun scoped old dsz e =
        case e of
            ESubst (_, _, v) => PrintOccurrence.binding v (fn _ => old dsz e)
          | ELet (_, _, v) => PrintOccurrence.binding v (fn _ => old dsz e)
          | _ => old dsz e
      fun closed sort tree old dsz e =
        let
          val first = !PrintOccurrence.serial    (* the binders inside e get this number and the next ones *)
          val outside = !lowest
          val _ = lowest := NONE
          val text = scoped old dsz e
          val is_open = case !lowest of SOME id => id < first | NONE => false
        in lowest := least (outside, !lowest); if is_open then text else add (sort, tree e, text) end
      (* a quotation has the name of the formula in it *)
      fun expressions sort tree old dsz e =
        case e of EInject (HQuote _) => old dsz e | _ => closed sort tree old dsz e
      fun change r new = let val old = !r in replace r (new old) end
      val (formula, term) = (DerivationNames.Formula, DerivationNames.Term)
      (* [WHY] the ids of the binders on the other pages come from the same counter; a derivation must not change them *)
      val (saved_writer, saved_serial) = (!PrintOccurrence.writer, !PrintOccurrence.serial)
      fun finish () = (restore (); PrintOccurrence.writer := saved_writer; PrintOccurrence.serial := saved_serial)
      val _ = PrintOccurrence.writer := SOME occurrence
      val _ = change Truth.Expression.dStr_ref (closed formula FormulaTree)
      val _ = change Class.Expression.dStr_ref (closed term ClassTree)
      val _ = change Truth.Expression.Expression.dStr_ref (expressions formula FormulaExpression)
      val _ = change Class.Expression.Expression.dStr_ref (expressions term ClassExpression)
      val _ = change Ctx.Expression.dStr_ref scoped
      val _ = change Theory.Expression.dStr_ref scoped
      val _ = change Stmt.Expression.dStr_ref scoped
      val _ = change Variable.Expression.dStr_ref scoped
      val _ = change Large.Obj.Expression.dStr_ref scoped
      val _ = change Large.Term.Expression.dStr_ref scoped
    in (print () before finish ()) handle e => (finish (); raise e) end

  (* ------------------------------ LaTeX ------------------------------ *)

  fun latex_char c =
    case c of #"[" => "[ " | #"]" => "] " | #"{" => "\\{ " | #"}" => "\\} " | #"|" => " \\mid " | #"_" => "\\_"
            | #"&" => "\\&" | #"%" => "\\%" | #"#" => "\\#" | #"\r" => "" | _ => String.str c
  fun blanks s = let val n = size s val core = trim_spaces s
                     fun first i = if i < n andalso String.sub (s, i) = #" " then first (i + 1) else i
                     val i = first 0
                 in (String.substring (s, 0, i), core, String.extract (s, i + size core, NONE)) end
  (* The LaTeX of one mark: the whole text is looked up in the table of symbols. The notation of a symbol may join a sign and a
     bracket, as in Dom( ; then its parts are looked up. *)
  fun latex_text text =
    let val (before_, core, after) = blanks text
        fun bracket c = Char.contains "[]{}|" c
        fun parts s =
          if s = "" then ""
          else if Char.isAlpha (String.sub (s, 0)) then
            let val (w, rest) = Substring.splitl (fn c => Char.isAlphaNum c orelse c = #"_") (Substring.full s)
                val w = Substring.string w
            in (case sign_of w of SOME (_, _, latex) => latex | NONE => String.translate latex_char w) ^ " " ^
               parts (Substring.string rest) end
          else if bracket (String.sub (s, 0)) then latex_char (String.sub (s, 0)) ^ parts (String.extract (s, 1, NONE))
          else case match_prefix_list s 0 utf8_operators of
                   SOME (n, _, _, _, latex) => latex ^ " " ^ parts (String.extract (s, n, NONE))
                 | NONE => latex_char (String.sub (s, 0)) ^ parts (String.extract (s, 1, NONE))
        val shown = case (if size core = 1 andalso bracket (String.sub (core, 0)) then NONE else sign_of core) of
            SOME (_, _, latex) => latex ^ " "
          | NONE => parts core
    in before_ ^ shown ^ after end

  (* [WHY] phi, psi, ... are the ASCII forms of the formula variables, and the parser reads them so. A variable whose name in the
     tree is this ASCII form is therefore written in LaTeX as the same letter; set as a word it would be a product of letters. *)
  fun formula_letter name =
    let fun is_letter (glyph, ascii) =
          ascii = name andalso (case sign_of glyph of SOME (href, _, _) => href = "symbols/formula-metavariables.html" | NONE => false)
    in case List.find is_letter AnsiiParser.signsInAscii of SOME (glyph, _) => glyph | NONE => name end

  (* the text between the marks, changed by f *)
  fun map_text f s =
    let fun piece s =
          case String.fields (fn c => c = Char.chr 31) s of
              [m, rest] => String.str (Char.chr 30) ^ m ^ String.str (Char.chr 31) ^ f rest
            | _ => raise Fail "TreePrinter.map_text: a mark is not closed"
    in case String.fields (fn c => c = Char.chr 30) s of
           first :: rest => String.concat (f first :: List.map piece rest)
         | [] => "" end

  fun latex ((body, items) : captured) : string =
    let
      (* [WHY] the marks of a rule split the text: each premise and the conclusion is trimmed on its own *)
      val cut = String.str (Char.chr 29)
      fun token (m, text) =
        case m of
            Sign (_, _, "") => latex_text text
          | Sign (_, _, latex) => let val (a, _, b) = blanks text in a ^ latex ^ " " ^ b end
          | RuleOpen => cut ^ "o" | RuleComma => cut ^ "c" | RuleBar => cut ^ "b" | RuleClose => cut ^ "e"
          | NoPremise => ""
          | Occurrence (PrintOccurrence.Named _) => latex_text text
          | _ => DisplayName.latex (latex_text o formula_letter) text
      val shown = OccurrenceText.expand items token (map_text (String.translate latex_char o strip_ansi) body)
      fun segment "" = ""
        | segment s = (case String.sub (s, 0) of #"o" => "\\dfrac{" | #"c" => " \\quad " | #"b" => "}{" | _ => "}") ^
                      trim_spaces (String.extract (s, 1, NONE))
    in case String.fields (fn c => c = Char.chr 29) shown of
           [s] => trim_spaces s
         | first :: rest => trim_spaces first ^ String.concat (List.map segment rest)
         | [] => "" end

  (* --------------------------- HTML, ASCII --------------------------- *)

  fun ascii_sign text =
    let val (before_, core, after) = blanks text
        val ascii = sign_to_ansii core
    in if String.isPrefix " " ascii andalso String.isSuffix " " ascii then ascii else before_ ^ ascii ^ after end
  fun ascii_text (m, text) = case m of Sign _ => ascii_sign text | RuleComma => text | _ => unicode_str_to_ansii text

  val rule_open = htSpanOpenA [htAttr "class" "infer-frac", htAttr "title" "Gentzen horizontal inference rule: premises above the line, conclusion below the line"] ^
                  htSpanOpenA [htAttr "class" "infer-num"]
  val rule_bar = htSpanClose ^ htSpanA [htAttr "class" "infer-bar", htAttr "role" "separator", htAttr "aria-label" "inference line"] "" ^
                 htSpanOpenA [htAttr "class" "infer-den"]
  val rule_close = htSpanClose ^ htSpanClose

  fun rule_part m = case m of RuleOpen => SOME rule_open | RuleBar => SOME rule_bar | RuleClose => SOME rule_close
                            | NoPremise => SOME "&nbsp;" | _ => NONE

  (* The Unicode form. occurrence writes the named symbols and the variables; it is given by the page, which knows the
     addresses. with_ascii: a mark whose ASCII form differs carries it in an attribute, from which js/formula_display.js of
     the site makes the ASCII form with its links; its blanks outside the element are not in the attribute. *)
  fun html with_ascii base_href occurrence ((body, items) : captured) : string =
    let
      fun other shown ascii =
        if with_ascii andalso (ascii <> shown orelse DisplayName.is_new shown) then [htAttr "data-ascii" (html_escape ascii)] else []
      fun link href title other label =
        if href = "" then (if null other then label else htSpanA other label)
        else htAA ([htAttr "href" (resolve_sym_href base_href href), htAttr "class" "sym-link",
                    htAttr "title" (str_replace ">" "&gt;" (str_replace "\"" "&quot;" title))] @ other) label
      fun name text = DisplayName.html {old = html_escape, subscript = htSub} text
      fun token (item as (m, text)) =
        case m of
            Sign (href, title, _) =>
              let val (a, core, b) = blanks text
                  val ascii = ascii_text item
              in a ^ link href title (other core (String.substring (ascii, size a, size ascii - size a - size b))) (html_escape core) ^ b end
          | Letter sort =>
              link (case sign_of text of SOME (href, _, _) => href | NONE => "symbols/variables.html")
                   ("Free " ^ sort ^ " " ^ DisplayName.plain text) (other text (ascii_text item)) (name text)
          | Occurrence role =>
              occurrence role (other text (ascii_text item)) (case role of PrintOccurrence.Named _ => html_escape text | _ => name text)
          | RuleComma => text
          | _ => valOf (rule_part m)
    in OccurrenceText.expand items token (ansi_to_html body) end

  (* the ASCII form: text, without links and colours; a rule keeps its line *)
  fun ascii ((body, items) : captured) : string =
    OccurrenceText.expand items (fn item => case rule_part (#1 item) of SOME part => part | NONE => html_escape (ascii_text item))
      (html_escape (strip_ansi body))

end;
