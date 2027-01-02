(* program/zfct/site/zfct_notation.ML: how a formula of ZFCT (program/obt/zfct.obt) is written, in Unicode with links and in the ASCII
   signs of NOTATION.txt. Used by the pages of ZFCT (ZFCT_html_generator.ML) and by the outline of the library on the constructible sets
   (obt/site/library_rows.ML). Loaded after html_common.ML, obt_type_checker.ML and type_theory_pages.ML. *)

structure ZFCTNotation =
struct
  open ObtTypeChecker MinimalSystemPages

  (* ---- formulas as text (Unicode for pages, ASCII of NOTATION.txt for ZFCT.zfct) ---- *)

  type signs = {bot : string, impl : string, and_ : string, or_ : string, iff : string,
                neg : string, neq : string option, notin : string option, in_ : string, sub : string, forall : string, exists : string,
                derives : string}
  val unicode_signs : signs =
    {bot = s_bot, impl = s_impl, and_ = s_and, or_ = s_or, iff = s_iff, neg = s_neg, neq = SOME s_neq, notin = SOME g_not_an_element_of,
     in_ = s_in, sub = s_sub, forall = g_for_all, exists = s_exis, derives = s_derives}
  val ascii_signs : signs =
    {bot = "Bot", impl = "-->", and_ = "/\\", or_ = "\\/", iff = "<-->", neg = "~", neq = NONE, notin = NONE,
     in_ = "in", sub = "c=", forall = "forall ", exists = "exists ", derives = "|-"}

  structure M = MarkedSigns

  fun commas xs = String.concatWith ", " xs
  (* On the pages a sign carries its ASCII form and leads to the entry of its symbol, and a variable to its declaration (marked_signs.ML);
     in ZFCT.zfct both are plain text. scope: see MarkedSigns. *)
  fun marked (sg : signs) = #bot sg = #bot unicode_signs
  fun clean x = hd (String.fields (fn c => c = #"%") x)
  fun sign_with sg (field : signs -> string) entry title =
    if marked sg then M.sign {unicode = String.concat (String.tokens Char.isSpace (field sg)), ascii = field ascii_signs, meaning = M.Entry entry, title = title}
    else field sg
  fun bind_in sg (scope : M.scope) x = if marked sg then M.bind scope x else (clean x, scope)
  fun use_in sg (scope : M.scope) x = if marked sg then M.use_of scope x else clean x
  fun judgement title (unicode, ascii) = M.sign {unicode = String.concat (String.tokens Char.isSpace unicode), ascii = ascii,
                                                 meaning = M.Page "glossary/math.html#judgement", title = title}

  (* a formula or a proof, without outer parentheses *)
  fun shown_term_with (sg : signs) (scope : M.scope) t =
    let
      val show = shown_term_with sg scope
      fun word f w = if marked sg then M.sign {unicode = w, ascii = w, meaning = M.Entry f, title = ""} else w
      val sign = sign_with sg
      fun application f shown_f args = if List.null args then shown_f else shown_f ^ word f "(" ^ commas args ^ word f ")"
      fun premise m args = use_in sg scope m ^ (if List.null args then "" else "(" ^ commas (List.map show args) ^ ")")
      fun binary sign a b = part a ^ " " ^ sign ^ " " ^ part b
      (* a relation inside a connective stands in parentheses, as in the outlines of MKTD1A, MKTD2 and MKTD3 (operator, 2026-12-26) *)
      and connected sign a b = operand a ^ " " ^ sign ^ " " ^ operand b
      and operand a = if relation a then "(" ^ show a ^ ")" else part a
      and relation (Sym ("Not", [([], Sym ("Eq", _))])) = Option.isSome (#neq sg)
        | relation (Sym ("Not", [([], Sym ("In", _))])) = Option.isSome (#notin sg)
        | relation (Sym (f, _)) = List.exists (fn g => g = f) ["In", "Eq", "Subset"]
        | relation _ = false
      and connective (Sym (f, _)) = List.exists (fn g => g = f) ["Implies", "And", "Or", "Iff"]
        | connective _ = false
      and quantified (Sym (f, _)) = List.exists (fn g => g = f) ["All", "Ex", "AllIn", "ExIn"]
        | quantified _ = false
      (* inside a connective, and behind a quantifier *)
      and part a = if connective a orelse quantified a then "(" ^ show a ^ ")" else show a
      and body scope a = let val s = shown_term_with sg scope a in if connective a then "(" ^ s ^ ")" else s end
      (* between: what stands between the variable and the body *)
      and binder opening x between a = let val (shown, inner) = bind_in sg scope x in opening ^ shown ^ between ^ ". " ^ body inner a end
      (* (x. (P x)) is shown P, as the file may write it *)
      fun argument (xs as _ :: _, a as Meta (m, ys)) = if ys = List.map Var xs then use_in sg scope m else under scope (xs, a)
        | argument (xs, a) = under scope (xs, a)
      and under scope ([], a) = shown_term_with sg scope a
        | under scope (x :: xs, a) = let val (shown, inner) = bind_in sg scope x in shown ^ ". " ^ under inner (xs, a) end
      (* a relation that is negated: one sign on the pages *)
      fun negated a (field : signs -> string option) ascii entry title b c =
        case field sg of
            SOME u => binary (M.sign {unicode = String.concat (String.tokens Char.isSpace u), ascii = ascii, meaning = M.Entry entry, title = title}) b c
          | NONE => sign #neg "Not" "not" ^ "(" ^ show a ^ ")"
    in
        case t of
            Var x => use_in sg scope x
          | Meta (m, args) => premise m args
          | Par (m, args) => premise m args
          | Sym ("False", []) => sign #bot "False" "falsity"
          | Sym ("Implies", [([], a), ([], b)]) => connected (sign #impl "Implies" "implies") a b
          | Sym ("And", [([], a), ([], b)]) => connected (sign #and_ "And" "and") a b
          | Sym ("Or", [([], a), ([], b)]) => connected (sign #or_ "Or" "or") a b
          | Sym ("Iff", [([], a), ([], b)]) => connected (sign #iff "Iff" "if and only if") a b
          | Sym ("Not", [([], a as Sym ("Eq", [([], b), ([], c)]))]) => negated a #neq "/=" "Eq" "is not equal to" b c
          | Sym ("Not", [([], a as Sym ("In", [([], b), ([], c)]))]) => negated a #notin "notin" "In" "is not an element of" b c
          | Sym ("Not", [([], a)]) => sign #neg "Not" "not" ^ (if relation a then "(" ^ show a ^ ")" else part a)
          | Sym ("In", [([], a), ([], b)]) => binary (sign #in_ "In" "is an element of") a b
          | Sym ("Eq", [([], a), ([], b)]) => binary (word "Eq" "=") a b
          | Sym ("Subset", [([], a), ([], b)]) => binary (sign #sub "Subset" "is a subset of") a b
          | Sym ("All", [([x], a)]) => binder (sign #forall "All" "for all") x "" a
          | Sym ("Ex", [([x], a)]) => binder (sign #exists "Ex" "there exists") x "" a
          | Sym ("AllIn", [([], b), ([x], a)]) => binder (sign #forall "AllIn" "for all elements") x (" " ^ sign #in_ "AllIn" "is an element of" ^ " " ^ part b) a
          | Sym ("ExIn", [([], b), ([x], a)]) => binder (sign #exists "ExIn" "there exists an element") x (" " ^ sign #in_ "ExIn" "is an element of" ^ " " ^ part b) a
          | Sym (f, args) => application f (word f f) (List.map argument args)
    end

  val shown_term = shown_term_with unicode_signs []
  val ascii_term = shown_term_with ascii_signs []

  fun typing_with sg scope t a =
    if marked sg then
      t ^ " " ^ judgement "has the type" (":", ":") ^ " " ^
      (case a of Sym ("type", []) => judgement "is a type" ("type", "type") | _ => shown_term_with sg scope a)
    else t ^ " : " ^ shown_term_with sg scope a
  (* things that are declared one after the other, each in the scope of those before it *)
  fun declared one scope items =
    let val (shown, scope) = List.foldl (fn (item, (shown, scope)) => let val (s, scope) = one scope item in (s :: shown, scope) end) ([], scope) items
    in (commas (List.rev shown), scope) end
  fun premise_with sg scope ({ name, params, ty } : Premise) =
    let
      fun param scope (x, a) = let val (shown, inner) = bind_in sg scope x in (typing_with sg scope shown a, inner) end
      val (shown_params, inner) = declared param scope params
      val (shown, after) = bind_in sg scope name
    in (typing_with sg inner (if List.null params then shown else shown ^ "(" ^ shown_params ^ ")") ty, after) end
  fun rule_text ({ premises, subject, ty, ... } : Rule) =
    let val (shown, scope) = declared (premise_with unicode_signs) [] premises in
      (if List.null premises then "" else shown ^ " " ^ judgement "follows from the premises before it" (s_derives, "|-") ^ " ") ^
      typing_with unicode_signs scope (shown_term_with unicode_signs scope subject) ty
    end

  (* As on the pages: an abbreviation with its parameters, and what it stands for. *)
  fun definition (name, premises : Premise list, body) =
    shown_term (Sym (name, List.map (fn { name = p, params, ... } : Premise => (List.map #1 params, Meta (p, List.map (Var o #1) params))) premises)) ^
    " := " ^ shown_term body
  val notation : TypeTheoryPages.notation =
    {term = shown_term_with unicode_signs, operand = shown_term_with unicode_signs, definition = definition}
end;
