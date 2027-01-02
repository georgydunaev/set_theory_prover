(* mktd3/site/formula_signs.ML

   A term of MKTD3 or MKTD2 as a formula: a list of signs. A sign has its Unicode form, its ASCII form and its meaning; the
   text, the page and the data of a formula are all written from this one list.

   [WHY] (operator, 2026-12-27: a wrong link or colour is to be impossible, not searched for afterwards.) Two printers wrote
   the same term as two strings, and a scanner guessed from the letters what each sign was. It took {f(a, b)} for an unordered
   pair because of the comma, the W of a W-type for a variable, and the brackets of a pair for quotation marks. Here the case
   that prints a sign says what it is. *)

structure FormulaSigns =
struct
  open DependentSyntax

  (* Declared and Bound: a variable at its binder and where it is used, by the number of the binder *)
  datatype meaning = Plain | Page of string | Declared of int | Bound of int
  type sign = {unicode : string, ascii : string, meaning : meaning, title : string}
  datatype formula = Sign of sign | Group of formula list

  fun plain s = Sign {unicode = s, ascii = s, meaning = Plain, title = ""}
  (* a variable. Its ASCII form is the name of the source file; page and plain compute what is shown of a name like \Gamma_{12}
     from it (shared/libs/display_name.ML) *)
  fun variable meaning x = Sign {unicode = DisplayName.plain x, ascii = x, meaning = meaning, title = ""}
  fun text notation formula =
    let fun add (Sign s, out) = notation s :: out
          | add (Group fs, out) = List.foldl add out fs
    in String.concat (List.rev (add (formula, []))) end
  val unicode = text #unicode
  val ascii = text #ascii

  (* a sign of the language itself; page: the page of the MKTD3 symbols that explains it *)
  fun language page title (u, a) = Sign {unicode = u, ascii = a, meaning = Page ("symbols/" ^ page ^ ".html"), title = title}
  fun word page title w = language page title (w, w)
  (* a constant: its page is that of its declaration *)
  fun constant_sign name title (u, a) =
    Sign {unicode = u, ascii = a, title = title,
          meaning = case References.lookup name of SOME d => Page (References.declarationHref d) | NONE => Plain}
  fun constant name spelling = constant_sign name "" (spelling, spelling)

  (* [WHY] functions, not values: the address of an axiom depends on the system whose pages are being written *)
  val arrow = language "func-arrow" "function type" (g_rightwards_arrow, "->")
  val iff = language "type-iff" "equivalence of types" (#unicode (#iffTy v2TypeSymbols), #ascii (#iffTy v2TypeSymbols))
  val times = language "prod-type" "product type" (g_multiplication_sign, "*")
  val product = language "pi-binder" "dependent product" (g_greek_cap_pi, "Pi")
  val for_all = language "pi-binder" "for all: a dependent product" (g_for_all, "forall")
  val there_exists = Sign {unicode = g_there_exists, ascii = "exists", meaning = Page (References.symbolPage "exists-binder"), title = "there exists"}
  val sum = language "sigma-binder" "dependent sum" (g_greek_cap_sigma, "Sigma")
  val pair_open = language "sigma-binder" "a pair, an element of a dependent sum" (g_math_left_angle_bracket, "<")
  val pair_close = language "sigma-binder" "a pair, an element of a dependent sum" (g_math_right_angle_bracket, ">")
  val lambda = language "lambda-binder" "function" (g_greek_small_lamda, "fun ")
  val equal = word "eq-pred" "equality" "="
  val identical = language "definitional-eq" "equal by computation" (g_identical_to, "===")
  val application = word "mktd3-application" ""
  fun element_of (u, a) = constant_sign "In" "is an element of" (u, a)

  (* the number of parameters of each abbreviation and defined symbol: applied to all, it is printed c(a, b, d) *)
  val symbol_arities =
    let
      fun arity (Pi (_, _, b)) = 1 + arity b
        | arity _ = 0
    in
      List.mapPartial (fn (_, PedestalTermReader.SourceAbbrev { name, params, ... }) => SOME (name, List.length params) | _ => NONE)
        (PedestalTermReader.sourceEntries TheorySource.library) @
      List.map (fn d => (DependentEval.definitionHead d, arity (DependentTypeChecker.definitionType d))) (DependentEval.definitionTable ())
    end
  (* the name and the arguments of a term that applies a symbol of three or more parameters to all of them *)
  fun full_application t =
    let
      fun spine (App (f, x)) args = spine f (x :: args)
        | spine (Const c) args =
            if List.length args >= 3 andalso List.exists (fn (n, k) => n = c andalso k = List.length args) symbol_arities
            then SOME (c, args) else NONE
        | spine _ _ = NONE
    in spine t [] end

  (* constants that are printed c(a) under another name than their own: the Unicode and the ASCII form *)
  fun spelling "Power" = (g_math_script_cap_p, "Power")
    | spelling "Union" = (g_n_ary_union, "Union")
    | spelling "Inter" = (g_n_ary_intersection, "Inter")
    | spelling "DunaevPr1" = ("pr1", "pr1")
    | spelling "DunaevPr2" = ("pr2", "pr2")
    | spelling "Mark" = ("mark", "mark")
    | spelling "EmptySet" = (g_empty_set, "EmptySet")
    | spelling "omega" = (g_greek_small_omega, "omega")
    | spelling "False" = (g_math_double_struck_digit_zero, "False")
    | spelling "True" = (g_math_double_struck_digit_one, "True")
    | spelling c = (c, c)
  (* constants that stand between their two arguments *)
  fun infix_sign "Subclass" = SOME ("is a subclass of", (g_subset_of_or_equal_to, "c="))
    | infix_sign "BinUnion" = SOME ("union", (g_union, "u+"))
    | infix_sign "BinInter" = SOME ("intersection", (g_intersection, "n*"))
    | infix_sign "CardLessEq" = SOME ("has at most as many elements as", (g_precedes_or_equal_to, "<="))
    | infix_sign "CardLess" = SOME ("has fewer elements than", (g_precedes, "<"))
    | infix_sign "SameSize" = SOME ("has the same size as", (g_almost_equal_to, "~~"))
    | infix_sign "In" = SOME ("is an element of", (g_element_of, "in"))
    | infix_sign _ = NONE

  (* bound: the variables in scope, the innermost first, with the number of the binder and the sort *)
  type scope = (string * int * Term) list
  val binders = ref 0

  fun is_quantified (Pi (x, _, _)) = (x <> "_")
    | is_quantified (Sigma (x, _, _)) = (x <> "_")
    | is_quantified _ = false
  fun occurs x t = List.exists (fn v => v = x) (DependentEval.freeVars t)

  fun formula_in (scope : scope) (t : Term) : formula =
    let
      val sub = formula_in scope
      fun commas ts = List.concat (List.tabulate (length ts, fn i => (if i = 0 then [] else [plain ", "]) @ [sub (List.nth (ts, i))]))
      fun call head ts = Group ([head, plain "("] @ commas ts @ [plain ")"])
      fun applied c ts = Group ([constant_sign c "" (spelling c), application "("] @ commas ts @ [application ")"])
      fun quantified t = if is_quantified t then Group [plain "(", sub t, plain ")"] else sub t
      fun between a sign b = Group [plain "(", a, plain " ", sign, plain " ", b, plain ")"]
      (* opening, the variable x of the sort, closing, and the body, in which x is bound *)
      fun binder opening (x, sort) closing body =
        let val n = !binders before binders := !binders + 1
        in Group ([opening, variable (Declared n) x] @ closing @ [formula_in ((x, n, sort) :: scope) body]) end
    in
      case t of
          Universe i => plain (largeTypeWord ^ "_" ^ IntInf.toString i)
        | SmallUniverse i => plain (smallTypeWord ^ "_" ^ IntInf.toString i)
        | TProp => word "prop-sort" "the type of the propositions" "Prop"
        | TSet => constant setSortWord setSortWord
        | TClass => word "class-type" "the type of the classes" "Class"
        | TNat => constant "Nat" "Nat"
        | Var x => (case List.find (fn (y, _, _) => y = x) scope of
                        SOME (_, n, _) => variable (Bound n) x
                      | NONE => variable Plain x)
        | Const c => constant_sign c "" (spelling c)
        | NatLit n => constant "Nat" (IntInf.toString n)
        | Succ n => call (constant "Nat" "succ") [n]
        | NatRec (p, b, s, n) => call (constant "Nat" "nat_rec") [p, b, s, n]
        | App (App (Const "Iff", a), b) => between (quantified a) iff (quantified b)
        | App (App (Const "Or", a), b) =>
            between (quantified a) (constant_sign "Or" "or" (#unicode (#disj v1FormulaSymbols), #ascii (#disj v1FormulaSymbols))) (quantified b)
        | Id (_, x, y) => between (sub x) equal (sub y)
        | Pi ("_", a, b) => between (quantified a) arrow (sub b)
        | Pi (x, a, b) => product_formula scope (x, a, b) binder
        | Sigma ("_", a, b) => between (quantified a) times (quantified b)
        | Sigma (x, a, b) => binder (Group [sum, plain "("]) (x, a) [plain ":", sub a, plain "), "] b
        | Lam (x, a, body) => Group [binder (Group [plain "(", lambda, plain "("]) (x, a) [plain ":", sub a, plain "). "] body, plain ")"]
        | Let (x, ty, e, body) =>
            binder (Group [word "let-binder" "definition inside a term" "let", plain " "]) (x, ty)
              [plain ":", sub ty, plain " ", equal, plain " ", sub e, plain " ", word "let-binder" "definition inside a term" "in", plain " "] body
        | Pair (a, b) => Group [pair_open, sub a, plain ", ", sub b, pair_close]
        | Fst e => call (word "fst-op" "first part of a pair" "fst") [e]
        | Snd e => call (word "snd-op" "second part of a pair" "snd") [e]
        | Refl x => call (word "eq-pred" "the proof that x equals x" "refl") [x]
        | Transport (a, p, x, y, e, px) => call (word "eq-pred" "replaces equal by equal" "transport") [a, p, x, y, e, px]
        | TSum (a, b) => call (plain "Sum") [a, b]
        | InL (a, b, x) => call (plain "inl") [a, b, x]
        | InR (a, b, x) => call (plain "inr") [a, b, x]
        | SumRec (a, b, p, l, r, v) => call (plain "sum_rec") [a, b, p, l, r, v]
        | TW (a, b) => call (plain "W") [a, b]
        | Sup (a, b, x, s) => call (plain "sup") [a, b, x, s]
        | WRec (a, b, p, e, t) => call (plain "wrec") [a, b, p, e, t]
        | TTree a => call (plain "Tree") [a]
        | Leaf (a, x) => call (plain "leaf") [a, x]
        | Branch (a, l, r) => call (plain "branch") [a, l, r]
        | TreeRec (a, p, l, b, t) => call (plain "tree_rec") [a, p, l, b, t]
        | TList a => call (plain "List") [a]
        | Nil a => call (plain "nil") [a]
        | Cons (a, h, t) => call (plain "cons") [a, h, t]
        | ListRec (a, p, b, s, t) => call (plain "list_rec") [a, p, b, s, t]
        | App (Const "Singleton", x) => let val brace = constant_sign "Singleton" "the set with one element" o (fn s => (s, s))
                                        in Group [brace "{", sub x, brace "}"] end
        | App (App (Const "UPair", a), b) => let val brace = constant_sign "UPair" "unordered pair" o (fn s => (s, s))
                                             in Group [brace "{", sub a, plain ", ", sub b, brace "}"] end
        | App (App (Const "pr", s), l) => Group [applied "pr" [s], application "(", sub l, application ")"]
        | App (App (App (Const "ClassMap", f), a), b) =>
            let val sign = constant_sign "ClassMap" "is a function from one class to another"
            in Group [plain "(", sub f, plain " ", sign (":", ":"), plain " ", sub a, plain " ", sign (g_rightwards_arrow, "->"), plain " ", sub b, plain ")"] end
        | App (App (Const c, a), b) =>
            (case infix_sign c of
                 SOME (title, forms) => between (sub a) (constant_sign c title forms) (sub b)
               | NONE => applied c [a, b])
        | App (Const c, x) => applied c [x]
        | App (f, x) =>
            (case full_application t of
                 SOME (c, args) => applied c args
               | NONE => Group [application "(", sub f, plain " ", sub x, application ")"])
    end

  (* Recognise the actual impredicative existential, including its freshness
     conditions. A strong Sigma over Class is a data type and stays a Sigma. *)
  and product_formula scope (x, sort, body) binder =
    let
      val sub = formula_in scope
      fun bind sign (var, ty) after b = binder (Group [sign, plain "("]) (var, ty) after b
      fun guarded var (App (App (Const "In", Var u), domain)) = if u = var andalso not (occurs var domain) then SOME domain else NONE
        | guarded _ _ = NONE
      fun bounded sign var domain b =
        Group [bind sign (var, TClass) [element_of (g_element_of, " in "), sub domain, plain ")("] b, plain ")"]
      fun typed sign (var, ty) b = Group [bind sign (var, ty) [plain ":", sub ty, plain ")("] b, plain ")"]
      fun standard () = bind product (x, sort) [plain ":", sub sort, plain "), "] body
      fun existential y ty predicate =
        case (ty, predicate) of
          (TClass, Sigma ("_", guard, b)) =>
            (case guarded y guard of SOME domain => bounded there_exists y domain b
                                   | NONE => typed there_exists (y, ty) predicate)
        | _ => typed there_exists (y, ty) predicate
      val context = (x, TClass) :: List.map (fn (y, _, s) => (y, s)) scope @ VerifiedTheorems.globalTheoremContext
    in case (sort, body) of
        (TProp, Pi ("_", Pi (y, ty, Pi ("_", predicate, Var c)), Var d)) =>
          if x = c andalso x = d andalso x <> y andalso not (occurs x ty) andalso not (occurs x predicate)
          then existential y ty predicate else standard ()
      | (TClass, Pi ("_", guard, b)) =>
          (case guarded x guard of
               SOME domain =>
                 if (DependentTypeChecker.sortOf context b = TProp handle DependentTypeChecker.TypeError _ => false)
                 then bounded for_all x domain b else standard ()
             | NONE => standard ())
      | _ => standard ()
    end

  val formula = formula_in []

  fun page with_ascii f =
    let
      fun id n = "term-binding-" ^ Int.toString n
      fun show {unicode, ascii, meaning, title} =
        let
          (* only a variable has an ASCII form that is_new accepts *)
          val shown = if DisplayName.is_new ascii then DisplayName.html {old = html_escape, subscript = htSub} ascii else html_escape unicode
          val other = if with_ascii andalso ascii <> unicode then [htAttr "data-ascii" (html_escape ascii)] else []
          fun link address = htAA ([htAttr "href" address, htAttr "class" "sym-link"] @ (if title = "" then [] else [htAttr "title" title]) @ other) shown
        in
          case meaning of
              Plain => if null other then shown else htSpanA other shown
            | Page address => link address
            | Bound n => link ("#" ^ id n)
            | Declared n => htSpanA (htAttr "id" (id n) :: other) shown
        end
    in text show f end
  (* the Unicode form with its links *)
  val html = page false
  (* Both forms for one page. The ASCII form is written as text; js/formula_display.js of the site gives it the links of the
     Unicode form, whose elements carry their ASCII forms. So the links stand on the page once. *)
  val pairs = ref 0
  fun both_forms f =
    let val id = "signs-" ^ Int.toString (!pairs) before pairs := !pairs + 1
    in {unicode = htSpanA [htAttr "id" id] (page true f), ascii = htSpanA [htAttr "data-signs" id] (html_escape (ascii f))} end
end;

val term_to_unicode = FormulaSigns.unicode o FormulaSigns.formula;
