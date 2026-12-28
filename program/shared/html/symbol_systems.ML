(* [WHY] "Symbol" has several senses (glossary entry "symbol"). Only a symbol of the theory or
   of its logic has defining laws; ':' or a parenthesis is notation, '@' only appears in printed
   formulas with sorts. Each page states its kind and the formal system it belongs to, from this one
   table; the build stops if a page has no row (until 2026-11-28 the system was guessed by
   searching page titles for "MKTD1A"/"MKTD3", in three separate places). *)
datatype symbol_role =
    RoleTheory       (* a predicate, operation or constant of MKTD1A, with defining laws *)
  | RoleLogic        (* a connective, quantifier or type former of the logic *)
  | RoleMeta         (* a reflective symbol: speaks about syntax or derivability *)
  | RoleNotation     (* punctuation or part of a binder; carries no meaning of its own *)
  | RoleSort         (* the name of a sort or type *)
  | RoleSortFamily   (* a family of sorts indexed by a sort (A to A.Expression); not itself a
                        sort, shown as "Typ Schema" *)
  | RoleVariable     (* letters used as variables *)
  | RoleAnnotation   (* printer annotation, only in displayed formulas with sorts *)
  | RoleMetatheory   (* notation of the metatheory (semantic values); in neither language *)
  | RoleOverview     (* a page that surveys several symbols *)

datatype symbol_system = InMKTD1A | InMKTD3 | InBoth | InNeither

val symbol_roles : (string * symbol_role list * symbol_system) list = [
  ("quotation.html", [RoleMeta], InMKTD1A),
  ("antiquotation.html", [RoleMeta], InMKTD1A),
  ("metalevel-brackets.html", [RoleNotation], InMKTD1A),
  ("enc.html", [RoleMeta], InMKTD1A),
  ("emb.html", [RoleMeta], InMKTD1A),
  ("mu-interpretation.html", [RoleMetatheory], InNeither),
  ("eval.html", [RoleMeta], InMKTD1A),
  ("class-type.html", [RoleSort], InBoth),
  ("type-sort.html", [RoleSort], InBoth),
  ("fm-sort.html", [RoleSort], InMKTD1A),
  ("stmt-sort.html", [RoleSort], InMKTD1A),
  ("ctx-sort.html", [RoleSort], InMKTD1A),
  ("theory-sort.html", [RoleSort], InMKTD1A),
  ("prf-sort.html", [RoleSort], InMKTD1A),
  ("implicit-substitution.html", [RoleMeta], InMKTD1A),
  ("explicit-substitution.html", [RoleLogic], InMKTD1A),
  ("where-let.html", [RoleNotation], InMKTD1A),
  ("binders.html", [RoleOverview], InBoth),
  ("conditionals-if-dep.html", [RoleTheory], InBoth),
  ("formula-metavariables.html", [RoleVariable], InMKTD1A),
  ("mktd3-application.html", [RoleLogic], InMKTD3),
  ("stored-type-brackets.html", [RoleAnnotation], InMKTD1A),
  ("variables.html", [RoleVariable, RoleOverview], InBoth),
  ("class-comprehension.html", [RoleTheory], InMKTD1A),
  ("impl-conn.html", [RoleLogic], InMKTD1A),
  ("func-arrow.html", [RoleLogic], InMKTD3),
  ("iff-conn.html", [RoleLogic], InMKTD1A),
  ("type-iff.html", [RoleLogic], InMKTD3),
  ("prod-type.html", [RoleLogic], InMKTD3),
  ("and-conn.html", [RoleLogic], InMKTD1A),
  ("or-conn.html", [RoleLogic], InMKTD1A),
  ("neg-conn.html", [RoleLogic], InMKTD1A),
  ("top-const.html", [RoleLogic], InMKTD1A),
  ("bot-const.html", [RoleLogic], InMKTD1A),
  ("True.html", [RoleLogic], InMKTD3),
  ("False.html", [RoleLogic], InMKTD3),
  ("unit-type.html", [RoleLogic], InMKTD3),
  ("void-type.html", [RoleLogic], InMKTD3),
  ("bool-true.html", [RoleMetatheory], InNeither),
  ("bool-false.html", [RoleMetatheory], InNeither),
  ("forall-binder.html", [RoleLogic], InMKTD1A),
  ("exists-binder.html", [RoleLogic], InMKTD1A),
  ("uniq-binder.html", [RoleLogic], InMKTD1A),
  ("exists-uniq-binder.html", [RoleLogic], InMKTD1A),
  ("iota-binder.html", [RoleLogic], InMKTD1A),
  ("eps-binder.html", [RoleLogic], InMKTD1A),
  ("eps-class-binder.html", [RoleLogic], InMKTD1A),
  ("lambda-binder.html", [RoleLogic], InMKTD3),
  ("sigma-binder.html", [RoleTheory, RoleLogic], InBoth),
  ("pi-binder.html", [RoleTheory, RoleLogic], InBoth),
  ("in-pred.html", [RoleTheory], InBoth),
  ("notin-pred.html", [RoleTheory], InMKTD1A),
  ("eq-pred.html", [RoleTheory], InBoth),
  ("neq-pred.html", [RoleTheory], InMKTD1A),
  ("sub-pred.html", [RoleTheory], InBoth),
  ("set-pred.html", [RoleTheory], InBoth),
  ("proper-pred.html", [RoleTheory], InBoth),
  ("emptyset-const.html", [RoleTheory], InBoth),
  ("universal-class-const.html", [RoleTheory], InBoth),
  ("power-op.html", [RoleTheory], InBoth),
  ("trans-pred.html", [RoleTheory], InBoth),
  ("ord-pred.html", [RoleTheory], InBoth),
  ("on-const.html", [RoleTheory], InBoth),
  ("bigunion-op.html", [RoleTheory], InBoth),
  ("biginter-op.html", [RoleTheory], InBoth),
  ("binunion-op.html", [RoleTheory], InBoth),
  ("bininter-op.html", [RoleTheory], InBoth),
  ("dom-op.html", [RoleTheory], InBoth),
  ("set-valued-domain-op.html", [RoleTheory], InMKTD1A),
  ("set-valued-range-op.html", [RoleTheory], InMKTD1A),
  ("valof-op.html", [RoleTheory], InBoth),
  ("image-op.html", [RoleTheory], InBoth),
  ("singleton-op.html", [RoleTheory], InBoth),
  ("singleton-pred.html", [RoleTheory], InMKTD1A),
  ("upair-op.html", [RoleTheory], InBoth),
  ("opair-op.html", [RoleTheory], InBoth),
  ("set-valued-pred.html", [RoleTheory], InMKTD1A),
  ("concentrated-pred.html", [RoleTheory], InMKTD1A),
  ("flat-pred.html", [RoleTheory], InMKTD1A),
  ("family-pred.html", [RoleTheory], InMKTD1A),
  ("class-func-pred.html", [RoleTheory], InMKTD1A),
  ("injective-pred.html", [RoleTheory], InMKTD1A),
  ("class-injection-pred.html", [RoleTheory], InMKTD1A),
  ("func-pred.html", [RoleTheory], InBoth),
  ("semi-singleton-pred.html", [RoleTheory], InMKTD1A),
  ("sss-pred.html", [RoleTheory], InMKTD1A),
  ("card-leq-pred.html", [RoleTheory], InMKTD1A),
  ("card-lt-pred.html", [RoleTheory], InMKTD1A),
  ("card-op.html", [RoleTheory], InBoth),
  ("card-pred.html", [RoleTheory], InBoth),
  ("hereditary-pred.html", [RoleTheory], InMKTD1A),
  ("powerful-pred.html", [RoleTheory], InMKTD1A),
  ("pairful-pred.html", [RoleTheory], InMKTD1A),
  ("tight-pred.html", [RoleTheory], InMKTD1A),
  ("class-preuniverse-pred.html", [RoleTheory], InBoth),
  ("class-universe-pred.html", [RoleTheory], InBoth),
  ("universe-pred.html", [RoleTheory], InBoth),
  ("mark-op.html", [RoleTheory], InMKTD1A),
  ("pr1-op.html", [RoleTheory], InBoth),
  ("pr2-op.html", [RoleTheory], InBoth),
  ("arrow-op.html", [RoleTheory], InMKTD1A),
  ("w-closed-pred.html", [RoleTheory], InMKTD1A),
  ("m-type-op.html", [RoleTheory], InMKTD1A),
  ("w-type-op.html", [RoleTheory], InMKTD1A),
  ("ind-pred.html", [RoleTheory], InBoth),
  ("omega-const.html", [RoleTheory], InBoth),
  ("class-if-then-else.html", [RoleTheory], InMKTD1A),
  ("simple-if.html", [RoleTheory], InMKTD1A),
  ("let-binder.html", [RoleLogic], InBoth),
  ("fst-op.html", [RoleLogic], InMKTD3),
  ("snd-op.html", [RoleLogic], InMKTD3),
  ("turnstile-derivability.html", [RoleMeta], InMKTD1A),
  ("fv-op.html", [RoleMeta], InMKTD1A),
  ("ifv-pred.html", [RoleMeta], InMKTD1A),
  ("ffi-pred.html", [RoleMeta], InMKTD1A),
  ("nfv-pred.html", [RoleMeta], InMKTD1A),
  ("fresh-pred.html", [RoleMeta], InMKTD1A),
  ("variable-sort.html", [RoleSort], InMKTD1A),
  ("expression-sort.html", [RoleSortFamily], InMKTD1A),
  ("name-sort.html", [RoleSort], InMKTD1A),
  ("bool-sort.html", [RoleMetatheory], InNeither),
  ("prop-sort.html", [RoleSort], InMKTD3),
  ("lcewip-sort.html", [RoleSort], InMKTD1A),
  ("empty-list-const.html", [RoleMeta], InMKTD1A),
  ("model-const.html", [RoleMetatheory], InNeither),
  ("nat-model-pred.html", [RoleTheory], InMKTD1A),
  ("numeral-0.html", [RoleTheory], InMKTD1A),
  ("numeral-1.html", [RoleTheory], InMKTD1A),
  ("numeral-2.html", [RoleTheory], InMKTD1A),
  ("numeral-3.html", [RoleTheory], InMKTD1A),
  ("theory-tau.html", [RoleMeta], InMKTD1A),
  ("theory-fau.html", [RoleMeta], InMKTD1A),
  ("ordered-pair.html", [RoleTheory], InBoth),
  ("definitional-eq.html", [RoleMetatheory], InNeither),
  ("limit-ord-pred.html", [RoleTheory], InMKTD1A),
  ("indexed-union-closed-pred.html", [RoleTheory], InMKTD1A),
  ("v-stage-laws-pred.html", [RoleTheory], InMKTD1A),
  ("v-stage-graph-const.html", [RoleTheory], InMKTD1A),
  ("set-rank-laws-pred.html", [RoleTheory], InMKTD1A),
  ("set-rank-graph-const.html", [RoleTheory], InMKTD1A),
  ("restrict-op.html", [RoleTheory], InBoth),
  ("transfinite-approx-pred.html", [RoleTheory], InMKTD1A),
  ("transfinite-rec-op.html", [RoleTheory], InMKTD1A),
  ("von-neumann-step-g-op.html", [RoleTheory], InBoth),
  ("subst-var-op.html", [RoleTheory], InBoth)
];

fun symbol_role_info (slug: string) : symbol_role list * symbol_system =
  case List.find (fn (s, _, _) => s = slug) symbol_roles of
      SOME (_, r, sy) => (r, sy)
    | NONE => raise Fail ("symbol_pages.ML: no row in symbol_roles for " ^ slug);

fun theory_slug InMKTD1A slug = "mktd1-" ^ slug
  | theory_slug InMKTD3 slug = "mktd3-" ^ slug
  | theory_slug _ _ = raise Fail "Expected a single theory";

(* Preserve the directory, fragment and the spelling of non-symbol URLs. *)
fun scoped_symbol_links system within_symbols page =
  let
    fun target url =
      let val (path, suffix) = Substring.splitl (fn c => c <> #"#") url
          val {dir,file} = OS.Path.splitDirFile (Substring.string path)
      in if (dir = "" andalso within_symbols orelse dir = "symbols" orelse dir = "../symbols")
            andalso List.exists (fn (slug,_,sys) => sys = InBoth andalso slug = file) symbol_roles
         then OS.Path.joinDirFile {dir=dir,file=theory_slug system file} ^ Substring.string suffix
         else Substring.string url end
    fun scan rest acc =
      let val (beforeLink, link) = Substring.position "href" rest
          fun readUrl n stop =
            let val (url, tail) = Substring.splitl (fn c => c <> stop) (Substring.triml n link)
            in scan tail (target url :: Substring.string (Substring.slice(link,0,SOME n)) ::
                          Substring.string beforeLink :: acc) end
      in if Substring.isEmpty link then String.concat (rev (Substring.string beforeLink :: acc))
         else if Substring.isPrefix "href=\"" link then readUrl 6 #"\""
         else scan (Substring.triml 4 link) ("href" :: Substring.string beforeLink :: acc)
      end
  in scan (Substring.full page) [] end;

fun theory_html system within_symbols page =
  let val label = case system of InMKTD1A => nameMKTD1A | InMKTD3 => nameMKTD3
                    | _ => raise Fail "Expected a single theory"
      val (head,body) = Substring.position "<body" (Substring.full page)
  in if Substring.isEmpty body then page else
     Substring.string head ^ Substring.string (Substring.slice (body, 0, SOME 5)) ^ " data-theory=\"" ^ label ^ "\"" ^
     scoped_symbol_links system within_symbols (Substring.string (Substring.triml 5 body))
  end;
