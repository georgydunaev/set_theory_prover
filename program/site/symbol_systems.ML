(* [WHY] "Symbol" has several senses (glossary entry "symbol"). Only a symbol of the theory or
   of its logic has defining laws; ':' or a parenthesis is notation, '@' only appears in printed
   schemata of types. Each page states its kind and the formal system it belongs to, from this one
   table; the build stops if a page has no row (until 2026-11-28 the system was guessed by
   searching page titles for "MKTD1"/"MKTD3", in three separate places). *)
datatype symbol_role =
    RoleTheory       (* a predicate, operation or constant of MKTD1, with defining laws *)
  | RoleLogic        (* a connective, quantifier or type former of the logic *)
  | RoleMeta         (* a reflective symbol: speaks about syntax or derivability *)
  | RoleJudgement    (* forms a judgement of the framework, not part of formulas *)
  | RoleNotation     (* punctuation or part of a binder; carries no meaning of its own *)
  | RoleSort         (* the name of a sort or type *)
  | RoleSortFamily   (* a family of sorts indexed by a sort (A to A.Expression); not itself a
                        sort, shown as "Typ Schema" (operator 2026-12-09) *)
  | RoleVariable     (* letters used as variables *)
  | RoleAnnotation   (* printer annotation, only in displayed schemata of types *)
  | RoleMetatheory   (* notation of the metatheory (semantic values); in neither language *)
  | RoleOverview     (* a page that surveys several symbols *)

datatype symbol_system = InMKTD1 | InMKTD3 | InBoth | InNeither

val symbol_roles : (string * symbol_role list * symbol_system) list = [
  ("quotation.html", [RoleMeta], InMKTD1),
  ("antiquotation.html", [RoleMeta], InMKTD1),
  ("metalevel-brackets.html", [RoleNotation], InMKTD1),
  ("enc.html", [RoleMeta], InMKTD1),
  ("dec.html", [RoleMeta], InMKTD1),
  ("emb.html", [RoleMeta], InMKTD1),
  ("mu-interpretation.html", [RoleMetatheory], InNeither),
  ("eval.html", [RoleMeta], InMKTD1),
  ("class-type.html", [RoleSort], InBoth),
  ("typing-colon.html", [RoleJudgement], InBoth),
  ("type-sort.html", [RoleSort], InBoth),
  ("fm-sort.html", [RoleSort], InMKTD1),
  ("stmt-sort.html", [RoleSort], InMKTD1),
  ("ctx-sort.html", [RoleSort], InMKTD1),
  ("theory-sort.html", [RoleSort], InMKTD1),
  ("prf-sort.html", [RoleSort], InMKTD1),
  ("implicit-substitution.html", [RoleMeta], InMKTD1),
  ("explicit-substitution.html", [RoleLogic], InMKTD1),
  ("where-let.html", [RoleNotation], InMKTD1),
  ("binders.html", [RoleOverview], InBoth),
  ("conditionals-if-dep.html", [RoleTheory], InBoth),
  ("formula-metavariables.html", [RoleVariable], InMKTD1),
  ("mktd3-application.html", [RoleLogic], InMKTD3),
  ("stored-type-brackets.html", [RoleAnnotation], InMKTD1),
  ("variables.html", [RoleVariable, RoleOverview], InBoth),
  ("class-comprehension.html", [RoleTheory], InMKTD1),
  ("impl-conn.html", [RoleLogic], InMKTD1),
  ("func-arrow.html", [RoleLogic], InMKTD3),
  ("iff-conn.html", [RoleLogic], InMKTD1),
  ("type-iff.html", [RoleLogic], InMKTD3),
  ("prod-type.html", [RoleLogic], InMKTD3),
  ("and-conn.html", [RoleLogic], InMKTD1),
  ("or-conn.html", [RoleLogic], InMKTD1),
  ("neg-conn.html", [RoleLogic], InMKTD1),
  ("top-const.html", [RoleLogic], InMKTD1),
  ("bot-const.html", [RoleLogic], InMKTD1),
  ("unit-type.html", [RoleLogic], InMKTD3),
  ("void-type.html", [RoleLogic], InMKTD3),
  ("bool-true.html", [RoleMetatheory], InNeither),
  ("bool-false.html", [RoleMetatheory], InNeither),
  ("forall-binder.html", [RoleLogic], InMKTD1),
  ("exists-binder.html", [RoleLogic], InMKTD1),
  ("uniq-binder.html", [RoleLogic], InMKTD1),
  ("exists-uniq-binder.html", [RoleLogic], InMKTD1),
  ("iota-binder.html", [RoleLogic], InMKTD1),
  ("eps-binder.html", [RoleLogic], InMKTD1),
  ("eps-class-binder.html", [RoleLogic], InMKTD1),
  ("lambda-binder.html", [RoleLogic], InMKTD3),
  ("sigma-binder.html", [RoleTheory, RoleLogic], InBoth),
  ("pi-binder.html", [RoleTheory, RoleLogic], InBoth),
  ("in-pred.html", [RoleTheory], InBoth),
  ("notin-pred.html", [RoleTheory], InMKTD1),
  ("eq-pred.html", [RoleTheory], InBoth),
  ("neq-pred.html", [RoleTheory], InMKTD1),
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
  ("valof-op.html", [RoleTheory], InBoth),
  ("image-op.html", [RoleTheory], InBoth),
  ("singleton-op.html", [RoleTheory], InBoth),
  ("singleton-pred.html", [RoleTheory], InMKTD1),
  ("upair-op.html", [RoleTheory], InBoth),
  ("opair-op.html", [RoleTheory], InBoth),
  ("set-valued-pred.html", [RoleTheory], InMKTD1),
  ("concentrated-pred.html", [RoleTheory], InMKTD1),
  ("flat-pred.html", [RoleTheory], InMKTD1),
  ("family-pred.html", [RoleTheory], InMKTD1),
  ("class-func-pred.html", [RoleTheory], InMKTD1),
  ("injective-pred.html", [RoleTheory], InMKTD1),
  ("class-injection-pred.html", [RoleTheory], InMKTD1),
  ("func-pred.html", [RoleTheory], InBoth),
  ("semi-singleton-pred.html", [RoleTheory], InMKTD1),
  ("sss-pred.html", [RoleTheory], InMKTD1),
  ("card-leq-pred.html", [RoleTheory], InMKTD1),
  ("card-lt-pred.html", [RoleTheory], InMKTD1),
  ("card-op.html", [RoleTheory], InBoth),
  ("card-pred.html", [RoleTheory], InBoth),
  ("hereditary-pred.html", [RoleTheory], InMKTD1),
  ("powerful-pred.html", [RoleTheory], InMKTD1),
  ("pairful-pred.html", [RoleTheory], InMKTD1),
  ("tight-pred.html", [RoleTheory], InMKTD1),
  ("class-preuniverse-pred.html", [RoleTheory], InBoth),
  ("class-universe-pred.html", [RoleTheory], InBoth),
  ("universe-pred.html", [RoleTheory], InBoth),
  ("mark-op.html", [RoleTheory], InMKTD1),
  ("pr1-op.html", [RoleTheory], InBoth),
  ("pr2-op.html", [RoleTheory], InBoth),
  ("arrow-op.html", [RoleTheory], InMKTD1),
  ("w-closed-pred.html", [RoleTheory], InMKTD1),
  ("m-type-op.html", [RoleTheory], InMKTD1),
  ("w-type-op.html", [RoleTheory], InMKTD1),
  ("ind-pred.html", [RoleTheory], InBoth),
  ("omega-const.html", [RoleTheory], InBoth),
  ("class-if-then-else.html", [RoleTheory], InMKTD1),
  ("simple-if.html", [RoleTheory], InMKTD1),
  ("let-binder.html", [RoleLogic], InBoth),
  ("fst-op.html", [RoleLogic], InMKTD3),
  ("snd-op.html", [RoleLogic], InMKTD3),
  ("turnstile-derivability.html", [RoleMeta, RoleJudgement], InMKTD1),
  ("fv-op.html", [RoleMeta], InMKTD1),
  ("ifv-pred.html", [RoleMeta], InMKTD1),
  ("ffi-pred.html", [RoleMeta], InMKTD1),
  ("nfv-pred.html", [RoleMeta], InMKTD1),
  ("fresh-pred.html", [RoleMeta], InMKTD1),
  ("variable-sort.html", [RoleSort], InMKTD1),
  ("expression-sort.html", [RoleSortFamily], InMKTD1),
  ("name-sort.html", [RoleSort], InMKTD1),
  ("bool-sort.html", [RoleMetatheory], InNeither),
  ("prop-sort.html", [RoleSort], InMKTD3),
  ("lcewip-sort.html", [RoleSort], InMKTD1),
  ("empty-list-const.html", [RoleMeta], InMKTD1),
  ("model-const.html", [RoleMetatheory], InNeither),
  ("nat-model-pred.html", [RoleTheory], InMKTD1),
  ("numeral-0.html", [RoleTheory], InMKTD1),
  ("numeral-1.html", [RoleTheory], InMKTD1),
  ("numeral-2.html", [RoleTheory], InMKTD1),
  ("numeral-3.html", [RoleTheory], InMKTD1),
  ("theory-tau.html", [RoleMeta], InMKTD1),
  ("theory-fau.html", [RoleMeta], InMKTD1),
  ("theory-eau.html", [RoleMeta], InMKTD1),
  ("theory-wau.html", [RoleMeta], InMKTD1),
  ("ordered-pair.html", [RoleTheory], InBoth),
  ("definitional-eq.html", [RoleMetatheory], InNeither),
  ("limit-ord-pred.html", [RoleTheory], InMKTD1),
  ("indexed-union-closed-pred.html", [RoleTheory], InMKTD1),
  ("v-stage-laws-pred.html", [RoleTheory], InMKTD1),
  ("v-stage-graph-const.html", [RoleTheory], InMKTD1),
  ("set-rank-laws-pred.html", [RoleTheory], InMKTD1),
  ("set-rank-graph-const.html", [RoleTheory], InMKTD1),
  ("restrict-op.html", [RoleTheory], InBoth),
  ("transfinite-approx-pred.html", [RoleTheory], InMKTD1),
  ("transfinite-rec-op.html", [RoleTheory], InMKTD1),
  ("von-neumann-step-g-op.html", [RoleTheory], InBoth),
  ("subst-var-op.html", [RoleTheory], InBoth)
];

fun symbol_role_info (slug: string) : symbol_role list * symbol_system =
  case List.find (fn (s, _, _) => s = slug) symbol_roles of
      SOME (_, r, sy) => (r, sy)
    | NONE => raise Fail ("symbol_pages.ML: no row in symbol_roles for " ^ slug);

fun theory_slug InMKTD1 slug = "mktd1-" ^ slug
  | theory_slug InMKTD3 slug = "mktd3-" ^ slug
  | theory_slug _ _ = raise Fail "Expected a single theory";

(* Preserve the directory, fragment and the spelling of non-symbol URLs.
   Both ordinary links and MathJax links can occur in the same formula. *)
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
         else if Substring.isPrefix "href{" link then readUrl 5 #"}"
         else scan (Substring.triml 4 link) ("href" :: Substring.string beforeLink :: acc)
      end
  in scan (Substring.full page) [] end;

fun theory_html system within_symbols page =
  let val label = case system of InMKTD1 => nameMKTD1 | InMKTD3 => nameMKTD3
                    | _ => raise Fail "Expected a single theory"
      val (head,body) = Substring.position "<body" (Substring.full page)
  in if Substring.isEmpty body then page else
     Substring.string head ^ Substring.string (Substring.slice (body, 0, SOME 5)) ^ " data-theory=\"" ^ label ^ "\"" ^
     scoped_symbol_links system within_symbols (Substring.string (Substring.triml 5 body))
  end;
