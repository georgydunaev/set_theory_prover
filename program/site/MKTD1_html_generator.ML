(**
  set_theory_prover/program/site/MKTD1_html_generator.ML
  Direct SML HTML, Unicode & JSON Entity Database Generator for Obelisk.

  IMPORTANT POLICY (CAPSLOCK RULE):
    - LaTeX and Unicode formula texts MUST NEVER be changed by AI processes directly!
    - Everything inside `obeliskproofassistant.github.io/generated/` is produced
      exclusively by running `.ML` scripts in `set_theory_prover`.
    - All symbols and types inside both Unicode and LaTeX formulas (`valOf`,
      `Model`, `Class`, `Set`, `Dom`, `Ord`, `On`, `Ind`, `Card`, `FV`, `Enc`,
      `FFI`, `eval`, `\in`, `\subseteq`, `\forall`, `\exists`, `\Sigma`, `\Pi`,
      `\mathcal{P}`, `\mathcal{T}`, `\mathcal{F}`, `\mathcal{Q}`, `\mathcal{W}`,
      `\vdash`, etc.) are made clickable ALGORITHMICALLY in this `.ML` file.
    - Tables are organized as "a table inside of a table":
      * External section table: 2 columns (`num` of the entity | vertical entity table).
      * Internal entity table: organized vertically (Column 1 = field name, Column 2 = field value).
    - Unicode formula view is the default across all generated pages.
**)

use "newchecker.ML";
use "site/html_common.ML";
val generated_out_dir = page_export_stage ();
use "site/glossary_page.ML";

(* "In plain words" row of an entry page, from docs/plain_words.txt (same format as the glossary:
   "@ EntryName", then one sentence).  [WHY] a reader who does not read the formal
   notation gets one plain sentence; the formula stays the exact statement.  Unknown entry names
   stop the export, so the file cannot drift from the registry. *)
val plain_words_table : (string * string) list =
  let
    val names = List.map (fn (n, _) => n) entry_registry
    val es = GlossaryPage.parse (GlossaryPage.read_lines "../docs/plain_words.txt")
  in
    List.map (fn {id, paras, ...} =>
      if List.exists (fn n => n = id) names then (id, String.concatWith " " paras)
      else raise Fail ("docs/plain_words.txt: unknown entry " ^ id)) es
  end;

fun plain_words_row base_href (ename : string) : string =
  case List.find (fn (n, _) => n = ename) plain_words_table of
      NONE => ""
    | SOME (_, t) =>
        "            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] ("In plain words") ^ "\n              " ^ htTdA [htAttr "class" "field-value"] (GlossaryPage.esc t ^
                 (if ename = "rul_in_t" then
                    let val root = if String.isPrefix "../" base_href then "../" else ""
                        fun term (id, label) = htAA [htAttr "href" (root ^ "glossary.html#" ^ id)] label
                    in " Glossary: " ^ String.concatWith ", " (List.map term
                      [("inference-rule", "inference rule"), ("side-condition", "side condition"),
                       ("postulate", "unchecked postulate")]) ^ "." end
                  else "")) ^ "\n            ") ^ "\n";


fun ansi_to_html s =
  let
    val len = String.size s
    fun close_all 0 acc = acc
      | close_all n acc = close_all (n - 1) (htSpanClose :: acc)

    fun match_prefix pref i =
      let
        val plen = String.size pref
      in
        i + plen <= len andalso String.substring(s, i, plen) = pref
      end

    val codes = [
      ((g_esc ^ "[1;30m"), (htSpanOpenA [htAttr "class" "ansi-gray"])),
      ((g_esc ^ "[1;31m"), (htSpanOpenA [htAttr "class" "ansi-bold-red"])),
      ((g_esc ^ "[1;32m"), (htSpanOpenA [htAttr "class" "ansi-bold-green"])),
      ((g_esc ^ "[1;33m"), (htSpanOpenA [htAttr "class" "ansi-bold-yellow"])),
      ((g_esc ^ "[1;34m"), (htSpanOpenA [htAttr "class" "ansi-bold-blue"])),
      ((g_esc ^ "[1;35m"), (htSpanOpenA [htAttr "class" "ansi-bold-magenta"])),
      ((g_esc ^ "[1;36m"), (htSpanOpenA [htAttr "class" "ansi-bold-cyan"])),
      ((g_esc ^ "[1;37m"), (htSpanOpenA [htAttr "class" "ansi-bold-white"])),
      ((g_esc ^ "[0;30m"), (htSpanOpenA [htAttr "class" "ansi-gray"])),
      ((g_esc ^ "[0;31m"), (htSpanOpenA [htAttr "class" "ansi-light-red"])),
      ((g_esc ^ "[0;32m"), (htSpanOpenA [htAttr "class" "ansi-light-green"])),
      ((g_esc ^ "[0;33m"), (htSpanOpenA [htAttr "class" "ansi-yellow"])),
      ((g_esc ^ "[0;34m"), (htSpanOpenA [htAttr "class" "ansi-light-blue"])),
      ((g_esc ^ "[0;35m"), (htSpanOpenA [htAttr "class" "ansi-light-magenta"])),
      ((g_esc ^ "[0;36m"), (htSpanOpenA [htAttr "class" "ansi-cyan"])),
      ((g_esc ^ "[0;37m"), (htSpanOpenA [htAttr "class" "ansi-white"])),
      ((g_esc ^ "[0;90m"), (htSpanOpenA [htAttr "class" "ansi-gray"])),
      ((g_esc ^ "[0;91m"), (htSpanOpenA [htAttr "class" "ansi-light-red"])),
      ((g_esc ^ "[0;92m"), (htSpanOpenA [htAttr "class" "ansi-light-green"])),
      ((g_esc ^ "[0;93m"), (htSpanOpenA [htAttr "class" "ansi-light-yellow"])),
      ((g_esc ^ "[0;94m"), (htSpanOpenA [htAttr "class" "ansi-light-blue"])),
      ((g_esc ^ "[0;95m"), (htSpanOpenA [htAttr "class" "ansi-light-magenta"])),
      ((g_esc ^ "[0;96m"), (htSpanOpenA [htAttr "class" "ansi-light-cyan"])),
      ((g_esc ^ "[0;97m"), (htSpanOpenA [htAttr "class" "ansi-white"])),
      ((g_esc ^ "[1;90m"), (htSpanOpenA [htAttr "class" "ansi-gray"])),
      ((g_esc ^ "[1;91m"), (htSpanOpenA [htAttr "class" "ansi-bold-red"])),
      ((g_esc ^ "[1;92m"), (htSpanOpenA [htAttr "class" "ansi-bold-green"])),
      ((g_esc ^ "[1;93m"), (htSpanOpenA [htAttr "class" "ansi-bold-yellow"])),
      ((g_esc ^ "[1;94m"), (htSpanOpenA [htAttr "class" "ansi-bold-blue"])),
      ((g_esc ^ "[1;95m"), (htSpanOpenA [htAttr "class" "ansi-bold-magenta"])),
      ((g_esc ^ "[1;96m"), (htSpanOpenA [htAttr "class" "ansi-bold-cyan"])),
      ((g_esc ^ "[1;97m"), (htSpanOpenA [htAttr "class" "ansi-bold-white"])),
      ((g_esc ^ "[44m"),   (htSpanOpenA [htAttr "class" "ansi-bg-blue"]))
    ]

    fun find_code i [] = NONE
      | find_code i ((code, tag) :: rest) =
          if match_prefix code i then SOME (String.size code, tag)
          else find_code i rest

    fun skip_esc i =
      if i >= len then i
      else if String.sub(s, i) = #"m" then i + 1
      else skip_esc (i + 1)

    fun loop i open_spans acc =
      if i >= len then
        String.concat (List.rev (close_all open_spans acc))
      else if match_prefix (g_esc ^ "[0m") i then
        loop (i + 4) 0 (close_all open_spans acc)
      else if String.sub(s, i) = c_esc then
        case find_code i codes of
            SOME (clen, tag) => loop (i + clen) (open_spans + 1) (tag :: acc)
          | NONE => loop (skip_esc (i + 1)) open_spans acc
      else if String.sub(s, i) = #"\r" then
        loop (i + 1) open_spans acc
      else
        let
          val c = String.sub(s, i)
          val escaped =
            case c of
                #"&" => "&amp;"
              | #"<" => "&lt;"
              | #">" => "&gt;"
              | _ => String.str c
        in
          loop (i + 1) open_spans (escaped :: acc)
        end
  in
    loop 0 0 []
  end;

(* ========================================================================= *)
(* Canonical Algorithmic Symbol & Type Link Registry                         *)
(* Maps every identifier, predicate, function, constant, type, and operator  *)
(* to its canonical definition/axiom entry anchor and LaTeX macro.           *)
(* ========================================================================= *)

(* [WHY] one table for all generators (#8097): html_common.ML shared_word_symbols *)
val word_symbols = shared_word_symbols;

(* Kernel AST Constructor & Sort Identifier Lookup (for Stratified Formation Rules & Constructor Signatures) *)
val ast_ctor_word_symbols : (string * string * string * string) list = [
  ("EInject",        "symbols/expression-sort.html", "Transparent expression injection constructor EInject : A.Expre ==> A.Expression (typetheory.ML:1419)", "\\mathtt{EInject}"),
  ("CEInject",       "symbols/expression-sort.html", "Class expression injection alias CEInject = EInject (01_core_ast.ML:2092)", "\\mathtt{CEInject}"),
  ("EVar",           "symbols/variables.html", "Expression variable constructor EVar : Variable ==> A.Expression (typetheory.ML:1408)", "\\mathtt{EVar}"),
  ("CEVar",          "symbols/variables.html", "Class variable expression constructor CEVar (01_core_ast.ML:2319)", "\\mathtt{CEVar}"),
  ("EAnti",          "symbols/antiquotation.html", "Antiquotation / evaluation constructor EAnti : A.Expression.Expression ==> A.Expression (typetheory.ML:1422)", "\\mathtt{EAnti}"),
  ("EEval",          "symbols/eval.html", "Semantic valuation constructor EEval : A.Expression.Expression ==> A.Expression (typetheory.ML:1423)", "\\mathtt{EEval}"),
  ("ESubst",         "symbols/explicit-substitution.html", "Explicit substitution constructor ESubst (e(|t/x|), rule SigmaAx, typetheory.ML)", "\\mathtt{ESubst}"),
  ("ELet",           "symbols/let-binder.html", "Explicit let-binder constructor ELet (let x = t in e, rule ZetaAx, typetheory.ML)", "\\mathtt{ELet}"),
  ("EIf",            "symbols/simple-if.html", "Polymorphic conditional constructor EIf : Truth.Expression * A.Expression * A.Expression ==> A.Expression (typetheory.ML:1442)", "\\mathtt{EIf}"),
  ("EIfDep",         "symbols/conditionals-if-dep.html", "Dependent conditional constructor EIfDep (thm_dependent_conditional_true, thm_dependent_conditional_false)", "\\mathtt{EIfDep}"),
  ("HC",             "symbols/class-type.html", "Head class half-expression wrapper HC : Class_p ==> Class.Expre (typetheory.ML:1034)", "\\mathtt{HC}"),
  ("HP",             "symbols/fm-sort.html", "Head truth/formula half-expression wrapper HP : Truth_p ==> Truth.Expre (typetheory.ML:1064)", "\\mathtt{HP}"),
  ("HA",             "symbols/stmt-sort.html", "Head statement half-expression wrapper HA : Stmt_p ==> Stmt.Expre (typetheory.ML:1102)", "\\mathtt{HA}"),
  ("HI",             "symbols/theory-sort.html", "Head theory half-expression wrapper HI : Theory_p ==> Theory.Expre (typetheory.ML:1110)", "\\mathtt{HI}"),
  ("HLO",            "symbols/lcewip-sort.html", "Transparent large-object half-expression wrapper HLO : Large_Obj_p ==> Large.Obj.Expre (typetheory.ML:1458)", "\\mathtt{HLO}"),
  ("HLT",            "symbols/lcewip-sort.html", "Reflected large-term half-expression wrapper HLT : Large_Obj_p ==> Large_Term.Expre (typetheory.ML:1508)", "\\mathtt{HLT}"),
  ("HSI",            "symbols/type-sort.html", "Small collection type wrapper HSI : Small_Col_p ==> Small_Col.Expre (typetheory.ML:1085)", "\\mathtt{HSI}"),
  ("HHI",            "symbols/type-sort.html", "Huge collection / conglomerate type wrapper HHI : Huge_Col_p ==> Huge_Col.Expre (typetheory.ML:1092)", "\\mathtt{HHI}"),
  ("HQuote",         "symbols/quotation.html", "Syntactic quotation shift constructor HQuote : A.Expression ==> A.Expression.Expre (typetheory.ML:1446)", "\\mathtt{HQuote}"),
  ("HSubst",         "symbols/implicit-substitution.html", "Reflected term substitution constructor HSubst (typetheory.ML:1449)", "\\mathtt{HSubst}"),
  ("VClass",         "symbols/class-type.html", "Large-object class injection VClass : Class.Expression ==> Large.Obj.Expre (termtypes.ML:33)", "\\mathtt{VClass}"),
  ("VClass_Expr",    "symbols/lcewip-sort.html", "Reflected class-term injection VClass_Expr : Class.Expression.Expression ==> Large_Term.Expre (typetheory.ML:1728)", "\\mathtt{VClass\\_Expr}"),
  ("VTruth",         "symbols/fm-sort.html", "Large-object truth/formula injection VTruth : Truth.Expression ==> Large.Obj.Expre (termtypes.ML:34)", "\\mathtt{VTruth}"),
  ("VFm",            "symbols/fm-sort.html", "Reflected formula-term injection VFm : Truth.Expression.Expression ==> Large_Term.Expre (typetheory.ML:1723)", "\\mathtt{VFm}"),
  ("Fm_id",          "symbols/fm-sort.html", "Formula identity constructor Fm_id : Truth.Expression ==> Truth.Expression (02_globvars.ML)", "\\mathtt{Fm\\_id}"),
  ("Prf_id",         "symbols/prf-sort.html", "Proof derivation tree constructor Prf_id : Prf_p ==> Prf (typetheory.ML:1113)", "\\mathtt{Prf\\_id}"),
  ("TyVariable_id",  "symbols/variables.html", "Typed variable constructor TyVariable_id : Variable * Huge.Col.Expression ==> TyVariable (typetheory.ML:1388)", "\\mathtt{TyVariable\\_id}"),
  ("TyVariable",     "symbols/variables.html", "Typed variable sort TyVariable = Variable * Huge.Col.Expression (typetheory.ML:1605)", "\\mathsf{TyVariable}"),
  ("TyBound_id",     "symbols/binders.html", "Typed variable-binding abstraction constructor TyBound_id : TyVariable * A.Expression ==> A.Expression.TyBound (typetheory.ML:989)", "\\mathtt{TyBound\\_id}"),
  ("TyBound",        "symbols/binders.html", "Typed variable-binding abstraction sort TyBound (typetheory.ML:1606)", "\\mathsf{TyBound}"),
  ("Fm_TyBound_id",  "symbols/binders.html", "Typed formula-binder constructor Fm_TyBound_id : Truth.Expression.TyBound ==> Fm_TyBound_t (typetheory.ML:1022)", "\\mathtt{Fm\\_TyBound\\_id}"),
  ("Fm_TyBound_t",   "symbols/binders.html", "Typed formula-binder sort Fm_TyBound_t = K_Truth_FUNEX (typetheory.ML:1021)", "\\mathsf{Fm\\_TyBound\\_t}"),
  ("K_Truth_FUNEX",  "symbols/binders.html", "Higher-order dependent predicate abstraction sort K_Truth_FUNEX = Fm_TyBound_t (typetheory.ML:708,713)", "\\mathsf{K\\_Truth\\_FUNEX}"),
  ("LVariable_id",   "symbols/variables.html", "Class-typed binder variable constructor LVariable_id : Variable ==> LVariable (typetheory.ML:1374)", "\\mathtt{LVariable\\_id}"),
  ("LVariable",      "symbols/variables.html", "Class-typed variable sort LVariable (typetheory.ML:2782)", "\\mathsf{LVariable}"),
  ("LBound_id",      "symbols/binders.html", "Untyped/Class-default variable-binding constructor LBound_id : LVariable * A.Expression ==> A.Expression.LBound (typetheory.ML:952)", "\\mathtt{LBound\\_id}"),
  ("LBind",          "symbols/binders.html", "Curried variable-binding constructor LBind : LVariable ==> A.Expression ==> A.Expression.LBound (01_core_ast.ML)", "\\mathtt{LBind}"),
  ("LBound",         "symbols/binders.html", "Class-bound abstraction sort LBound (typetheory.ML:2295)", "\\mathsf{LBound}"),
  ("Fm_LBound_id",   "symbols/class-comprehension.html", "Class-predicate binder constructor Fm_LBound_id : Truth.Expression.LBound ==> Fm_LBound_t (typetheory.ML:1031)", "\\mathtt{Fm\\_LBound\\_id}"),
  ("Fm_LBound_t",    "symbols/class-comprehension.html", "Class-predicate binder sort Fm_LBound_t = Class_Truth_FUNEX (typetheory.ML:1030)", "\\mathsf{Fm\\_LBound\\_t}"),
  ("Class_Truth_FUNEX", "symbols/class-comprehension.html", "Higher-order class-predicate abstraction sort Class_Truth_FUNEX = Fm_LBound_t (typetheory.ML:553,905)", "\\mathsf{Class\\_Truth\\_FUNEX}"),
  ("Class_p",        "symbols/class-type.html", "Polytype pattern datatype Class_p of class symbols (typetheory.ML:562)", "\\mathsf{Class\\_p}"),
  ("Truth_p",        "symbols/fm-sort.html", "Polytype pattern datatype Truth_p of formula/predicate symbols (typetheory.ML:715)", "\\mathsf{Truth\\_p}"),
  ("Stmt_p",         "symbols/stmt-sort.html", "Polytype pattern datatype Stmt_p of sequent statements (typetheory.ML:818)", "\\mathsf{Stmt\\_p}"),
  ("Theory_p",       "symbols/theory-sort.html", "Datatype Theory_p of formal theory constants (typetheory.ML:828)", "\\mathsf{Theory\\_p}"),
  ("Expre",          "symbols/expression-sort.html", "Head-injected half-expression sort suffix .Expre (typetheory.ML:2123)", "\\mathsf{Expre}"),
  ("Large_Term",     "symbols/lcewip-sort.html", "Reflected syntactic term sort Large_Term (termtypes.ML:15, typetheory.ML:3036)", "\\mathsf{Large\\_Term}"),
  ("Large_Obj",      "symbols/lcewip-sort.html", "Large object sort Large_Obj (typetheory.ML:3318)", "\\mathsf{Large\\_Obj}"),
  ("Huge_Col",       "symbols/type-sort.html", "Huge collection / conglomerate sort Huge_Col (typetheory.ML:3228)", "\\mathsf{Huge\\_Col}"),
  ("Truth",          "symbols/fm-sort.html", "Truth sort structure Truth (Truth.Expression = Fm, typetheory.ML:2960)", "\\mathsf{Truth}"),
  ("Nonstored",      "symbols/class-type.html", "Semantic non-stored carrier Nonstored.t for large objects (typetheory.ML:2518)", "\\mathsf{Nonstored}"),
  ("CHEmptySet",     "symbols/emptyset-const.html", "Head symbol constructor CHEmptySet = CHSymClass EmptySet [] : Class.Expre (01_core_ast.ML:2100)", "\\mathtt{CHEmptySet}"),
  ("CEmptySet",      "symbols/emptyset-const.html", "Class expression constructor CEmptySet = EInject(CHEmptySet) : Class.Expression (01_core_ast.ML:2130)", "\\mathtt{CEmptySet}"),
  ("CEmptySet_Class_Expression", "symbols/emptyset-const.html", "Canonical type-postfixed constructor CEmptySet_Class_Expression : Class.Expression (01_core_ast.ML:2155)", "\\mathtt{CEmptySet\\_Class\\_Expression}"),
  ("CHSets",         "symbols/universal-class-const.html", "Head symbol constructor CHSets = CHSymClass Sets [] : Class.Expre (01_core_ast.ML:2101)", "\\mathtt{CHSets}"),
  ("CSets",          "symbols/universal-class-const.html", "Class expression constructor CSets = EInject(CHSets) : Class.Expression (01_core_ast.ML:2131)", "\\mathtt{CSets}"),
  ("CSets_Class_Expression", "symbols/universal-class-const.html", "Canonical type-postfixed constructor CSets_Class_Expression : Class.Expression (01_core_ast.ML:2156)", "\\mathtt{CSets\\_Class\\_Expression}"),
  ("CHOn",           "symbols/on-const.html", "Head symbol constructor CHOn = CHSymClass On [] : Class.Expre (01_core_ast.ML:2102)", "\\mathtt{CHOn}"),
  ("COn",            "symbols/on-const.html", "Class expression constructor COn = EInject(CHOn) : Class.Expression (01_core_ast.ML:2132)", "\\mathtt{COn}"),
  ("COn_Class_Expression", "symbols/on-const.html", "Canonical type-postfixed constructor COn_Class_Expression : Class.Expression (01_core_ast.ML:2157)", "\\mathtt{COn\\_Class\\_Expression}"),
  ("CHOmega",        "symbols/omega-const.html", "Head symbol constructor CHOmega = CHSymClass Omega [] : Class.Expre (01_core_ast.ML:2103)", "\\mathtt{CHOmega}"),
  ("COmega",         "symbols/omega-const.html", "Class expression constructor COmega = EInject(CHOmega) : Class.Expression (01_core_ast.ML:2133)", "\\mathtt{COmega}"),
  ("COmega_Class_Expression", "symbols/omega-const.html", "Canonical type-postfixed constructor COmega_Class_Expression : Class.Expression (01_core_ast.ML:2158)", "\\mathtt{COmega\\_Class\\_Expression}"),
  ("CHPower",        "symbols/power-op.html", "Head symbol constructor CHPower = CHSymClass \"Power\" : Class.Expression ==> Class.Expre (01_core_ast.ML:2109)", "\\mathtt{CHPower}"),
  ("CPower",         "symbols/power-op.html", "Class expression constructor CPower = EInject o CHPower : Class.Expression ==> Class.Expression (01_core_ast.ML:2139)", "\\mathtt{CPower}"),
  ("CPower_Class_Class_Expression", "symbols/power-op.html", "Canonical type-postfixed constructor CPower_Class_Class_Expression : Class.Expression ==> Class.Expression (01_core_ast.ML:2159)", "\\mathtt{CPower\\_Class\\_Class\\_Expression}"),
  ("CHDom",          "symbols/dom-op.html", "Head symbol constructor CHDom = CHSymClass \"Dom\" : Class.Expression ==> Class.Expre (01_core_ast.ML:2110)", "\\mathtt{CHDom}"),
  ("CDom",           "symbols/dom-op.html", "Class expression constructor CDom = EInject o CHDom : Class.Expression ==> Class.Expression (01_core_ast.ML:2140)", "\\mathtt{CDom}"),
  ("CDom_Class_Class_Expression", "symbols/dom-op.html", "Canonical type-postfixed constructor CDom_Class_Class_Expression : Class.Expression ==> Class.Expression (01_core_ast.ML:2160)", "\\mathtt{CDom\\_Class\\_Class\\_Expression}"),
  ("CHSingleton",    "symbols/singleton-op.html", "Head symbol constructor CHSingleton = CHSymClass \"Singleton\" : Class.Expression ==> Class.Expre (01_core_ast.ML:2111)", "\\mathtt{CHSingleton}"),
  ("CSingleton",     "symbols/singleton-op.html", "Class expression constructor CSingleton = EInject o CHSingleton : Class.Expression ==> Class.Expression (01_core_ast.ML:2141)", "\\mathtt{CSingleton}"),
  ("CSingleton_Class_Class_Expression", "symbols/singleton-op.html", "Canonical type-postfixed constructor CSingleton_Class_Class_Expression : Class.Expression ==> Class.Expression (01_core_ast.ML:2161)", "\\mathtt{CSingleton\\_Class\\_Class\\_Expression}"),
  ("CHUnion",        "symbols/bigunion-op.html", "Head symbol constructor CHUnion = CHSymClass \"Union\" : Class.Expression ==> Class.Expre (01_core_ast.ML:2120)", "\\mathtt{CHUnion}"),
  ("CUnion",         "symbols/bigunion-op.html", "Class expression constructor CUnion = EInject o CHUnion : Class.Expression ==> Class.Expression (01_core_ast.ML:2150)", "\\mathtt{CUnion}"),
  ("CUnion_Class_Class_Expression", "symbols/bigunion-op.html", "Canonical type-postfixed constructor CUnion_Class_Class_Expression : Class.Expression ==> Class.Expression (01_core_ast.ML:2163)", "\\mathtt{CUnion\\_Class\\_Class\\_Expression}"),
  ("CHInter",        "symbols/biginter-op.html", "Head symbol constructor CHInter = CHSymClass \"Inter\" : Class.Expression ==> Class.Expre (01_core_ast.ML:2119)", "\\mathtt{CHInter}"),
  ("CInter",         "symbols/biginter-op.html", "Class expression constructor CInter = EInject o CHInter : Class.Expression ==> Class.Expression (01_core_ast.ML:2149)", "\\mathtt{CInter}"),
  ("CInter_Class_Class_Expression", "symbols/biginter-op.html", "Canonical type-postfixed constructor CInter_Class_Class_Expression : Class.Expression ==> Class.Expression (01_core_ast.ML:2162)", "\\mathtt{CInter\\_Class\\_Class\\_Expression}"),
  ("CHCard",         "symbols/card-op.html", "Head symbol constructor CHCard = CHSymClass \"Cardinality\" : Class.Expression ==> Class.Expre (01_core_ast.ML:2121)", "\\mathtt{CHCard}"),
  ("CCard",          "symbols/card-op.html", "Class expression constructor CCard = EInject o CHCard : Class.Expression ==> Class.Expression (01_core_ast.ML:2151)", "\\mathtt{CCard}"),
  ("CCard_Class_Class_Expression", "symbols/card-op.html", "Canonical type-postfixed constructor CCard_Class_Class_Expression : Class.Expression ==> Class.Expression (01_core_ast.ML:2164)", "\\mathtt{CCard\\_Class\\_Class\\_Expression}"),
  ("CHBinUnion",     "symbols/binunion-op.html", "Head symbol constructor CHBinUnion = CHSymClass \"BinUnion\" : Class.Expression * Class.Expression ==> Class.Expre (01_core_ast.ML:2118)", "\\mathtt{CHBinUnion}"),
  ("CBinUnion",      "symbols/binunion-op.html", "Class expression constructor CBinUnion : Class.Expression * Class.Expression ==> Class.Expression (01_core_ast.ML:2148)", "\\mathtt{CBinUnion}"),
  ("CBinUnion_Class_Class_Class_Expression", "symbols/binunion-op.html", "Canonical type-postfixed constructor CBinUnion_Class_Class_Class_Expression : Class.Expression * Class.Expression ==> Class.Expression (01_core_ast.ML:2165)", "\\mathtt{CBinUnion\\_Class\\_Class\\_Class\\_Expression}"),
  ("CHBinInter",     "symbols/bininter-op.html", "Head symbol constructor CHBinInter = CHSymClass \"BinInter\" : Class.Expression * Class.Expression ==> Class.Expre (01_core_ast.ML:2117)", "\\mathtt{CHBinInter}"),
  ("CBinInter",      "symbols/bininter-op.html", "Class expression constructor CBinInter : Class.Expression * Class.Expression ==> Class.Expression (01_core_ast.ML:2147)", "\\mathtt{CBinInter}"),
  ("CBinInter_Class_Class_Class_Expression", "symbols/bininter-op.html", "Canonical type-postfixed constructor CBinInter_Class_Class_Class_Expression : Class.Expression * Class.Expression ==> Class.Expression (01_core_ast.ML:2166)", "\\mathtt{CBinInter\\_Class\\_Class\\_Class\\_Expression}"),
  ("CHUPair",        "symbols/upair-op.html", "Head symbol constructor CHUPair = CHSymClass \"UPair\" : Class.Expression * Class.Expression ==> Class.Expre (01_core_ast.ML:2114)", "\\mathtt{CHUPair}"),
  ("CUPair",         "symbols/upair-op.html", "Class expression constructor CUPair : Class.Expression * Class.Expression ==> Class.Expression (01_core_ast.ML:2144)", "\\mathtt{CUPair}"),
  ("CUPair_Class_Class_Class_Expression", "symbols/upair-op.html", "Canonical type-postfixed constructor CUPair_Class_Class_Class_Expression : Class.Expression * Class.Expression ==> Class.Expression (01_core_ast.ML:2167)", "\\mathtt{CUPair\\_Class\\_Class\\_Class\\_Expression}"),
  ("CHOPair",        "symbols/opair-op.html", "Head symbol constructor CHOPair = CHSymClass \"OPair\" : Class.Expression * Class.Expression ==> Class.Expre (01_core_ast.ML:2115)", "\\mathtt{CHOPair}"),
  ("COPair",         "symbols/opair-op.html", "Class expression constructor COPair : Class.Expression * Class.Expression ==> Class.Expression (01_core_ast.ML:2145)", "\\mathtt{COPair}"),
  ("COPair_Class_Class_Class_Expression", "symbols/opair-op.html", "Canonical type-postfixed constructor COPair_Class_Class_Class_Expression : Class.Expression * Class.Expression ==> Class.Expression (01_core_ast.ML:2168)", "\\mathtt{COPair\\_Class\\_Class\\_Class\\_Expression}"),
  ("CHImage",        "symbols/image-op.html", "Head symbol constructor CHImage = CHSymClass \"Image\" : Class.Expression * Class.Expression ==> Class.Expre (01_core_ast.ML:2113)", "\\mathtt{CHImage}"),
  ("CImage",         "symbols/image-op.html", "Class expression constructor CImage : Class.Expression * Class.Expression ==> Class.Expression (01_core_ast.ML:2143)", "\\mathtt{CImage}"),
  ("CImage_Class_Class_Class_Expression", "symbols/image-op.html", "Canonical type-postfixed constructor CImage_Class_Class_Class_Expression : Class.Expression * Class.Expression ==> Class.Expression (01_core_ast.ML:2169)", "\\mathtt{CImage\\_Class\\_Class\\_Class\\_Expression}"),
  ("CHValOf",        "symbols/valof-op.html", "Head symbol constructor CHValOf = CHSymClass \"ValOf\" : Class.Expression * Class.Expression ==> Class.Expre (01_core_ast.ML:2116)", "\\mathtt{CHValOf}"),
  ("CValOf",         "symbols/valof-op.html", "Class expression constructor CValOf : Class.Expression * Class.Expression ==> Class.Expression (01_core_ast.ML:2146)", "\\mathtt{CValOf}"),
  ("CValOf_Class_Class_Class_Expression", "symbols/valof-op.html", "Canonical type-postfixed constructor CValOf_Class_Class_Class_Expression : Class.Expression * Class.Expression ==> Class.Expression (01_core_ast.ML:2170)", "\\mathtt{CValOf\\_Class\\_Class\\_Class\\_Expression}"),
  ("CIf",            "symbols/class-if-then-else.html", "Class conditional CIf = EIf on Class.Expression (01_core_ast.ML)", "\\mathtt{CIf}"),
  ("CIf_Truth_Class_Class_Class_Expression", "symbols/class-if-then-else.html", "Canonical type-postfixed constructor CIf_Truth_Class_Class_Class_Expression (01_core_ast.ML:2171)", "\\mathtt{CIf\\_Truth\\_Class\\_Class\\_Class\\_Expression}"),
  ("CpKappa",        "symbols/class-comprehension.html", "Pattern binder constructor CpKappa : Class_Truth_FUNEX ==> Class_p (typetheory.ML:605)", "\\mathtt{CpKappa}"),
  ("CHKappa",        "symbols/class-comprehension.html", "Head binder constructor CHKappa = HC o CpKappa : Fm_LBound_t ==> Class.Expre (01_core_ast.ML:2106)", "\\mathtt{CHKappa}"),
  ("CKappa",         "symbols/class-comprehension.html", "Class expression binder constructor CKappa = EInject o CHKappa : Fm_LBound_t ==> Class.Expression (01_core_ast.ML:2136)", "\\mathtt{CKappa}"),
  ("CKappa_FmLBound_Class_Expression", "symbols/class-comprehension.html", "Canonical type-postfixed constructor CKappa_FmLBound_Class_Expression : Fm_LBound_t ==> Class.Expression (01_core_ast.ML:2172)", "\\mathtt{CKappa\\_FmLBound\\_Class\\_Expression}"),
  ("CpEps",          "symbols/eps-binder.html", "Pattern binder constructor CpEps : Class_Truth_FUNEX ==> Class_p (typetheory.ML:623)", "\\mathtt{CpEps}"),
  ("CHEps",          "symbols/eps-binder.html", "Head binder constructor CHEps = HC o CpEps : Fm_LBound_t ==> Class.Expre (01_core_ast.ML:2107)", "\\mathtt{CHEps}"),
  ("CpEpsClass",     "symbols/eps-class-binder.html", "Pattern binder constructor CpEpsClass : Class_Truth_FUNEX ==> Class_p (typetheory.ML)", "\\mathtt{CpEpsClass}"),
  ("CEpsClass",      "symbols/eps-class-binder.html", "Class expression binder constructor CEpsClass = EInject o CHEpsClass (01_core_ast.ML)", "\\mathtt{CEpsClass}"),
  ("CEps",           "symbols/eps-binder.html", "Class expression binder constructor CEps = EInject o CHEps : Fm_LBound_t ==> Class.Expression (01_core_ast.ML:2137)", "\\mathtt{CEps}"),
  ("CEps_FmLBound_Class_Expression", "symbols/eps-binder.html", "Canonical type-postfixed constructor CEps_FmLBound_Class_Expression : Fm_LBound_t ==> Class.Expression (01_core_ast.ML:2173)", "\\mathtt{CEps\\_FmLBound\\_Class\\_Expression}"),
  ("CpBinder",       "symbols/iota-binder.html", "Pattern constructor of a defined class binder CpBinder : string * Class_Truth_FUNEX ==> Class_p (typetheory.ML); iota is CpBinder (Description, _)", "\\mathtt{CpBinder}"),
  ("CHIota",         "symbols/iota-binder.html", "Head binder constructor CHIota b = HC (CpBinder (Description, b)) : Fm_TyBound_t ==> Class.Expre (01_core_ast.ML)", "\\mathtt{CHIota}"),
  ("CIota",          "symbols/iota-binder.html", "Class expression binder constructor CIota = EInject o CHIota : Fm_LBound_t ==> Class.Expression (01_core_ast.ML:2138)", "\\mathtt{CIota}"),
  ("CIota_FmLBound_Class_Expression", "symbols/iota-binder.html", "Canonical type-postfixed constructor CIota_FmLBound_Class_Expression : Fm_LBound_t ==> Class.Expression (01_core_ast.ML:2174)", "\\mathtt{CIota\\_FmLBound\\_Class\\_Expression}"),
  ("CpEnc",          "symbols/enc.html", "Pattern constructor CpEnc : Large.Obj.Expression ==> Class_p (typetheory.ML:628)", "\\mathtt{CpEnc}"),
  ("CHEnc",          "symbols/enc.html", "Head symbol constructor CHEnc = HC o CpEnc (01_core_ast.ML:2122)", "\\mathtt{CHEnc}"),
  ("CEnc",           "symbols/enc.html", "Class expression constructor CEnc = EInject o CHEnc (01_core_ast.ML:2152)", "\\mathtt{CEnc}"),
  ("CEnc_LargeObj_Class_Expression", "symbols/enc.html", "Canonical type-postfixed constructor CEnc_LargeObj_Class_Expression : Large.Obj.Expression ==> Class.Expression (01_core_ast.ML:2175)", "\\mathtt{CEnc\\_LargeObj\\_Class\\_Expression}"),
  ("CpFV",           "symbols/fv-op.html", "Pattern constructor CpFV : Large_Term.Expression ==> Class_p (typetheory.ML:637)", "\\mathtt{CpFV}"),
  ("CHFV",           "symbols/fv-op.html", "Head symbol constructor CHFV = HC o CpFV (01_core_ast.ML:2123)", "\\mathtt{CHFV}"),
  ("CFV",            "symbols/fv-op.html", "Class expression constructor CFV = EInject o CHFV (01_core_ast.ML:2153)", "\\mathtt{CFV}"),
  ("CFV_LargeTerm_Class_Expression", "symbols/fv-op.html", "Canonical type-postfixed constructor CFV_LargeTerm_Class_Expression : Large_Term.Expression ==> Class.Expression (01_core_ast.ML:2176)", "\\mathtt{CFV\\_LargeTerm\\_Class\\_Expression}"),
  ("CpCtxFV",        "symbols/fv-op.html", "Pattern constructor CpCtxFV : Ctx.Expression ==> Class_p (typetheory.ML:638)", "\\mathtt{CpCtxFV}"),
  ("CHCtxFV",        "symbols/fv-op.html", "Head symbol constructor CHCtxFV = HC o CpCtxFV (01_core_ast.ML:2124)", "\\mathtt{CHCtxFV}"),
  ("CCtxFV",         "symbols/fv-op.html", "Class expression constructor CCtxFV = EInject o CHCtxFV (01_core_ast.ML:2154)", "\\mathtt{CCtxFV}"),
  ("CCtxFV_Ctx_Class_Expression", "symbols/fv-op.html", "Canonical type-postfixed constructor CCtxFV_Ctx_Class_Expression : Ctx.Expression ==> Class.Expression (01_core_ast.ML:2177)", "\\mathtt{CCtxFV\\_Ctx\\_Class\\_Expression}"),
  ("TpBot",          "symbols/bot-const.html", "Pattern constructor TpBot : Truth_p (typetheory.ML:717)", "\\mathtt{TpBot}"),
  ("HPBot",          "symbols/bot-const.html", "Head symbol constructor HPBot = HP(TpBot) : Truth.Expre (02_globvars.ML:237)", "\\mathtt{HPBot}"),
  ("EPBot",          "symbols/bot-const.html", "Formula expression constructor EPBot = EInject(HPBot) : Truth.Expression (02_globvars.ML:285)", "\\mathtt{EPBot}"),
  ("FBot",           "symbols/bot-const.html", "Formula constructor FBot : Truth.Expression (02_globvars.ML:331)", "\\mathtt{FBot}"),
  ("FBot_Truth_Expression", "symbols/bot-const.html", "Canonical type-postfixed constructor FBot_Truth_Expression : Truth.Expression (02_globvars.ML:377)", "\\mathtt{FBot\\_Truth\\_Expression}"),
  ("TpTop",          "symbols/top-const.html", "Pattern constructor TpTop : Truth_p (typetheory.ML:718)", "\\mathtt{TpTop}"),
  ("HPTop",          "symbols/top-const.html", "Head symbol constructor HPTop = HP(TpTop) : Truth.Expre (02_globvars.ML:238)", "\\mathtt{HPTop}"),
  ("EPTop",          "symbols/top-const.html", "Formula expression constructor EPTop = EInject(HPTop) : Truth.Expression (02_globvars.ML:286)", "\\mathtt{EPTop}"),
  ("FTop",           "symbols/top-const.html", "Formula constructor FTop : Truth.Expression (02_globvars.ML:332)", "\\mathtt{FTop}"),
  ("FTop_Truth_Expression", "symbols/top-const.html", "Canonical type-postfixed constructor FTop_Truth_Expression : Truth.Expression (02_globvars.ML:378)", "\\mathtt{FTop\\_Truth\\_Expression}"),
  ("TpNeg",          "symbols/neg-conn.html", "Pattern constructor TpNeg : Truth.Expression ==> Truth_p (typetheory.ML:719)", "\\mathtt{TpNeg}"),
  ("HPNeg",          "symbols/neg-conn.html", "Head symbol constructor HPNeg = HP o TpNeg : Truth.Expression ==> Truth.Expre (02_globvars.ML:240)", "\\mathtt{HPNeg}"),
  ("EPNeg",          "symbols/neg-conn.html", "Formula expression constructor EPNeg = EInject o HPNeg : Truth.Expression ==> Truth.Expression (02_globvars.ML:288)", "\\mathtt{EPNeg}"),
  ("FNeg",           "symbols/neg-conn.html", "Formula constructor FNeg : Truth.Expression ==> Truth.Expression (02_globvars.ML:334)", "\\mathtt{FNeg}"),
  ("FNeg_Truth_Truth_Expression", "symbols/neg-conn.html", "Canonical type-postfixed constructor FNeg_Truth_Truth_Expression : Truth.Expression ==> Truth.Expression (02_globvars.ML:379)", "\\mathtt{FNeg\\_Truth\\_Truth\\_Expression}"),
  ("NegTerm",        "symbols/neg-conn.html", "Reflected Level-2 term constructor NegTerm : Truth.Expression.Expression ==> Truth.Expression.Expression (05_rules.ML:235)", "\\mathtt{NegTerm}"),
  ("TpImpl",         "symbols/impl-conn.html", "Pattern constructor TpImpl : Truth.Expression * Truth.Expression ==> Truth_p (typetheory.ML:720)", "\\mathtt{TpImpl}"),
  ("HPImpl",         "symbols/impl-conn.html", "Head symbol constructor HPImpl = HP o TpImpl (02_globvars.ML:243)", "\\mathtt{HPImpl}"),
  ("EPImpl",         "symbols/impl-conn.html", "Formula expression constructor EPImpl = EInject o HPImpl (02_globvars.ML:291)", "\\mathtt{EPImpl}"),
  ("FImpl",          "symbols/impl-conn.html", "Formula constructor FImpl : Truth.Expression * Truth.Expression ==> Truth.Expression (02_globvars.ML:337)", "\\mathtt{FImpl}"),
  ("FImpl_Truth_Truth_Truth_Expression", "symbols/impl-conn.html", "Canonical type-postfixed constructor FImpl_Truth_Truth_Truth_Expression : Truth.Expression * Truth.Expression ==> Truth.Expression (02_globvars.ML:380)", "\\mathtt{FImpl\\_Truth\\_Truth\\_Truth\\_Expression}"),
  ("ImplTerm",       "symbols/impl-conn.html", "Reflected Level-2 term constructor ImplTerm : Truth.Expression.Expression ==> Truth.Expression.Expression ==> Truth.Expression.Expression (05_rules.ML:237)", "\\mathtt{ImplTerm}"),
  ("TpIff",          "symbols/iff-conn.html", "Pattern constructor TpIff : Truth.Expression * Truth.Expression ==> Truth_p (typetheory.ML:721)", "\\mathtt{TpIff}"),
  ("HPIff",          "symbols/iff-conn.html", "Head symbol constructor HPIff = HP o TpIff (02_globvars.ML:246)", "\\mathtt{HPIff}"),
  ("EPIff",          "symbols/iff-conn.html", "Formula expression constructor EPIff = EInject o HPIff (02_globvars.ML:294)", "\\mathtt{EPIff}"),
  ("FIff",           "symbols/iff-conn.html", "Formula constructor FIff : Truth.Expression * Truth.Expression ==> Truth.Expression (02_globvars.ML:340)", "\\mathtt{FIff}"),
  ("FIff_Truth_Truth_Truth_Expression", "symbols/iff-conn.html", "Canonical type-postfixed constructor FIff_Truth_Truth_Truth_Expression : Truth.Expression * Truth.Expression ==> Truth.Expression (02_globvars.ML:381)", "\\mathtt{FIff\\_Truth\\_Truth\\_Truth\\_Expression}"),
  ("TpAnd",          "symbols/and-conn.html", "Pattern constructor TpAnd : Truth.Expression * Truth.Expression ==> Truth_p (typetheory.ML:722)", "\\mathtt{TpAnd}"),
  ("HPAnd",          "symbols/and-conn.html", "Head symbol constructor HPAnd = HP o TpAnd (02_globvars.ML:241)", "\\mathtt{HPAnd}"),
  ("EPAnd",          "symbols/and-conn.html", "Formula expression constructor EPAnd = EInject o HPAnd (02_globvars.ML:289)", "\\mathtt{EPAnd}"),
  ("FAnd",           "symbols/and-conn.html", "Formula constructor FAnd : Truth.Expression * Truth.Expression ==> Truth.Expression (02_globvars.ML:335)", "\\mathtt{FAnd}"),
  ("FAnd_Truth_Truth_Truth_Expression", "symbols/and-conn.html", "Canonical type-postfixed constructor FAnd_Truth_Truth_Truth_Expression : Truth.Expression * Truth.Expression ==> Truth.Expression (02_globvars.ML:382)", "\\mathtt{FAnd\\_Truth\\_Truth\\_Truth\\_Expression}"),
  ("AndTerm",        "symbols/and-conn.html", "Reflected Level-2 term constructor AndTerm : Truth.Expression.Expression ==> Truth.Expression.Expression ==> Truth.Expression.Expression (05_rules.ML:239)", "\\mathtt{AndTerm}"),
  ("TpOr",           "symbols/or-conn.html", "Pattern constructor TpOr : Truth.Expression * Truth.Expression ==> Truth_p (typetheory.ML:723)", "\\mathtt{TpOr}"),
  ("HPOr",           "symbols/or-conn.html", "Head symbol constructor HPOr = HP o TpOr (02_globvars.ML:242)", "\\mathtt{HPOr}"),
  ("EPOr",           "symbols/or-conn.html", "Formula expression constructor EPOr = EInject o HPOr (02_globvars.ML:290)", "\\mathtt{EPOr}"),
  ("FOr",            "symbols/or-conn.html", "Formula constructor FOr : Truth.Expression * Truth.Expression ==> Truth.Expression (02_globvars.ML:336)", "\\mathtt{FOr}"),
  ("FOr_Truth_Truth_Truth_Expression", "symbols/or-conn.html", "Canonical type-postfixed constructor FOr_Truth_Truth_Truth_Expression : Truth.Expression * Truth.Expression ==> Truth.Expression (02_globvars.ML:383)", "\\mathtt{FOr\\_Truth\\_Truth\\_Truth\\_Expression}"),
  ("Or_Expression",  "symbols/or-conn.html", "Reflected Level-2 term constructor Or_Expression : Truth.Expression.Expression ==> Truth.Expression.Expression ==> Truth.Expression.Expression (05_rules.ML:238)", "\\mathtt{Or\\_Expression}"),
  ("TpFora",         "symbols/forall-binder.html", "Pattern binder constructor TpFora : K_Truth_FUNEX ==> Truth_p (typetheory.ML:724)", "\\mathtt{TpFora}"),
  ("HPFora",         "symbols/forall-binder.html", "Head binder constructor HPFora = HP o TpFora : Fm_TyBound_t ==> Truth.Expre (02_globvars.ML:275)", "\\mathtt{HPFora}"),
  ("EPFora",         "symbols/forall-binder.html", "Formula binder constructor EPFora = EInject o HPFora (02_globvars.ML:321)", "\\mathtt{EPFora}"),
  ("FFora",          "symbols/forall-binder.html", "Formula binder constructor FFora : Fm_TyBound_t ==> Truth.Expression (02_globvars.ML:367)", "\\mathtt{FFora}"),
  ("FFora_FmTyBound_Truth_Expression", "symbols/forall-binder.html", "Canonical type-postfixed constructor FFora_FmTyBound_Truth_Expression : Fm_TyBound_t ==> Truth.Expression (02_globvars.ML:410)", "\\mathtt{FFora\\_FmTyBound\\_Truth\\_Expression}"),
  ("Fora",           "symbols/forall-binder.html", "Curried quantifier constructor Fora : TyVariable ==> Truth.Expression ==> Truth.Expression (02_globvars.ML:457)", "\\mathtt{Fora}"),
  ("ForaTerm",       "symbols/forall-binder.html", "Reflected Level-2 term constructor ForaTerm : TyVariable ==> Truth.Expression.Expression ==> Truth.Expression.Expression (05_rules.ML:241)", "\\mathtt{ForaTerm}"),
  ("TpExis",         "symbols/exists-binder.html", "Pattern binder constructor TpExis : K_Truth_FUNEX ==> Truth_p (typetheory.ML:725)", "\\mathtt{TpExis}"),
  ("HPExis",         "symbols/exists-binder.html", "Head binder constructor HPExis = HP o TpExis : Fm_TyBound_t ==> Truth.Expre (02_globvars.ML:276)", "\\mathtt{HPExis}"),
  ("EPExis",         "symbols/exists-binder.html", "Formula binder constructor EPExis = EInject o HPExis (02_globvars.ML:322)", "\\mathtt{EPExis}"),
  ("FExis",          "symbols/exists-binder.html", "Formula binder constructor FExis : Fm_TyBound_t ==> Truth.Expression (02_globvars.ML:368)", "\\mathtt{FExis}"),
  ("FExis_FmTyBound_Truth_Expression", "symbols/exists-binder.html", "Canonical type-postfixed constructor FExis_FmTyBound_Truth_Expression : Fm_TyBound_t ==> Truth.Expression (02_globvars.ML:411)", "\\mathtt{FExis\\_FmTyBound\\_Truth\\_Expression}"),
  ("Exis",           "symbols/exists-binder.html", "Curried quantifier constructor Exis : TyVariable ==> Truth.Expression ==> Truth.Expression (02_globvars.ML:459)", "\\mathtt{Exis}"),
  ("ExisTerm",       "symbols/exists-binder.html", "Reflected Level-2 term constructor ExisTerm : TyVariable ==> Truth.Expression.Expression ==> Truth.Expression.Expression (05_rules.ML:242)", "\\mathtt{ExisTerm}"),
  ("TpBinder",       "symbols/uniq-binder.html", "Pattern constructor of a defined formula binder TpBinder : string * K_Truth_FUNEX ==> Truth_p (typetheory.ML); at most one is TpBinder (AtMostOne, _)", "\\mathtt{TpBinder}"),
  ("HPUniq",         "symbols/uniq-binder.html", "Head binder constructor HPUniq b = HP (TpBinder (AtMostOne, b)) (02_globvars.ML)", "\\mathtt{HPUniq}"),
  ("FUniq",          "symbols/uniq-binder.html", "Formula binder constructor FUniq : Fm_TyBound_t ==> Truth.Expression (02_globvars.ML:369)", "\\mathtt{FUniq}"),
  ("FUniq_FmTyBound_Truth_Expression", "symbols/uniq-binder.html", "Canonical type-postfixed constructor FUniq_FmTyBound_Truth_Expression : Fm_TyBound_t ==> Truth.Expression (02_globvars.ML:412)", "\\mathtt{FUniq\\_FmTyBound\\_Truth\\_Expression}"),
  ("HPExisUniq",     "symbols/exists-uniq-binder.html", "Head binder constructor HPExisUniq b = HP (TpBinder (ExistsUnique, b)) (02_globvars.ML)", "\\mathtt{HPExisUniq}"),
  ("FExisUniq",      "symbols/exists-uniq-binder.html", "Formula binder constructor FExisUniq : Fm_TyBound_t ==> Truth.Expression (02_globvars.ML:370)", "\\mathtt{FExisUniq}"),
  ("FExisUniq_FmTyBound_Truth_Expression", "symbols/exists-uniq-binder.html", "Canonical type-postfixed constructor FExisUniq_FmTyBound_Truth_Expression : Fm_TyBound_t ==> Truth.Expression (02_globvars.ML:413)", "\\mathtt{FExisUniq\\_FmTyBound\\_Truth\\_Expression}"),
  ("TpIn",           "symbols/in-pred.html", "Pattern constructor TpIn : Class.Expression * Class.Expression ==> Truth_p (typetheory.ML:740)", "\\mathtt{TpIn}"),
  ("HPIn",           "symbols/in-pred.html", "Head symbol constructor HPIn = HP o TpIn (02_globvars.ML:247)", "\\mathtt{HPIn}"),
  ("FIn",            "symbols/in-pred.html", "Formula constructor FIn : Class.Expression * Class.Expression ==> Truth.Expression (02_globvars.ML:341)", "\\mathtt{FIn}"),
  ("FIn_Class_Class_Truth_Expression", "symbols/in-pred.html", "Canonical type-postfixed constructor FIn_Class_Class_Truth_Expression : Class.Expression * Class.Expression ==> Truth.Expression (02_globvars.ML:384)", "\\mathtt{FIn\\_Class\\_Class\\_Truth\\_Expression}"),
  ("HPEq",           "symbols/eq-pred.html", "Head symbol constructor HPEq = HPSymClass2 \"Eq\" (02_globvars.ML)", "\\mathtt{HPEq}"),
  ("FEq",            "symbols/eq-pred.html", "Formula constructor FEq : Class.Expression * Class.Expression ==> Truth.Expression (02_globvars.ML:338)", "\\mathtt{FEq}"),
  ("FEq_Class_Class_Truth_Expression", "symbols/eq-pred.html", "Canonical type-postfixed constructor FEq_Class_Class_Truth_Expression : Class.Expression * Class.Expression ==> Truth.Expression (02_globvars.ML:385)", "\\mathtt{FEq\\_Class\\_Class\\_Truth\\_Expression}"),
  ("HPSub",          "symbols/sub-pred.html", "Head symbol constructor HPSub = HPSymClass2 \"Sub\" (02_globvars.ML)", "\\mathtt{HPSub}"),
  ("FSub",           "symbols/sub-pred.html", "Formula constructor FSub : Class.Expression * Class.Expression ==> Truth.Expression (02_globvars.ML:339)", "\\mathtt{FSub}"),
  ("FSub_Class_Class_Truth_Expression", "symbols/sub-pred.html", "Canonical type-postfixed constructor FSub_Class_Class_Truth_Expression : Class.Expression * Class.Expression ==> Truth.Expression (02_globvars.ML:386)", "\\mathtt{FSub\\_Class\\_Class\\_Truth\\_Expression}"),
  ("HPLess",         "symbols/card-lt-pred.html", "Head symbol constructor HPLess = HPSymClass2 \"Less\" (02_globvars.ML)", "\\mathtt{HPLess}"),
  ("FLess",          "symbols/card-lt-pred.html", "Formula constructor FLess : Class.Expression * Class.Expression ==> Truth.Expression (02_globvars.ML:342)", "\\mathtt{FLess}"),
  ("FLess_Class_Class_Truth_Expression", "symbols/card-lt-pred.html", "Canonical type-postfixed constructor FLess_Class_Class_Truth_Expression : Class.Expression * Class.Expression ==> Truth.Expression (02_globvars.ML:387)", "\\mathtt{FLess\\_Class\\_Class\\_Truth\\_Expression}"),
  ("HPLessEq",       "symbols/card-leq-pred.html", "Head symbol constructor HPLessEq = HPSymClass2 \"LessEq\" (02_globvars.ML)", "\\mathtt{HPLessEq}"),
  ("FLessEq",        "symbols/card-leq-pred.html", "Formula constructor FLessEq : Class.Expression * Class.Expression ==> Truth.Expression (02_globvars.ML:343)", "\\mathtt{FLessEq}"),
  ("FLessEq_Class_Class_Truth_Expression", "symbols/card-leq-pred.html", "Canonical type-postfixed constructor FLessEq_Class_Class_Truth_Expression : Class.Expression * Class.Expression ==> Truth.Expression (02_globvars.ML:388)", "\\mathtt{FLessEq\\_Class\\_Class\\_Truth\\_Expression}"),
  ("HPSet",          "symbols/set-pred.html", "Head symbol constructor HPSet = HPSymClass1Post \"set\" (02_globvars.ML)", "\\mathtt{HPSet}"),
  ("FSet",           "symbols/set-pred.html", "Formula constructor FSet : Class.Expression ==> Truth.Expression (02_globvars.ML:347)", "\\mathtt{FSet}"),
  ("FSet_Class_Truth_Expression", "symbols/set-pred.html", "Canonical type-postfixed constructor FSet_Class_Truth_Expression : Class.Expression ==> Truth.Expression (02_globvars.ML:389)", "\\mathtt{FSet\\_Class\\_Truth\\_Expression}"),
  ("HPProper",       "symbols/proper-pred.html", "Head symbol constructor HPProper = HPSymClass1Post \"proper\" (02_globvars.ML)", "\\mathtt{HPProper}"),
  ("FProper",        "symbols/proper-pred.html", "Formula constructor FProper : Class.Expression ==> Truth.Expression (02_globvars.ML:348)", "\\mathtt{FProper}"),
  ("FProper_Class_Truth_Expression", "symbols/proper-pred.html", "Canonical type-postfixed constructor FProper_Class_Truth_Expression : Class.Expression ==> Truth.Expression (02_globvars.ML:390)", "\\mathtt{FProper\\_Class\\_Truth\\_Expression}"),
  ("HPClassPreuniverse",  "symbols/class-preuniverse-pred.html", "Head symbol constructor HPClassPreuniverse = HPSymClass1Post \"class-preuniverse\" (02_globvars.ML)", "\\mathtt{HPClassPreuniverse}"),
  ("HPClassUniverse",     "symbols/class-universe-pred.html", "Head symbol constructor HPClassUniverse = HPSymClass1Post \"class-universe\" (02_globvars.ML)", "\\mathtt{HPClassUniverse}"),
  ("HPUniverse",     "symbols/universe-pred.html", "Head symbol constructor HPUniverse = HPSymClass1Post \"universe\" (02_globvars.ML)", "\\mathtt{HPUniverse}"),
  ("FClassPreuniverse",   "symbols/class-preuniverse-pred.html", "Formula constructor FClassPreuniverse : Class.Expression ==> Truth.Expression (02_globvars.ML)", "\\mathtt{FClassPreuniverse}"),
  ("FClassUniverse",      "symbols/class-universe-pred.html", "Formula constructor FClassUniverse : Class.Expression ==> Truth.Expression (02_globvars.ML:349)", "\\mathtt{FClassUniverse}"),
  ("FUniverse",      "symbols/universe-pred.html", "Formula constructor FUniverse : Class.Expression ==> Truth.Expression (02_globvars.ML:349)", "\\mathtt{FUniverse}"),
  ("FClassPreuniverse_Class_Truth_Expression", "symbols/class-preuniverse-pred.html", "Canonical type-postfixed constructor FClassPreuniverse_Class_Truth_Expression : Class.Expression ==> Truth.Expression (02_globvars.ML)", "\\mathtt{FClassPreuniverse\\_Class\\_Truth\\_Expression}"),
  ("FClassUniverse_Class_Truth_Expression", "symbols/class-universe-pred.html", "Canonical type-postfixed constructor FClassUniverse_Class_Truth_Expression : Class.Expression ==> Truth.Expression (02_globvars.ML:391)", "\\mathtt{FClassUniverse\\_Class\\_Truth\\_Expression}"),
  ("FUniverse_Class_Truth_Expression", "symbols/universe-pred.html", "Canonical type-postfixed constructor FUniverse_Class_Truth_Expression : Class.Expression ==> Truth.Expression (02_globvars.ML:391)", "\\mathtt{FUniverse\\_Class\\_Truth\\_Expression}"),
  ("HPTrans",        "symbols/trans-pred.html", "Head symbol constructor HPTrans = HPSymClass1 \"Tr\" (02_globvars.ML)", "\\mathtt{HPTrans}"),
  ("FTrans",         "symbols/trans-pred.html", "Formula constructor FTrans : Class.Expression ==> Truth.Expression (02_globvars.ML:350)", "\\mathtt{FTrans}"),
  ("FTrans_Class_Truth_Expression", "symbols/trans-pred.html", "Canonical type-postfixed constructor FTrans_Class_Truth_Expression : Class.Expression ==> Truth.Expression (02_globvars.ML:392)", "\\mathtt{FTrans\\_Class\\_Truth\\_Expression}"),
  ("HPHereditary",   "symbols/hereditary-pred.html", "Head symbol constructor HPHereditary = HPSymClass1 \"Hereditary\" (02_globvars.ML)", "\\mathtt{HPHereditary}"),
  ("FHereditary",    "symbols/hereditary-pred.html", "Formula constructor FHereditary : Class.Expression ==> Truth.Expression (02_globvars.ML:351)", "\\mathtt{FHereditary}"),
  ("FHereditary_Class_Truth_Expression", "symbols/hereditary-pred.html", "Canonical type-postfixed constructor FHereditary_Class_Truth_Expression : Class.Expression ==> Truth.Expression (02_globvars.ML:393)", "\\mathtt{FHereditary\\_Class\\_Truth\\_Expression}"),
  ("HPPowerful",     "symbols/powerful-pred.html", "Head symbol constructor HPPowerful = HPSymClass1 \"Powerful\" (02_globvars.ML)", "\\mathtt{HPPowerful}"),
  ("FPowerful",      "symbols/powerful-pred.html", "Formula constructor FPowerful : Class.Expression ==> Truth.Expression (02_globvars.ML:352)", "\\mathtt{FPowerful}"),
  ("FPowerful_Class_Truth_Expression", "symbols/powerful-pred.html", "Canonical type-postfixed constructor FPowerful_Class_Truth_Expression : Class.Expression ==> Truth.Expression (02_globvars.ML:394)", "\\mathtt{FPowerful\\_Class\\_Truth\\_Expression}"),
  ("HPPairful",      "symbols/pairful-pred.html", "Head symbol constructor HPPairful = HPSymClass1 \"Pairful\" (02_globvars.ML)", "\\mathtt{HPPairful}"),
  ("FPairful",       "symbols/pairful-pred.html", "Formula constructor FPairful : Class.Expression ==> Truth.Expression (02_globvars.ML:353)", "\\mathtt{FPairful}"),
  ("FPairful_Class_Truth_Expression", "symbols/pairful-pred.html", "Canonical type-postfixed constructor FPairful_Class_Truth_Expression : Class.Expression ==> Truth.Expression (02_globvars.ML:395)", "\\mathtt{FPairful\\_Class\\_Truth\\_Expression}"),
  ("HPTight",        "symbols/tight-pred.html", "Head symbol constructor HPTight = HPSymClass1 \"Tight\" (02_globvars.ML)", "\\mathtt{HPTight}"),
  ("FTight",         "symbols/tight-pred.html", "Formula constructor FTight : Class.Expression ==> Truth.Expression (02_globvars.ML:354)", "\\mathtt{FTight}"),
  ("FTight_Class_Truth_Expression", "symbols/tight-pred.html", "Canonical type-postfixed constructor FTight_Class_Truth_Expression : Class.Expression ==> Truth.Expression (02_globvars.ML:396)", "\\mathtt{FTight\\_Class\\_Truth\\_Expression}"),
  ("HPInd",          "symbols/ind-pred.html", "Head symbol constructor HPInd = HPSymClass1 \"Ind\" (02_globvars.ML)", "\\mathtt{HPInd}"),
  ("FInd",           "symbols/ind-pred.html", "Formula constructor FInd : Class.Expression ==> Truth.Expression (02_globvars.ML:355)", "\\mathtt{FInd}"),
  ("FInd_Class_Truth_Expression", "symbols/ind-pred.html", "Canonical type-postfixed constructor FInd_Class_Truth_Expression : Class.Expression ==> Truth.Expression (02_globvars.ML:397)", "\\mathtt{FInd\\_Class\\_Truth\\_Expression}"),
  ("HPOrd",          "symbols/ord-pred.html", "Head symbol constructor HPOrd = HPSymClass1 \"Ord\" (02_globvars.ML)", "\\mathtt{HPOrd}"),
  ("FOrd",           "symbols/ord-pred.html", "Formula constructor FOrd : Class.Expression ==> Truth.Expression (02_globvars.ML:356)", "\\mathtt{FOrd}"),
  ("FOrd_Class_Truth_Expression", "symbols/ord-pred.html", "Canonical type-postfixed constructor FOrd_Class_Truth_Expression : Class.Expression ==> Truth.Expression (02_globvars.ML:398)", "\\mathtt{FOrd\\_Class\\_Truth\\_Expression}"),
  ("HPCard",         "symbols/card-pred.html", "Head symbol constructor HPCard = HPSymClass1 \"Card\" (02_globvars.ML)", "\\mathtt{HPCard}"),
  ("FCard",          "symbols/card-pred.html", "Formula constructor FCard : Class.Expression ==> Truth.Expression (02_globvars.ML:357)", "\\mathtt{FCard}"),
  ("FCard_Class_Truth_Expression", "symbols/card-pred.html", "Canonical type-postfixed constructor FCard_Class_Truth_Expression : Class.Expression ==> Truth.Expression (02_globvars.ML:399)", "\\mathtt{FCard\\_Class\\_Truth\\_Expression}"),
  ("HPSingleton",    "symbols/singleton-pred.html", "Head symbol constructor HPSingleton = HPSymClass1Post \"singleton\" (02_globvars.ML)", "\\mathtt{HPSingleton}"),
  ("FSingleton",     "symbols/singleton-pred.html", "Formula constructor FSingleton : Class.Expression ==> Truth.Expression (02_globvars.ML:358)", "\\mathtt{FSingleton}"),
  ("FSingleton_Class_Truth_Expression", "symbols/singleton-pred.html", "Canonical type-postfixed constructor FSingleton_Class_Truth_Expression : Class.Expression ==> Truth.Expression (02_globvars.ML:400)", "\\mathtt{FSingleton\\_Class\\_Truth\\_Expression}"),
  ("HPFlat",         "symbols/flat-pred.html", "Head symbol constructor HPFlat = HPSymClass1Post \"flat proper values\" (02_globvars.ML)", "\\mathtt{HPFlat}"),
  ("FFlat",          "symbols/flat-pred.html", "Formula constructor FFlat : Class.Expression ==> Truth.Expression (02_globvars.ML:359)", "\\mathtt{FFlat}"),
  ("FFlat_Class_Truth_Expression", "symbols/flat-pred.html", "Canonical type-postfixed constructor FFlat_Class_Truth_Expression : Class.Expression ==> Truth.Expression (02_globvars.ML:401)", "\\mathtt{FFlat\\_Class\\_Truth\\_Expression}"),
  ("HPConcentrated", "symbols/concentrated-pred.html", "Head symbol constructor HPConcentrated = HPSymClass1Post \"concentrated set values\" (02_globvars.ML)", "\\mathtt{HPConcentrated}"),
  ("FConcentrated",  "symbols/concentrated-pred.html", "Formula constructor FConcentrated : Class.Expression ==> Truth.Expression (02_globvars.ML:360)", "\\mathtt{FConcentrated}"),
  ("FConcentrated_Class_Truth_Expression", "symbols/concentrated-pred.html", "Canonical type-postfixed constructor FConcentrated_Class_Truth_Expression : Class.Expression ==> Truth.Expression (02_globvars.ML:402)", "\\mathtt{FConcentrated\\_Class\\_Truth\\_Expression}"),
  ("HPFamily",       "symbols/family-pred.html", "Head symbol constructor HPFamily = HPSymClass1Post \"family\" (02_globvars.ML)", "\\mathtt{HPFamily}"),
  ("FFamily",        "symbols/family-pred.html", "Formula constructor FFamily : Class.Expression ==> Truth.Expression (02_globvars.ML:361)", "\\mathtt{FFamily}"),
  ("FFamily_Class_Truth_Expression", "symbols/family-pred.html", "Canonical type-postfixed constructor FFamily_Class_Truth_Expression : Class.Expression ==> Truth.Expression (02_globvars.ML:403)", "\\mathtt{FFamily\\_Class\\_Truth\\_Expression}"),
  ("HPSetValued",    "symbols/set-valued-pred.html", "Head symbol constructor HPSetValued = HPSymClass1Post \"set-valued\" (02_globvars.ML)", "\\mathtt{HPSetValued}"),
  ("FSetValued",     "symbols/set-valued-pred.html", "Formula constructor FSetValued : Class.Expression ==> Truth.Expression (02_globvars.ML:362)", "\\mathtt{FSetValued}"),
  ("FSetValued_Class_Truth_Expression", "symbols/set-valued-pred.html", "Canonical type-postfixed constructor FSetValued_Class_Truth_Expression : Class.Expression ==> Truth.Expression (02_globvars.ML:404)", "\\mathtt{FSetValued\\_Class\\_Truth\\_Expression}"),
  ("HPClassFunc",    "symbols/class-func-pred.html", "Head symbol constructor HPClassFunc = HPSymClass1Post \"class-function\" (02_globvars.ML)", "\\mathtt{HPClassFunc}"),
  ("FClassFunc",     "symbols/class-func-pred.html", "Formula constructor FClassFunc : Class.Expression ==> Truth.Expression (02_globvars.ML:363)", "\\mathtt{FClassFunc}"),
  ("FClassFunc_Class_Truth_Expression", "symbols/class-func-pred.html", "Canonical type-postfixed constructor FClassFunc_Class_Truth_Expression : Class.Expression ==> Truth.Expression (02_globvars.ML:405)", "\\mathtt{FClassFunc\\_Class\\_Truth\\_Expression}"),
  ("HPInjective",    "symbols/injective-pred.html", "Head symbol constructor HPInjective = HPSymClass1Post \"injective\" (02_globvars.ML)", "\\mathtt{HPInjective}"),
  ("FInjective",     "symbols/injective-pred.html", "Formula constructor FInjective : Class.Expression ==> Truth.Expression (02_globvars.ML:364)", "\\mathtt{FInjective}"),
  ("FInjective_Class_Truth_Expression", "symbols/injective-pred.html", "Canonical type-postfixed constructor FInjective_Class_Truth_Expression : Class.Expression ==> Truth.Expression (02_globvars.ML:406)", "\\mathtt{FInjective\\_Class\\_Truth\\_Expression}"),
  ("HPFunc",         "symbols/func-pred.html", "Head symbol constructor HPFunc = HPSymClass1Post \"function\" (02_globvars.ML)", "\\mathtt{HPFunc}"),
  ("FFunc",          "symbols/func-pred.html", "Formula constructor FFunc : Class.Expression ==> Truth.Expression (02_globvars.ML:365)", "\\mathtt{FFunc}"),
  ("FFunc_Class_Truth_Expression", "symbols/func-pred.html", "Canonical type-postfixed constructor FFunc_Class_Truth_Expression : Class.Expression ==> Truth.Expression (02_globvars.ML:407)", "\\mathtt{FFunc\\_Class\\_Truth\\_Expression}"),
  ("TpHolds",        "symbols/turnstile-derivability.html", "Pattern constructor TpHolds : Stmt.Expression ==> Truth_p (typetheory.ML:772)", "\\mathtt{TpHolds}"),
  ("HPHolds",        "symbols/turnstile-derivability.html", "Head symbol constructor HPHolds = HP o TpHolds (02_globvars.ML:279)", "\\mathtt{HPHolds}"),
  ("FHolds",         "symbols/turnstile-derivability.html", "Formula constructor FHolds : Stmt.Expression ==> Truth.Expression (02_globvars.ML:371)", "\\mathtt{FHolds}"),
  ("FHolds_Stmt_Truth_Expression", "symbols/turnstile-derivability.html", "Canonical type-postfixed constructor FHolds_Stmt_Truth_Expression : Stmt.Expression ==> Truth.Expression (02_globvars.ML:414)", "\\mathtt{FHolds\\_Stmt\\_Truth\\_Expression}"),
  ("TpFFI",          "symbols/ffi-pred.html", "Pattern constructor TpFFI : Large.Term.Expression * Large.Term.Expression * Variable.Expression ==> Truth_p (takes (where_in, with_what, instead_of), typetheory.ML:798)", "\\mathtt{TpFFI}"),
  ("HPFFI",          "symbols/ffi-pred.html", "Head symbol constructor HPFFI = HP o TpFFI : Large.Term.Expression * Large.Term.Expression * Variable.Expression ==> Truth.Expre (02_globvars.ML:278)", "\\mathtt{HPFFI}"),
  ("FFFI",           "symbols/ffi-pred.html", "Formula constructor FFFI = Fm_id o EInject o HPFFI : Large.Term.Expression * Large.Term.Expression * Variable.Expression ==> Fm (02_globvars.ML:370)", "\\mathtt{FFFI}"),
  ("FFFI_LargeTerm_LargeTerm_Variable_Truth_Expression", "symbols/ffi-pred.html", "Canonical type-postfixed constructor FFFI_LargeTerm_LargeTerm_Variable_Truth_Expression (02_globvars.ML:411)", "\\mathtt{FFFI\\_LargeTerm\\_LargeTerm\\_Variable\\_Truth\\_Expression}"),
  ("FFFI_Term_Variable_Term_Truth_Expression", "symbols/ffi-pred.html", "Surface-order 3-argument constructor FFFI_Term_Variable_Term_Truth_Expression (t, x, phi) = FFFI (phi, t, x) : Large.Term.Expression * Variable.Expression * Large.Term.Expression ==> Fm (02_globvars.ML:414)", "\\mathtt{FFFI\\_Term\\_Variable\\_Term\\_Truth\\_Expression}"),
  ("TpIFV",          "symbols/ifv-pred.html", "Pattern constructor TpIFV : Variable.Expression * Large_Term.Expression ==> Truth_p (typetheory.ML:806)", "\\mathtt{TpIFV}"),
  ("HPIFV",          "symbols/ifv-pred.html", "Head symbol constructor HPIFV = HP o TpIFV (02_globvars.ML:281)", "\\mathtt{HPIFV}"),
  ("FIFV",           "symbols/ifv-pred.html", "Formula constructor FIFV (02_globvars.ML:373)", "\\mathtt{FIFV}"),
  ("FIFV_Variable_LargeTerm_Truth_Expression", "symbols/ifv-pred.html", "Canonical type-postfixed constructor FIFV_Variable_LargeTerm_Truth_Expression (02_globvars.ML:416)", "\\mathtt{FIFV\\_Variable\\_LargeTerm\\_Truth\\_Expression}"),
  ("TpCtxIFV",       "symbols/ifv-pred.html", "Pattern constructor TpCtxIFV : Variable.Expression * Large.Obj.Expression ==> Truth_p (typetheory.ML:809)", "\\mathtt{TpCtxIFV}"),
  ("HPCtxIFV",       "symbols/ifv-pred.html", "Head symbol constructor HPCtxIFV = HP o TpCtxIFV (02_globvars.ML:282)", "\\mathtt{HPCtxIFV}"),
  ("FCtxIFV",        "symbols/ifv-pred.html", "Formula constructor FCtxIFV (02_globvars.ML:374)", "\\mathtt{FCtxIFV}"),
  ("FCtxIFV_Variable_LargeObj_Truth_Expression", "symbols/ifv-pred.html", "Canonical type-postfixed constructor FCtxIFV_Variable_LargeObj_Truth_Expression (02_globvars.ML:417)", "\\mathtt{FCtxIFV\\_Variable\\_LargeObj\\_Truth\\_Expression}"),
  ("ApStmt",         "symbols/stmt-sort.html", "Pattern constructor ApStmt : Theory.Expression * Ctx.Expression * Truth.Expression.Expression ==> Stmt_p (typetheory.ML:819)", "\\mathtt{ApStmt}"),
  ("AStmt_Expression", "symbols/stmt-sort.html", "Statement expression constructor AStmt_Expression = EInject o HA o ApStmt (05_rules.ML:52)", "\\mathtt{AStmt\\_Expression}"),
  ("Stmt_Expression", "symbols/stmt-sort.html", "Curried statement expression constructor Stmt_Expression (05_rules.ML:55)", "\\mathtt{Stmt\\_Expression}"),
  ("IpTau",          "symbols/theory-tau.html", "Theory constant constructor IpTau : Theory_p (typetheory.ML)", "\\mathtt{IpTau}"),
  ("IpFau",          "symbols/theory-fau.html", "Theory constant constructor IpFau : Theory_p (typetheory.ML)", "\\mathtt{IpFau}"),
  ("IpEau",          "symbols/theory-eau.html", "Theory constant constructor IpEau : Theory_p (typetheory.ML)", "\\mathtt{IpEau}"),
  ("IpWau",          "symbols/theory-wau.html", "Theory constant constructor IpWau : Theory_p (typetheory.ML)", "\\mathtt{IpWau}"),
  ("OpClass",        "symbols/class-type.html", "Conglomerate type constructor OpClass : Huge_Col_p (TClass = EInject(HHI(OpClass)))", "\\mathtt{OpClass}"),
  ("UTruth",         "symbols/bool-sort.html", "Type constructor UTruth (TTruth = hugf UTruth)", "\\mathtt{UTruth}"),
  ("UType",          "symbols/type-sort.html", "Universe of conglomerate types constructor UType (TType = hugf UType)", "\\mathtt{UType}"),
  ("UTerm",          "symbols/lcewip-sort.html", "Polymorphic syntactic term sort constructor UTerm (TTerm = hugf UTerm)", "\\mathtt{UTerm}"),
  ("UVariable",      "symbols/variable-sort.html", "Variable sort constructor UVariable (TVariable = hugf UVariable)", "\\mathtt{UVariable}"),
  ("UName",          "symbols/name-sort.html", "Name sort constructor UName (TName = hugf UName)", "\\mathtt{UName}"),
  ("UExpression",    "symbols/expression-sort.html", "Parameterized expression sort constructor UExpression : Huge_Col.Expression ==> Constructors", "\\mathtt{UExpression}"),
  ("UBinaryProduct", "symbols/prod-type.html", "Binary product type constructor UBinaryProduct (typetheory.ML)", "\\mathtt{UBinaryProduct}"),
  ("UUnit",          "symbols/unit-type.html", "Unit type constructor UUnit (typetheory.ML)", "\\mathtt{UUnit}"),
  ("UVoid",          "symbols/void-type.html", "Void type constructor UVoid (typetheory.ML)", "\\mathtt{UVoid}")
];

fun lookup_word_symbol w =
  let
    fun find [] = NONE
      | find ((sym, href, title, ltx) :: rest) =
          if sym = w then SOME (href, title, ltx)
          else find rest
  in
    case find word_symbols of
        SOME r => SOME r
      | NONE =>
          find ast_ctor_word_symbols
  end;

(* Operator/UTF-8 symbol lookup table ordered by longest match first *)
(* [WHY] one table for all generators (#8097): html_common.ML shared_utf8_operators *)
val utf8_operators = shared_utf8_operators;

(* Shared match_prefix_list, brace_kind, scan_brace_kind, and brace_kind_meta
   are provided by html_common.ML. *)

val hyphenated_words = [
  "concentrated set values",
  "flat proper values",
  "ClassTerm.FFI", "Fm.FFI",
  "ClassTerm.IFV", "Ctx.IFV", "Fm.IFV",
  "ClassTerm.FV", "Ctx.FV", "Fm.FV",
  s_if_dep, "class-preuniverse", "class-universe", "class-function", "class-injection", "semi-singleton", "set-valued", s_te, st1, st2, s_i_sigma_1, s_sigma_1
];

fun resolve_sym_href base_href href =
  if String.isPrefix "#" href then base_href ^ href
  else
    let val rel_root = if String.isPrefix "../" base_href then "../" else ""
    in rel_root ^ href end;

fun match_hyphenated _ _ [] = NONE
  | match_hyphenated s i (hw :: rest) =
      let
        val hlen = String.size hw
        val slen = String.size s
        val after_ok =
          if i + hlen >= slen then true
          else
            let val c = String.sub(s, i + hlen)
            in not (Char.isAlphaNum c orelse c = #"_") end
      in
        if i + hlen <= slen andalso String.substring(s, i, hlen) = hw andalso after_ok then
          SOME (hlen, hw)
        else
          match_hyphenated s i rest
      end;

datatype square_kind =
    SquareStoredType
  | SquareSubst
  | SquareList
  | SquareImage
  | SquareDelim;

fun scan_square_kind s j len depth has_at has_slash has_comma is_image =
  if j >= len then
    if has_at then SquareStoredType
    else if has_slash then SquareSubst
    else if has_comma then SquareList
    else if is_image then SquareImage
    else SquareDelim
  else
    let val c = String.sub(s, j)
    in
      if c = #"<" then
        let
          fun skip_tag k =
            if k >= len then len
            else if String.sub(s, k) = #">" then k + 1
            else skip_tag (k + 1)
        in
          scan_square_kind s (skip_tag (j + 1)) len depth has_at has_slash has_comma is_image
        end
      else if c = c_esc then
        let
          fun skip_ansi k =
            if k >= len then len
            else if String.sub(s, k) = #"m" then k + 1
            else skip_ansi (k + 1)
        in
          scan_square_kind s (skip_ansi (j + 1)) len depth has_at has_slash has_comma is_image
        end
      else if c = #"[" then
        scan_square_kind s (j + 1) len (depth + 1) has_at has_slash has_comma is_image
      else if c = #"]" then
        if depth = 0 then
          if has_at then SquareStoredType
          else if has_slash then SquareSubst
          else if has_comma then SquareList
          else if is_image then SquareImage
          else SquareDelim
        else
          scan_square_kind s (j + 1) len (depth - 1) has_at has_slash has_comma is_image
      else if c = #"@" andalso depth = 0 then
        scan_square_kind s (j + 1) len depth true has_slash has_comma is_image
      else if c = #"/" andalso depth = 0 then
        scan_square_kind s (j + 1) len depth has_at true has_comma is_image
      else if (c = #"," orelse c = #";") andalso depth = 0 then
        scan_square_kind s (j + 1) len depth has_at has_slash true is_image
      else
        scan_square_kind s (j + 1) len depth has_at has_slash has_comma is_image
    end;

fun check_is_image s i =
  let
    fun skip_rev_ws_and_tags k =
      if k < 0 then NONE
      else
        let val ch = String.sub(s, k)
        in
          if ch = #">" then
            let
              fun skip_rev_tag m =
                if m < 0 then NONE
                else if String.sub(s, m) = #"<" then skip_rev_ws_and_tags (m - 1)
                else skip_rev_tag (m - 1)
            in
              skip_rev_tag (k - 1)
            end
          else if ch = #"m" then
            let
              fun check_ansi m =
                if m < 0 then NONE
                else
                  let val c = String.sub(s, m)
                  in
                    if c = #"[" andalso m > 0 andalso String.sub(s, m - 1) = c_esc then
                      SOME (m - 1)
                    else if Char.isDigit c orelse c = #";" then
                      check_ansi (m - 1)
                    else
                      NONE
                  end
            in
              case check_ansi (k - 1) of
                  SOME esc_idx => skip_rev_ws_and_tags (esc_idx - 1)
                | NONE => SOME ch
            end
          else if ch = #" " orelse ch = #"\t" orelse ch = #"\n" orelse ch = #"\r" then
            skip_rev_ws_and_tags (k - 1)
          else
            SOME ch
        end
  in
    case skip_rev_ws_and_tags (i - 1) of
        SOME ch => (Char.isAlphaNum ch orelse ch = #")")
      | NONE => false
  end;

fun square_kind_meta SquareStoredType =
      ("symbols/stored-type-brackets.html",
       "Left stored-type annotation bracket [ ... @ ... ] (TyVariable / Stored AST Type)",
       "[",
       "Right stored-type annotation bracket [ ... @ ... ] (TyVariable / Stored AST Type)",
       "]")
  (* [WHY] 2026-12-09 (operator: punctuation pages were "ridiculous"): a bracket links to the
     construct it belongs to (substitution, relational image, stored type); the brackets of a
     list carry no meaning of their own and are plain text (empty href). *)
  | square_kind_meta SquareSubst =
      ("symbols/implicit-substitution.html",
       "Left substitution bracket [t/x]",
       "[",
       "Right substitution bracket [t/x]",
       "]")
  | square_kind_meta SquareList =
      ("",
       "Left context / judgment list bracket [",
       "[",
       "Right context / judgment list bracket ]",
       "]")
  | square_kind_meta SquareImage =
      ("symbols/image-op.html",
       ("Left relational image bracket f[A] (" ^ nameMKTD1 ^ " head: CpSymbol \"Image\")"),
       "[",
       ("Right relational image bracket f[A] (" ^ nameMKTD1 ^ " head: CpSymbol \"Image\")"),
       "]")
  | square_kind_meta SquareDelim =
      ("",
       "Left square bracket [",
       "[",
       "Right square bracket ]",
       "]");

(* Uses shared strip_html_tags from html_common.ML (HtmlCommon.strip_html_tags) *)

fun infer_variable_sort (plain: string) (w: string) : string =
  if String.isSubstring ("(" ^ w ^ ":Ctx") plain then "context variable"
  else if String.isSubstring ("(" ^ w ^ ":Class)") plain then "class variable"
  else if w = g_math_bold_small_alpha orelse w = g_math_bold_small_beta orelse w = g_math_bold_small_gamma orelse
     w = g_math_bold_small_phi orelse w = g_math_bold_small_psi orelse w = g_math_bold_small_chi orelse
     String.isSubstring ("(" ^ w ^ ":Fm)") plain then
    "formula variable"
  else if String.isSubstring ("(" ^ w ^ ":Name)") plain orelse
          String.isSubstring ("(" ^ w ^ ":Variable)") plain orelse
          String.isSubstring (g_left_white_curly_bracket ^ w ^ g_right_white_curly_bracket) plain orelse
          String.isSubstring ("IFV(" ^ w ^ ",") plain orelse
          String.isSubstring ("," ^ w ^ ",") plain orelse
          String.isSubstring ("," ^ w ^ ",(") plain then
    "variable-name variable"
  else if String.isSubstring ("(" ^ w ^ ":Class.Expression)") plain orelse w = "k" then
    "class expression variable"
  else if String.isSubstring ("(" ^ w ^ ":Type)") plain orelse
          String.isSubstring ("NFV(" ^ w ^ ",") plain orelse
          String.isSubstring (":" ^ w ^ ".Expression)") plain orelse
          String.isSubstring ((":" ^ g_math_left_white_square_bracket) ^ w ^ (g_math_right_white_square_bracket ^ ")")) plain then
    "type variable"
  else if w = s_te orelse w = "T_e" orelse String.isSubstring ("(" ^ w ^ (":Bool" ^ g_rightwards_arrow ^ "Type)")) plain then
    "type-family variable"
  else if w = st1 orelse w = st2 orelse w = "t1" orelse w = "t2" then
    "branch term variable"
  else if w = "t" orelse String.isSubstring ("(" ^ w ^ ":eval(") plain then
    "term expression variable"
  else if w = g_math_script_cap_w orelse String.isSubstring ("(" ^ w ^ ":Theory)") plain then
    "theory variable"
  else if String.isSubstring ("(" ^ w ^ ":Bool)") plain then
    "boolean variable"
  else
    "class variable";

fun is_binder_operator_pat (pat: string) : bool =
  pat = g_for_all orelse pat = g_there_exists orelse pat = (g_there_exists ^ "!") orelse pat = "!" orelse
  pat = g_greek_cap_sigma orelse pat = g_greek_cap_pi orelse pat = g_greek_small_lamda orelse
  pat = g_greek_small_iota orelse pat = g_greek_small_tau orelse pat = g_greek_small_epsilon orelse pat = g_greek_small_kappa orelse
  pat = "forall" orelse pat = "exists" orelse pat = "exists!" orelse
  pat = "Sigma" orelse pat = "Pi" orelse pat = "fn" orelse pat = "lambda" orelse
  pat = "iota" orelse pat = "tau" orelse pat = "eps" orelse pat = "epsilon" orelse pat = "kappa";

fun is_variable_href (href: string) : bool =
  href = "symbols/variables.html" orelse
  href = "symbols/formula-metavariables.html" orelse
  href = "symbols/theory-wau.html";

fun compute_var_tooltip (plain: string) (span_stack: string list) (in_binder_head: bool) (w: string) : string =
  let
    val vsort = infer_variable_sort plain w
    val is_bound_color =
      List.exists (fn cls => String.isSubstring "ansi-light-yellow" cls orelse String.isSubstring "ansi-yellow" cls) span_stack
    val is_bound = is_bound_color orelse in_binder_head
    val prefix = if is_bound then "Bound " else "Free "
    val suffix = if in_binder_head then " (binder)" else ""
  in
    prefix ^ vsort ^ " " ^ w ^ suffix
  end;

(* Algorithmically linkify all symbols and types inside ANSI-HTML formula strings *)
fun linkify_unicode_html_base base_href s =
  let
    val len = String.size s
    val plain = strip_html_tags s
    fun find_char ch j =
      if j >= len then len
      else if String.sub(s, j) = ch then j + 1
      else find_char ch (j + 1)

    fun read_ident j =
      if j >= len then j
      else
        let val c = String.sub(s, j)
        in
          if Char.isAlphaNum c orelse c = #"_" then read_ident (j + 1)
          else j
        end

    (* [WHY] an empty href is punctuation that belongs to no symbol: plain text (2026-12-09) *)
    fun wrap_link "" _ txt = txt
      | wrap_link href title txt =
      htAA [htAttr "href" (resolve_sym_href base_href href), htAttr "class" "sym-link", htAttr "title" (str_replace ">" "&gt;" (str_replace "\"" "&quot;" title))] txt

    fun update_span_stack tag stack =
      if String.isPrefix "<span" tag then
        tag :: stack
      else if String.isPrefix "</span" tag then
        (case stack of _ :: r => r | [] => [])
      else stack

    fun loop i bstack sstack span_stack in_binder_head acc =
      if i >= len then String.concat (List.rev acc)
      else
        let val c = String.sub(s, i)
        in
          if c = #"<" then
            let
              val next_i = find_char #">" (i + 1)
              val tag = String.substring(s, i, next_i - i)
              val span_stack' = update_span_stack tag span_stack
            in
              loop next_i bstack sstack span_stack' in_binder_head (tag :: acc)
            end
          else if c = #"&" then
            let val next_i = find_char #";" (i + 1)
            in loop next_i bstack sstack span_stack in_binder_head (String.substring(s, i, next_i - i) :: acc) end
          else if c = #"{" then
            let
              val bkind = scan_brace_kind s (i + 1) len 0 false false
              val (href, title, _, _, _) = brace_kind_meta bkind
              val is_compr = (case bkind of BraceComprehension => true | _ => false)
            in
              loop (i + 1) (bkind :: bstack) sstack span_stack is_compr (wrap_link href title "{" :: acc)
            end
          else if c = #"}" then
            let
              val (bkind, rest_stack) =
                case bstack of
                    k :: r => (k, r)
                  | [] => (BraceComprehension, [])
              val (href, title, _, _, _) = brace_kind_meta bkind
            in
              loop (i + 1) rest_stack sstack span_stack false (wrap_link href title "}" :: acc)
            end
          else if c = #"|" then
            let
              val (href, title) =
                case bstack of
                    BraceComprehension :: _ =>
                      ("symbols/class-comprehension.html",
                       ("Class comprehension separator | in { x | " ^ g_greek_kai_symbol ^ " } (AST constructor: CpKappa, binder)"))
                  | _ =>
                      ("symbols/card-op.html",
                       "Cardinality / equinumerosity |C| (AST constructor: CpSymbol Cardinality, functional symbol)")
            in
              loop (i + 1) bstack sstack span_stack false (wrap_link href title "|" :: acc)
            end
          else if c = #"[" andalso i + 1 < len andalso String.sub(s, i + 1) = #"]" then
            loop (i + 2) bstack sstack span_stack false
              (wrap_link "symbols/empty-list-const.html" "Empty hypothesis context []" "[]" :: acc)
          else if c = #"[" then
            let
              val in_blue = List.exists (fn tag => String.isSubstring "blue" tag) span_stack
              val is_img = check_is_image s i
              val skind = scan_square_kind s (i + 1) len 0 false false false is_img
              val final_skind = if in_blue then SquareStoredType else skind
              val (href, open_title, _, _, _) = square_kind_meta final_skind
            in
              loop (i + 1) bstack (final_skind :: sstack) span_stack false (wrap_link href open_title "[" :: acc)
            end
          else if c = #"]" then
            let
              val (skind, rest_sstack) =
                case sstack of
                    k :: r => (k, r)
                  | [] => (SquareDelim, [])
              val (href, _, _, close_title, _) = square_kind_meta skind
            in
              loop (i + 1) bstack rest_sstack span_stack false (wrap_link href close_title "]" :: acc)
            end
          else if Char.isAlpha c orelse c = #"_" then
            case match_hyphenated s i hyphenated_words of
                SOME (hlen, hw) =>
                  (case lookup_word_symbol hw of
                       SOME (href, title, _) =>
                         let
                           val final_title =
                             if is_variable_href href then
                               compute_var_tooltip plain span_stack in_binder_head hw
                             else title
                         in
                           loop (i + hlen) bstack sstack span_stack false (wrap_link href final_title hw :: acc)
                         end
                     | NONE => loop (i + hlen) bstack sstack span_stack false (hw :: acc))
              | NONE =>
                  let
                    val next_i = read_ident (i + 1)
                    val word = String.substring(s, i, next_i - i)
                    val next_binder_head = (word = "let")
                  in
                    case lookup_word_symbol word of
                        SOME (href, title, _) =>
                          let
                            val final_title =
                              if is_variable_href href then
                                compute_var_tooltip plain span_stack in_binder_head word
                              else title
                          in
                            loop next_i bstack sstack span_stack next_binder_head (wrap_link href final_title word :: acc)
                          end
                      | NONE => loop next_i bstack sstack span_stack next_binder_head (word :: acc)
                  end
          else
            case match_prefix_list s i utf8_operators of
                SOME (plen, pat, href, title, _) =>
                  let
                    val final_title =
                      if is_variable_href href then
                        compute_var_tooltip plain span_stack in_binder_head pat
                      else title
                    val next_binder_head =
                      if is_binder_operator_pat pat then true
                      else if pat = "(" andalso in_binder_head then true
                      else false
                  in
                    loop (i + plen) bstack sstack span_stack next_binder_head (wrap_link href final_title pat :: acc)
                  end
              | NONE =>
                  let
                    val keep_binder = (c = #" ") andalso in_binder_head
                  in
                    loop (i + 1) bstack sstack span_stack keep_binder (String.str c :: acc)
                  end
        end
  in
    loop 0 [] [] [] false []
  end;

val linkify_unicode_html = linkify_unicode_html_base "";

fun is_ansii_binary_infix_op pat =
  pat = g_logical_and (* /\ *)
  orelse pat = g_logical_or (* \/ *)
  orelse pat = (g_em_dash ^ g_rightwards_arrow) (* --> *)
  orelse pat = ("-" ^ g_rightwards_arrow) (* --> *)
  orelse pat = g_long_rightwards_arrow (* --> *)
  orelse pat = g_rightwards_double_arrow (* --> *)
  orelse pat = g_leftwards_double_arrow (* <-- *)
  orelse pat = g_long_leftwards_double_arrow (* <-- *)
  orelse pat = (g_em_dash ^ g_leftwards_arrow_from_bar) (* <-- *)
  orelse pat = (g_leftwards_arrow_from_bar ^ "-") (* <-- *)
  orelse pat = (g_leftwards_arrow ^ g_rightwards_arrow) (* <--> *)
  orelse pat = g_long_left_right_arrow (* <--> *)
  orelse pat = g_left_right_double_arrow (* <--> *)
  orelse pat = g_left_right_arrow (* <-> *)
  orelse pat = g_rightwards_arrow (* -> *)
  orelse pat = g_leftwards_arrow_from_bar (* <- *)
  orelse pat = g_multiplication_sign (* * *)
  orelse pat = g_subset_of_or_equal_to (* c= *)
  orelse pat = g_identical_to (* === *)
  orelse pat = g_not_equal_to (* != *)
  orelse pat = g_precedes_above_single_line_equals_sign (* =<= *)
  orelse pat = g_precedes (* <= *)
  orelse pat = g_union (* u+ *)
  orelse pat = g_intersection (* n+ *)
  orelse pat = g_proportion (* :: *)
  orelse pat = g_long_rightwards_double_arrow_from_bar (* ==> *)
  orelse pat = g_rightwards_arrow_from_bar (* |-> *)
  orelse pat = g_ring_operator; 

fun unicode_op_to_ansii pat =
  if pat = s_code then "^code"
  else if pat = g_proportion then " :: "
  else if pat = g_long_rightwards_double_arrow_from_bar then " ==> "
  else if pat = g_rightwards_arrow_from_bar then " |-> "
  else if pat = g_ring_operator then " o "
  else if pat = (g_greek_small_mu ^ "_Variable") then "mu_Variable"
  else if pat = (g_greek_small_mu ^ "_Nat") then "mu_Nat"
  else if pat = (g_greek_small_mu ^ "_A") then "mu_A"
  else if pat = (g_greek_small_mu ^ "_" ^ g_greek_small_rho) then "mu_rho"
  else if pat = (g_there_exists ^ "!") then "exists!"
  else if pat = g_math_sans_serif_italic_cap_t orelse pat = g_math_sans_serif_italic_small_j orelse pat = g_math_script_cap_t then "Tau"
  else if pat = g_math_sans_serif_italic_cap_f orelse pat = g_script_cap_f then "Fau"
  else if pat = g_math_sans_serif_italic_cap_e orelse pat = g_script_cap_e then "Eau"
  else if pat = g_math_sans_serif_italic_cap_w orelse pat = g_math_script_cap_w then "W"
  else if pat = g_math_script_cap_v then "V"
  else if pat = g_math_script_cap_p then "Power"
  else if pat = g_math_bold_small_alpha then "alpha"
  else if pat = g_math_bold_small_beta then "beta"
  else if pat = g_math_bold_small_gamma then "gamma"
  else if pat = g_math_bold_small_delta then "delta"
  else if pat = g_math_bold_small_phi then "phi"
  else if pat = g_math_bold_small_psi then "psi"
  else if pat = g_math_bold_small_chi then "chi"
  else if pat = g_math_left_white_square_bracket then "[| "
  else if pat = g_math_right_white_square_bracket then " |]"
  else if pat = g_left_white_curly_bracket then "{| "
  else if pat = g_right_white_curly_bracket then " |}"
  else if pat = g_z_notation_left_image_bracket then "(|| "
  else if pat = g_z_notation_right_image_bracket then " ||)"
  else if pat = g_math_left_double_angle_bracket then "<< "
  else if pat = g_math_right_double_angle_bracket then " >>"
  else if pat = g_single_left_pointing_angle_quotation_mark then "<| "
  else if pat = g_single_right_pointing_angle_quotation_mark then " |>"
  else if pat = g_math_left_angle_bracket then "<"
  else if pat = g_math_right_angle_bracket then ">"
  else if pat = g_rightwards_arrow_with_hook then "Emb"
  else if pat = g_math_double_struck_digit_one then "Unit"
  else if pat = g_math_double_struck_digit_zero then "Void"
  else if pat = (g_leftwards_arrow ^ g_rightwards_arrow) orelse pat = g_long_left_right_arrow orelse pat = g_left_right_double_arrow then " <--> "
  else if pat = (g_em_dash ^ g_rightwards_arrow) orelse pat = ("-" ^ g_rightwards_arrow) orelse pat = g_long_rightwards_arrow orelse pat = g_rightwards_double_arrow then " --> "
  else if pat = g_leftwards_double_arrow orelse pat = g_long_leftwards_double_arrow orelse pat = (g_em_dash ^ g_leftwards_arrow_from_bar) orelse pat = (g_leftwards_arrow_from_bar ^ "-") then " <-- "
  else if pat = g_left_right_arrow then " <-> "
  else if pat = g_rightwards_arrow then " -> "
  else if pat = g_leftwards_arrow_from_bar then " <- "
  else if pat = g_multiplication_sign then " * "
  else if pat = g_logical_and then " /\\ "
  else if pat = g_logical_or then " \\/ "
  else if pat = g_up_tack then "F"
  else if pat = g_down_tack then "T"
  else if pat = g_for_all then "forall"
  else if pat = g_there_exists then "exists"
  else if pat = g_element_of then " in "
  else if pat = g_not_an_element_of then " notin "
  else if pat = g_subset_of_or_equal_to then " c= "
  else if pat = g_empty_set then "EmptySet"
  else if pat = g_n_ary_union then "Union"
  else if pat = g_n_ary_intersection then "Inter"
  else if pat = g_union then " u+ "
  else if pat = g_intersection then " n+ "
  else if pat = g_right_tack orelse pat = g_assertion then "|-"
  else if pat = (g_box_drawings_light_horizontal ^ g_box_drawings_light_horizontal ^ g_box_drawings_light_horizontal) then " --- "
  else if pat = g_precedes_above_single_line_equals_sign then " =<= "
  else if pat = g_precedes then " <= "
  else if pat = g_identical_to then " === "
  else if pat = g_not_equal_to then " != "
  else if pat = g_greek_cap_gamma then "Gamma"
  else if pat = g_greek_cap_sigma then "Sigma"
  else if pat = g_greek_cap_pi then "Pi"
  else if pat = g_greek_small_lamda then "fn"
  else if pat = g_greek_small_iota then "iota"
  else if pat = g_greek_small_tau then "tau"
  else if pat = g_greek_small_epsilon then "eps"
  else if pat = g_greek_small_kappa then "kappa"
  else if pat = g_greek_small_omega then "omega"
  else if pat = g_greek_small_rho then "rho"
  else if pat = g_not_sign then "~"
  else pat;

fun word_to_ansii w =
  if w = s_if_dep then "if_dep"
  else if w = s_te then "T_e"
  else if w = st1 then "t_1"
  else if w = st2 then "t_2"
  else if w = s_i_sigma_1 then "ISigma_1"
  else if w = s_sigma_1 then "Sigma_1"
  else w;

val ansii_replacements : (string * string) list = [
  (s_if_dep, "if_dep"),
  (s_te, "T_e"),
  (st1, "t_1"),
  (st2, "t_2"),
  (s_code, "^code"),
  (s_i_sigma_1, "ISigma_1"),
  (s_sigma_1, "Sigma_1"),
  ((g_greek_small_mu ^ "_Variable"), "mu_Variable"),
  ((g_greek_small_mu ^ "_Nat"), "mu_Nat"),
  ((g_greek_small_mu ^ "_A"), "mu_A"),
  ((g_greek_small_mu ^ "_" ^ g_greek_small_rho), "mu_rho"),
  ((g_greek_small_mu ^ "^val_" ^ g_greek_small_rho), "mu_val_rho"),
  (("Val_" ^ g_greek_small_rho), "Val_rho"),
  ((g_there_exists ^ "! "), "exists!"),
  ((g_there_exists ^ "!"), "exists!"),
  (g_proportion, " :: "),
  (g_long_rightwards_double_arrow_from_bar, " ==> "),
  (g_rightwards_arrow_from_bar, " |-> "),
  (g_ring_operator, " o "),
  ((g_em_dash ^ g_rightwards_arrow), " --> "),
  (("-" ^ g_rightwards_arrow), " --> "),
  (g_long_rightwards_arrow, " --> "),
  (g_rightwards_double_arrow, " --> "),
  (g_leftwards_double_arrow, " <-- "),
  (g_long_leftwards_double_arrow, " <-- "),
  ((g_em_dash ^ g_leftwards_arrow_from_bar), " <-- "),
  ((g_leftwards_arrow_from_bar ^ "-"), " <-- "),
  ((g_leftwards_arrow ^ g_rightwards_arrow), " <--> "),
  (g_long_left_right_arrow, " <--> "),
  (g_left_right_double_arrow, " <--> "),
  (g_left_right_arrow, " <-> "),
  (g_rightwards_arrow, " -> "),
  (g_leftwards_arrow_from_bar, " <- "),
  (g_rightwards_arrow_with_hook, "Emb"),
  (g_math_double_struck_digit_one, "Unit"),
  (g_math_double_struck_digit_zero, "Void"),
  (g_math_sans_serif_italic_cap_t, "Tau"),
  (g_math_sans_serif_italic_cap_t, "Tau"),
  (g_math_script_cap_t, "Tau"),
  (g_math_sans_serif_italic_cap_f, "Fau"),
  (g_script_cap_f, "Fau"),
  (g_math_sans_serif_italic_cap_e, "Eau"),
  (g_script_cap_e, "Eau"),
  (g_math_sans_serif_italic_cap_w, "W"),
  (g_math_script_cap_w, "W"),
  (g_math_script_cap_v, "V"),
  (g_math_script_cap_p, "Power"),
  (g_math_bold_small_alpha, "alpha"),
  (g_math_bold_small_beta, "beta"),
  (g_math_bold_small_gamma, "gamma"),
  (g_math_bold_small_delta, "delta"),
  (g_math_bold_small_phi, "phi"),
  (g_math_bold_small_psi, "psi"),
  (g_math_bold_small_chi, "chi"),
  (g_math_left_white_square_bracket, "[| "),
  (g_math_right_white_square_bracket, " |]"),
  (g_left_white_curly_bracket, "{| "),
  (g_right_white_curly_bracket, " |}"),
  (g_z_notation_left_image_bracket, "(|| "),
  (g_z_notation_right_image_bracket, " ||)"),
  (g_math_left_double_angle_bracket, "<< "),
  (g_math_right_double_angle_bracket, " >>"),
  (g_single_left_pointing_angle_quotation_mark, "<| "),
  (g_single_right_pointing_angle_quotation_mark, " |>"),
  (g_math_left_angle_bracket, "<"),
  (g_math_right_angle_bracket, ">"),
  (g_multiplication_sign, " * "),
  (g_logical_and, " /\\ "),
  (g_logical_or, " \\/ "),
  (g_up_tack, "F"),
  (g_down_tack, "T"),
  ((g_for_all ^ " "), "forall"),
  (g_for_all, "forall"),
  ((g_there_exists ^ " "), "exists"),
  (g_there_exists, "exists"),
  ((" " ^ g_element_of ^ " "), " in "),
  ((" " ^ g_element_of), " in "),
  ((g_element_of ^ " "), " in "),
  (g_element_of, " in "),
  ((" " ^ g_not_an_element_of ^ " "), " notin "),
  ((" " ^ g_not_an_element_of), " notin "),
  ((g_not_an_element_of ^ " "), " notin "),
  (g_not_an_element_of, " notin "),
  (g_subset_of_or_equal_to, " c= "),
  (g_empty_set, "EmptySet"),
  (g_n_ary_union, "Union"),
  (g_n_ary_intersection, "Inter"),
  (g_union, " u+ "),
  (g_intersection, " n+ "),
  (g_right_tack, "|-"),
  (g_assertion, "|-"),
  ((" " ^ g_box_drawings_light_horizontal ^ g_box_drawings_light_horizontal ^ g_box_drawings_light_horizontal ^ " "), " --- "),
  ((g_box_drawings_light_horizontal ^ g_box_drawings_light_horizontal ^ g_box_drawings_light_horizontal), "---"),
  (g_precedes_above_single_line_equals_sign, " =<= "),
  (g_precedes, " < "),
  (g_identical_to, " === "),
  (g_not_equal_to, " != "),
  (g_greek_cap_gamma, "Gamma"),
  ((g_greek_cap_sigma ^ " "), "Sigma"),
  (g_greek_cap_sigma, "Sigma"),
  ((g_greek_cap_pi ^ " "), "Pi"),
  (g_greek_cap_pi, "Pi"),
  ((g_greek_small_lamda ^ " "), "fn"),
  (g_greek_small_lamda, "fn"),
  ((g_greek_small_iota ^ " "), "iota"),
  (g_greek_small_iota, "iota"),
  ((g_greek_small_tau ^ " "), "tau"),
  (g_greek_small_tau, "tau"),
  ((g_greek_small_epsilon ^ " "), "eps"),
  (g_greek_small_epsilon, "eps"),
  ((g_greek_small_kappa ^ " "), "kappa"),
  (g_greek_small_kappa, "kappa"),
  (g_greek_small_omega, "omega"),
  (g_greek_small_rho, "rho"),
  (g_not_sign, "~")
];

fun collapse_double_spaces s =
  if String.isSubstring "  " s then
    collapse_double_spaces (str_replace "  " " " s)
  else s;

fun unicode_str_to_ansii s =
  let
    val replaced = List.foldl (fn ((pat, rep), acc) => str_replace pat rep acc) s ansii_replacements
  in
    collapse_double_spaces replaced
  end;

(* Algorithmically linkify all symbols and types inside ANSI-HTML formula strings as ASCII tokens *)
fun linkify_ansii_html_base base_href s =
  let
    val len = String.size s
    val plain = strip_html_tags s
    fun find_char ch j =
      if j >= len then len
      else if String.sub(s, j) = ch then j + 1
      else find_char ch (j + 1)

    fun read_ident j =
      if j >= len then j
      else
        let val c = String.sub(s, j)
        in
          if Char.isAlphaNum c orelse c = #"_" then read_ident (j + 1)
          else j
        end

    fun wrap_link "" _ txt = html_escape txt
      | wrap_link href title txt =
      htAA [htAttr "href" (resolve_sym_href base_href href), htAttr "class" "sym-link", htAttr "title" (str_replace ">" "&gt;" (str_replace "\"" "&quot;" title))] (html_escape txt)

    fun update_span_stack tag stack =
      if String.isPrefix "<span" tag then
        tag :: stack
      else if String.isPrefix "</span" tag then
        (case stack of _ :: r => r | [] => [])
      else stack

    fun loop i bstack sstack span_stack in_binder_head acc =
      if i >= len then String.concat (List.rev acc)
      else
        let val c = String.sub(s, i)
        in
          if c = #"<" then
            let
              val next_i = find_char #">" (i + 1)
              val tag = String.substring(s, i, next_i - i)
              val span_stack' = update_span_stack tag span_stack
            in
              loop next_i bstack sstack span_stack' in_binder_head (tag :: acc)
            end
          else if c = #"&" then
            let val next_i = find_char #";" (i + 1)
            in loop next_i bstack sstack span_stack in_binder_head (String.substring(s, i, next_i - i) :: acc) end
          else if c = #"{" then
            let
              val bkind = scan_brace_kind s (i + 1) len 0 false false
              val (href, title, _, _, _) = brace_kind_meta bkind
              val is_compr = (case bkind of BraceComprehension => true | _ => false)
            in
              loop (i + 1) (bkind :: bstack) sstack span_stack is_compr (wrap_link href title "{" :: acc)
            end
          else if c = #"}" then
            let
              val (bkind, rest_stack) =
                case bstack of
                    k :: r => (k, r)
                  | [] => (BraceComprehension, [])
              val (href, title, _, _, _) = brace_kind_meta bkind
            in
              loop (i + 1) rest_stack sstack span_stack false (wrap_link href title "}" :: acc)
            end
          else if c = #"|" andalso i + 1 < len andalso String.sub(s, i + 1) = #"]" then
            loop (i + 2) bstack sstack span_stack false
              (wrap_link "symbols/antiquotation.html" "Right antiquotation bracket (Constructor: EAnti)" " |]" :: acc)
          else if c = #"|" then
            let
              val (href, title) =
                case bstack of
                    BraceComprehension :: _ =>
                      ("symbols/class-comprehension.html",
                       "Class comprehension separator | in { x | phi } (AST constructor: CpKappa, binder)")
                  | _ =>
                      ("symbols/card-op.html",
                       "Cardinality / equinumerosity |C| (AST constructor: CpSymbol Cardinality, functional symbol)")
            in
              loop (i + 1) bstack sstack span_stack false (wrap_link href title "|" :: acc)
            end
          else if c = #"[" andalso i + 1 < len andalso String.sub(s, i + 1) = #"|" then
            loop (i + 2) bstack sstack span_stack false
              (wrap_link "symbols/antiquotation.html" "Left antiquotation bracket (Constructor: EAnti)" "[| " :: acc)
          else if c = #"[" andalso i + 1 < len andalso String.sub(s, i + 1) = #"]" then
            loop (i + 2) bstack sstack span_stack false
              (wrap_link "symbols/empty-list-const.html" "Empty hypothesis context []" "[]" :: acc)
          else if c = #"[" then
            let
              val in_blue = List.exists (fn tag => String.isSubstring "blue" tag) span_stack
              val is_img = check_is_image s i
              val skind = scan_square_kind s (i + 1) len 0 false false false is_img
              val final_skind = if in_blue then SquareStoredType else skind
              val (href, open_title, _, _, _) = square_kind_meta final_skind
            in
              loop (i + 1) bstack (final_skind :: sstack) span_stack false (wrap_link href open_title "[" :: acc)
            end
          else if c = #"]" then
            let
              val (skind, rest_sstack) =
                case sstack of
                    k :: r => (k, r)
                  | [] => (SquareDelim, [])
              val (href, _, _, close_title, _) = square_kind_meta skind
            in
              loop (i + 1) bstack rest_sstack span_stack false (wrap_link href close_title "]" :: acc)
            end
          else if Char.isAlpha c orelse c = #"_" then
            case match_hyphenated s i hyphenated_words of
                SOME (hlen, hw) =>
                  (case lookup_word_symbol hw of
                       SOME (href, title, _) =>
                         let
                           val final_title =
                             if is_variable_href href then
                               compute_var_tooltip plain span_stack in_binder_head hw
                             else title
                         in
                           loop (i + hlen) bstack sstack span_stack false (wrap_link href final_title (word_to_ansii hw) :: acc)
                         end
                     | NONE => loop (i + hlen) bstack sstack span_stack false (html_escape (word_to_ansii hw) :: acc))
              | NONE =>
                  let
                    val next_i = read_ident (i + 1)
                    val word = String.substring(s, i, next_i - i)
                    val next_binder_head = (word = "let")
                    fun skip_sp j =
                      if j < len andalso String.sub(s, j) = #" " then skip_sp (j + 1)
                      else j
                    val next_i' =
                      if is_binder_operator_pat word then skip_sp next_i
                      else next_i
                  in
                    case lookup_word_symbol word of
                        SOME (href, title, _) =>
                          let
                            val final_title =
                              if is_variable_href href then
                                compute_var_tooltip plain span_stack in_binder_head word
                              else title
                          in
                            loop next_i' bstack sstack span_stack next_binder_head (wrap_link href final_title (word_to_ansii word) :: acc)
                          end
                      | NONE => loop next_i' bstack sstack span_stack next_binder_head (html_escape (word_to_ansii word) :: acc)
                  end
          else
            case match_prefix_list s i utf8_operators of
                SOME (plen, pat, href, title, _) =>
                  let
                    val final_title =
                      if is_variable_href href then
                        compute_var_tooltip plain span_stack in_binder_head pat
                      else title
                    val next_binder_head =
                      if is_binder_operator_pat pat then true
                      else if pat = "(" andalso in_binder_head then true
                      else false
                    fun skip_sp j =
                      if j < len andalso String.sub(s, j) = #" " then skip_sp (j + 1)
                      else j
                    val (rep_txt, next_i) =
                      if pat = g_element_of orelse pat = g_not_an_element_of then
                        let
                          val op_word = if pat = g_element_of then "in" else "notin"
                          val skip_next = (i + plen < len andalso String.sub(s, i + plen) = #" ")
                          val next_idx = if skip_next then i + plen + 1 else i + plen
                        in
                          (" " ^ op_word ^ " ", next_idx)
                        end
                      else if is_ansii_binary_infix_op pat then
                        let
                          val op_word = trim_spaces (unicode_op_to_ansii pat)
                          val skip_next = (i + plen < len andalso String.sub(s, i + plen) = #" ")
                          val next_idx = if skip_next then i + plen + 1 else i + plen
                        in
                          (" " ^ op_word ^ " ", next_idx)
                        end
                      else if is_binder_operator_pat pat then
                        let
                          val next_idx = skip_sp (i + plen)
                        in
                          (unicode_op_to_ansii pat, next_idx)
                        end
                      else
                        (unicode_op_to_ansii pat, i + plen)
                    val acc' =
                      if pat = g_element_of orelse pat = g_not_an_element_of orelse is_ansii_binary_infix_op pat then
                        case acc of
                            " " :: rest => rest
                          | _ => acc
                      else acc
                  in
                    loop next_i bstack sstack span_stack next_binder_head (wrap_link href final_title rep_txt :: acc')
                  end
              | NONE =>
                  let
                    val keep_binder = (c = #" ") andalso in_binder_head
                  in
                    loop (i + 1) bstack sstack span_stack keep_binder (String.str c :: acc)
                  end
        end
  in
    loop 0 [] [] [] false []
  end;

val linkify_ansii_html = linkify_ansii_html_base "";

(* Algorithmically convert plain formula string into MathJax LaTeX with \href links *)
val utf8_non_link_latex : (string * string) list = [];

fun match_non_link_latex _ _ [] = NONE
  | match_non_link_latex s i ((pat, ltx) :: rest) =
      let
        val plen = String.size pat
        val slen = String.size s
      in
        if i + plen <= slen andalso String.substring(s, i, plen) = pat then
          SOME (plen, ltx)
        else
          match_non_link_latex s i rest
      end;

fun to_latex_linked_base base_href raw_s =
  let
    val s = raw_s
    val len = String.size s
    fun match_prefix pref i =
      let val plen = String.size pref
      in i + plen <= len andalso String.substring(s, i, plen) = pref end
    val latex_color_codes = [
      ((g_esc ^ "[1;30m"), "#94a3b8"),
      ((g_esc ^ "[1;31m"), "#f87171"),
      ((g_esc ^ "[1;32m"), "#4ade80"),
      ((g_esc ^ "[1;33m"), "#fbbf24"),
      ((g_esc ^ "[1;34m"), "#60a5fa"),
      ((g_esc ^ "[1;35m"), "#e879f9"),
      ((g_esc ^ "[1;36m"), "#22d3ee"),
      ((g_esc ^ "[1;37m"), "#ffffff"),
      ((g_esc ^ "[0;30m"), "#94a3b8"),
      ((g_esc ^ "[0;31m"), "#fca5a5"),
      ((g_esc ^ "[0;32m"), "#86efac"),
      ((g_esc ^ "[0;33m"), "#fde047"),
      ((g_esc ^ "[0;34m"), "#93c5fd"),
      ((g_esc ^ "[0;35m"), "#f0abfc"),
      ((g_esc ^ "[0;36m"), "#67e8f9"),
      ((g_esc ^ "[0;37m"), "#f8fafc"),
      ((g_esc ^ "[0;90m"), "#94a3b8"),
      ((g_esc ^ "[0;91m"), "#fca5a5"),
      ((g_esc ^ "[0;92m"), "#86efac"),
      ((g_esc ^ "[0;93m"), "#fef08a"),
      ((g_esc ^ "[0;94m"), "#93c5fd"),
      ((g_esc ^ "[0;95m"), "#f0abfc"),
      ((g_esc ^ "[0;96m"), "#a5f3fc"),
      ((g_esc ^ "[0;97m"), "#f8fafc"),
      ((g_esc ^ "[1;90m"), "#94a3b8"),
      ((g_esc ^ "[1;91m"), "#f87171"),
      ((g_esc ^ "[1;92m"), "#4ade80"),
      ((g_esc ^ "[1;93m"), "#fbbf24"),
      ((g_esc ^ "[1;94m"), "#60a5fa"),
      ((g_esc ^ "[1;95m"), "#e879f9"),
      ((g_esc ^ "[1;96m"), "#22d3ee"),
      ((g_esc ^ "[1;97m"), "#ffffff")
    ]
    fun find_color_code i [] = NONE
      | find_color_code i ((code, hex) :: rest) =
          if match_prefix code i then SOME (String.size code, hex)
          else find_color_code i rest
    fun skip_esc i =
      if i >= len then i
      else if String.sub(s, i) = #"m" then i + 1
      else skip_esc (i + 1)
    fun read_ident j =
      if j >= len then j
      else
        let val c = String.sub(s, j)
        in
          if Char.isAlphaNum c orelse c = #"_" then read_ident (j + 1)
          else j
        end
    fun wrap_href _ "" ltx = ltx
      | wrap_href _ href ltx =
      let val url = resolve_sym_href base_href href
      in
        "\\href{" ^ url ^ "}{" ^ ltx ^ "} "
      end
    fun wrap_plain _ ltx = ltx
    fun loop i bstack sstack cur_color acc =
      if i >= len then String.concat (List.rev acc)
      else if match_prefix (g_esc ^ "[0m") i then
        loop (i + 4) bstack sstack NONE acc
      else if String.sub(s, i) = c_esc then
        (case find_color_code i latex_color_codes of
             SOME (clen, hex) => loop (i + clen) bstack sstack (SOME hex) acc
           | NONE => loop (skip_esc (i + 1)) bstack sstack cur_color acc)
      else if String.sub(s, i) = #"\r" then
        loop (i + 1) bstack sstack cur_color acc
      else
        let val c = String.sub(s, i)
        in
          if c = #"{" then
            let
              val bkind = scan_brace_kind s (i + 1) len 0 false false
              val (href, _, open_ltx, _, _) = brace_kind_meta bkind
            in
              loop (i + 1) (bkind :: bstack) sstack cur_color (wrap_href cur_color href open_ltx :: acc)
            end
          else if c = #"}" then
            let
              val (bkind, rest_stack) =
                case bstack of
                    k :: r => (k, r)
                  | [] => (BraceComprehension, [])
              val (href, _, _, _, close_ltx) = brace_kind_meta bkind
            in
              loop (i + 1) rest_stack sstack cur_color (wrap_href cur_color href close_ltx :: acc)
            end
          else if c = #"|" then
            let
              val (href, bar_ltx) =
                case bstack of
                    BraceComprehension :: _ => ("symbols/class-comprehension.html", " \\mid ")
                  | _ => ("symbols/card-op.html", " \\mid ")
            in
              loop (i + 1) bstack sstack cur_color (wrap_href cur_color href bar_ltx :: acc)
            end
          else if c = #"[" andalso i + 1 < len andalso String.sub(s, i + 1) = #"]" then
            loop (i + 2) bstack sstack cur_color (wrap_href cur_color "symbols/empty-list-const.html" "[\\,]" :: acc)
          else if c = #"[" then
            let
              val in_blue = case cur_color of SOME "#60a5fa" => true | SOME "#93c5fd" => true | _ => false
              val is_img = if in_blue then false else check_is_image s i
              val skind = scan_square_kind s (i + 1) len 0 false false false is_img
              val final_skind = if in_blue then SquareStoredType else skind
              val (href, _, open_ltx, _, _) = square_kind_meta final_skind
            in
              loop (i + 1) bstack (final_skind :: sstack) cur_color (wrap_href cur_color href open_ltx :: acc)
            end
          else if c = #"]" then
            let
              val (skind, rest_sstack) =
                case sstack of
                    k :: r => (k, r)
                  | [] => (SquareDelim, [])
              val (href, _, _, _, close_ltx) = square_kind_meta skind
            in
              loop (i + 1) bstack rest_sstack cur_color (wrap_href cur_color href close_ltx :: acc)
            end
          else if Char.isAlpha c orelse c = #"_" then
            case match_hyphenated s i hyphenated_words of
                SOME (hlen, hw) =>
                  (case lookup_word_symbol hw of
                       SOME (href, _, ltx) => loop (i + hlen) bstack sstack cur_color (wrap_href cur_color href ltx :: acc)
                     | NONE => loop (i + hlen) bstack sstack cur_color (wrap_plain cur_color hw :: acc))
              | NONE =>
                  let
                    val next_i = read_ident (i + 1)
                    val word = String.substring(s, i, next_i - i)
                  in
                    case lookup_word_symbol word of
                        SOME (href, _, ltx) => loop next_i bstack sstack cur_color (wrap_href cur_color href ltx :: acc)
                      | NONE =>
                          let val escaped_word = str_replace "_" "\\_" word
                          in loop next_i bstack sstack cur_color (wrap_plain cur_color escaped_word :: acc) end
                  end
          else
            case match_non_link_latex s i utf8_non_link_latex of
                SOME (plen, ltx) => loop (i + plen) bstack sstack cur_color (wrap_plain cur_color ltx :: acc)
              | NONE =>
                  case match_prefix_list s i utf8_operators of
                      SOME (plen, _, href, _, ltx) =>
                        loop (i + plen) bstack sstack cur_color (wrap_href cur_color href ltx :: acc)
                    | NONE =>
                        let
                          val ltx_char =
                            case c of
                                #"{" => wrap_plain cur_color "\\{"
                              | #"}" => wrap_plain cur_color "\\}"
                              | #"_" => wrap_plain cur_color "\\_"
                              | #"|" => wrap_plain cur_color " \\mid "
                              | #"&" => wrap_plain cur_color "\\&"
                              | #"%" => wrap_plain cur_color "\\%"
                              | #"#" => wrap_plain cur_color "\\#"
                              | #" " => "~"
                              | #"\n" => "\n"
                              | #"\t" => "\t"
                              | _    => wrap_plain cur_color (String.str c)
                        in
                          loop (i + 1) bstack sstack cur_color (ltx_char :: acc)
                        end
        end
  in
    loop 0 [] [] NONE []
  end;

val to_latex_linked = to_latex_linked_base "";

(* Generate deterministic ML label slug from entry title/number *)
fun string_to_slug raw =
  let
    val s = clean_plain_text raw
    val chars = String.explode s
    fun step ([], acc, _) = String.implode (List.rev acc)
      | step (c :: cs, acc, prev_dash) =
          if Char.isAlphaNum c then
            step (cs, Char.toLower c :: acc, false)
          else if prev_dash orelse List.null acc then
            step (cs, acc, true)
          else
            step (cs, #"-" :: acc, true)
    val slug0 = step (chars, [], true)
    val n = String.size slug0
  in
    if n > 0 andalso String.sub(slug0, n - 1) = #"-" then
      String.substring(slug0, 0, n - 1)
    else slug0
  end;

fun title_to_ml_label title =
  "label-" ^ string_to_slug title;

fun badge_class status =
  let
    val clean = clean_plain_text status
  in
    if String.isSubstring "Theorem" clean then "badge-theorem"
    else if String.isSubstring "Rule" clean then "badge-rule"
    else if String.isSubstring "Definition" clean then "badge-def"
    else if String.isSubstring "Statement" clean then "badge-stmt"
    else "badge-axiom"
  end;

fun pad2 (n: int) : string =
  if n < 10 then "0" ^ Int.toString n else Int.toString n;

val sec1_count = List.length (allPropEntriesU ());
val sec2_count = List.length (allPredEntriesU ());
val sec3_count = List.length (allClassEntriesU ());
val sec4_count = List.length (allMetaEntriesU ());
val sec5_count = List.length (allIncompletenessEntriesU ());
val total_entry_count = sec1_count + sec2_count + sec3_count + sec4_count + sec5_count;
val total_entry_count_str = Int.toString total_entry_count;

fun sec_first_num (s: int) : string = Int.toString s ^ "." ^ pad2 1;
fun sec_last_num (s: int, c: int) : string = Int.toString s ^ "." ^ pad2 c;

val sec1_range_plain = sec_first_num 1 ^ "-" ^ sec_last_num (1, sec1_count);
val sec2_range_plain = sec_first_num 2 ^ "-" ^ sec_last_num (2, sec2_count);
val sec3_range_plain = sec_first_num 3 ^ "-" ^ sec_last_num (3, sec3_count);
val sec4_range_plain = sec_first_num 4 ^ "-" ^ sec_last_num (4, sec4_count);
val sec5_range_plain = sec_first_num 5 ^ "-" ^ sec_last_num (5, sec5_count);
val full_range_plain = sec_first_num 1 ^ "-" ^ sec_last_num (5, sec5_count);

val sec1_range_html = sec_first_num 1 ^ "&ndash;" ^ sec_last_num (1, sec1_count);
val sec2_range_html = sec_first_num 2 ^ "&ndash;" ^ sec_last_num (2, sec2_count);
val sec3_range_html = sec_first_num 3 ^ "&ndash;" ^ sec_last_num (3, sec3_count);
val sec4_range_html = sec_first_num 4 ^ "&ndash;" ^ sec_last_num (4, sec4_count);
val sec5_range_html = sec_first_num 5 ^ "&ndash;" ^ sec_last_num (5, sec5_count);
val full_range_html = sec_first_num 1 ^ "&ndash;" ^ sec_last_num (5, sec5_count);

(* Binder certificates take a formula body as a schematic argument. The indexed
   presentation has the suffix _binder; the certificate uses its shorter name. *)
fun definition_schema_entry name =
  (String.isSuffix "_binder" name andalso KernelDefinitions.is_binder_definition
    (String.substring (name, 0, size name - size "_binder"))) orelse
  (KernelDefinitions.is_registered name andalso Option.isSome
    (KernelDefinitions.def_unchecked_assumption (KernelDefinitions.lookup_cert name)));

fun sort_to_status name (s: Entry_Sort) : string =
  case s of
      YAxm => "Axiom"
    | YDef => if definition_schema_entry name then "Definition Schema" else "Definition"
    | YThm => "Theorem"
    | YRul => "Inference Rule"
    | YEmp => "Statement";

(* [WHY] "Verified" is earned, not assigned by entry sort: an entry is Verified only when its linked
   kernel witness proves exactly the entry formula, (F, [] |- formula). Until 2026-11-25 every YThm
   entry was labelled Verified unconditionally. *)
(* [WHY] The proof terms come from types/entry_proofs.ML, where each one is a typed Thm value
   checked against its entry when the library loads; this file only prints them. *)
datatype witness_check = WitnessProves | WitnessDiffers | NoWitness;

val raw_kernel_witness = EntryProofs.raw_witness;
val entry_formula = EntryProofs.entry_formula;

fun check_witness (ename: string) : witness_check =
  case EntryProofs.check_witness ename of
      EntryProofs.WitnessProves => WitnessProves
    | EntryProofs.WitnessStatesOther => WitnessDiffers
    | EntryProofs.NoWitness => NoWitness;

(* Only a witness that proves the displayed statement is shown as its proof (proof term, axioms and
   definitions used, node count). *)
val lookup_thm_kernel_witness = EntryProofs.witness;

(* The status of an entry: one rule for all entries, in types/entry_proofs.ML. *)
fun sort_to_proof_for_entry (ename: string, _: string, _: Entry_Sort) : string =
  EntryProofs.status ename;

fun with_show_types (flag: bool) (f: unit -> string) : string =
  let
    val prev = !show_types
    val _ = show_types := flag
    val res = (f ()) handle _ => ""
    val _ = show_types := prev
  in
    res
  end;

(* Typing colons (p:Bool), (A:Type), (C:Class) must always be rendered as ':' and never replaced by membership *)
fun wrap_binder_colons s = s;

(* If a side condition is trivial (true / \Top / top / T), it is a direct equivalent
   of an absent side condition, so it may not be displayed across ASCII, Unicode, LaTeX. *)
val doNotDisplayTrivialSideConditions = ref true;

fun is_trivial_side_condition (sc: string) : bool =
  let
    val s = String.concat (String.tokens (fn c => c = #" " orelse c = #"\t" orelse c = #"\n" orelse c = #"\r") (clean_plain_text sc))
  in
    s = "" orelse s = g_down_tack orelse s = "true" orelse s = "True" orelse s = "TRUE"
    orelse s = "Top" orelse s = "top" orelse s = "TOP" orelse s = "T"
    orelse s = "\\top" orelse s = "\\Top"
  end;

(* Algorithmically separate Typing Judgements [(x:Name), (phi:Fm)] from Propositional Side Conditions *)
fun extract_rule_judgements_and_side (rname: string, scl: SideCond list) : (string * string) =
  let
    fun add_uniq x acc =
      let val cx = clean_plain_text x
      in
        if cx = "" orelse List.exists (fn y => clean_plain_text y = cx) acc then acc
        else acc @ [x]
      end
    fun step (sc, (jacc, pacc)) =
      case sc of
          varIsOf tupl2 =>
            (add_uniq (varIsOf_fu tupl2) jacc, pacc)
        | termIsOf tupl2 =>
            (add_uniq (termIsOf_fu tupl2) jacc, pacc)
        | FFI (evt, evX, evx, evphi) =>
            let
              val str_t   = Class.Expression.Expression.dStr dStr_init evt
              val str_X   = Huge.Col.Expression.dStr dStr_init evX
              val str_x   = Variable.Expression.dStr dStr_init evx
              val str_phi = Truth.Expression.Expression.dStr dStr_init evphi
              val js = [
                termIsOfstr (str_t, str_X ^ ".Expression"),
                termIsOfstr (str_X, "Type"),
                varIsOfstr (str_x, "Variable"),
                termIsOfstr (str_phi, "Fm")
              ]
              val jacc' = List.foldl (fn (j, a) => add_uniq j a) jacc js
            in
              (jacc', pacc @ [FFI_fu (evt, evX, evx, evphi)])
            end
        | NFV (evX, evx, evbeta) =>
            let
              val str_X     = Huge.Col.Expression.dStr dStr_init evX
              val str_x     = Variable.Expression.dStr dStr_init evx
              val str_alpha = Truth.Expression.Expression.dStr dStr_init (EVar GlobVar.valpha)
              val str_beta  = Truth.Expression.Expression.dStr dStr_init evbeta
              val js = [
                termIsOfstr (str_X, "Type"),
                varIsOfstr (str_x, "Variable"),
                termIsOfstr (str_alpha, "Fm"),
                termIsOfstr (str_beta, "Fm")
              ]
              val jacc' = List.foldl (fn (j, a) => add_uniq j a) jacc js
            in
              (jacc', pacc @ [NFV_fu (evX, evx, evbeta)])
            end
        | CondFm _ => (jacc, pacc @ [SideCond_dStr sc])
        | TransferableProof => (jacc, pacc @ [SideCond_dStr sc])
    val (j_from_scl, p_from_scl) = List.foldl step ([], []) scl
    val j_final =
      if not (List.null j_from_scl) then j_from_scl
      else if rname = "MP" then
        let
          val str_a = Truth.Expression.Expression.dStr dStr_init (EVar GlobVar.valpha)
          val str_b = Truth.Expression.Expression.dStr dStr_init (EVar GlobVar.vbeta)
        in
          [termIsOfstr (str_a, "Fm"), termIsOfstr (str_b, "Fm")]
        end
      else if rname = "Gen" then
        let
          val str_x = Variable.Expression.dStr dStr_init (EVar GlobVar.vx)
          val str_X = Huge.Col.Expression.dStr dStr_init (EVar GlobVar.vX)
          val str_a = Truth.Expression.Expression.dStr dStr_init (EVar GlobVar.valpha)
        in
          [varIsOfstr (str_x, "Variable"), termIsOfstr (str_X, "Type"), termIsOfstr (str_a, "Fm")]
        end
      else []
    val judgements_str =
      if List.null j_final then ""
      else "[" ^ String.concatWith ", " j_final ^ "]"
    val prop_side_str =
      if List.null p_from_scl then g_down_tack
      else String.concatWith (" " ^ g_logical_and ^ " ") p_from_scl
  in
    (judgements_str, prop_side_str)
  end;

fun extract_fm_free_judgements (raw_fm: string) : string =
  let
    val c_fm = clean_plain_text raw_fm
    val candidates = [
      (g_math_bold_small_alpha, ("(" ^ g_math_bold_small_alpha ^ ":"), ("(" ^ g_math_bold_small_alpha ^ ":Fm)")),
      (g_math_bold_small_beta, ("(" ^ g_math_bold_small_beta ^ ":"), ("(" ^ g_math_bold_small_beta ^ ":Fm)")),
      (g_math_bold_small_gamma, ("(" ^ g_math_bold_small_gamma ^ ":"), ("(" ^ g_math_bold_small_gamma ^ ":Fm)")),
      (g_math_bold_small_phi, ("(" ^ g_math_bold_small_phi ^ ":"), ("(" ^ g_math_bold_small_phi ^ ":Fm)")),
      (g_math_bold_small_psi, ("(" ^ g_math_bold_small_psi ^ ":"), ("(" ^ g_math_bold_small_psi ^ ":Fm)")),
      ((g_left_white_curly_bracket ^ "x" ^ g_right_white_curly_bracket), "(x:", "(x:Name)"),
      ((g_left_white_curly_bracket ^ "v" ^ g_right_white_curly_bracket), "(v:", "(v:Name)")
    ]
    val found =
      List.foldl (fn ((tok, bnd, jstr), acc) =>
        if String.isSubstring tok c_fm andalso not (String.isSubstring bnd c_fm) then
          acc @ [jstr]
        else acc
      ) [] candidates
  in
    if List.null found then ""
    else "[" ^ String.concatWith ", " found ^ "]"
  end;

(* Single formula-retrieving function from the SML kernel AST (foundations.ML / entries.ML).
   Retrieves the display formula (show_types=false), the typing judgements list, the propositional side condition,
   and the explicit typed SML Kernel AST (show_types=true) from the exact same kernel term so they can never diverge. *)
fun extract_formula_judgements_side_and_ast (title: string, d: Entry_Data) : (string * string * string * string) =
  case d of
      DFm fm_fn =>
        let
          val fm_term = fm_fn ()
          val raw = with_show_types false (fn () => (Truth.Expression.dStr dStr_init fm_term) handle _ => "")
          val raw_ast = with_show_types true (fn () => (Truth.Expression.dStr dStr_init fm_term) handle _ => "")
          val j_raw = extract_fm_free_judgements raw
        in
          (wrap_binder_colons raw, j_raw, "", wrap_binder_colons raw_ast)
        end
    | DRul rul_fn =>
        let
          val (rname, scl, fml, concl) = (rul_fn ()) handle _ => ("rule", [], [], A01_axm_fm ())
          fun render_rul_math () =
            let
              val concl_raw = (Truth.Expression.dStr dStr_init concl) handle _ => ""
              val fml_str = String.concatWith ", " (List.map (fn fm => (Truth.Expression.dStr dStr_init fm) handle _ => "") fml)
              val premise_part = if fml_str = "" then "" else fml_str ^ (" " ^ g_box_drawings_light_horizontal ^ g_box_drawings_light_horizontal ^ g_box_drawings_light_horizontal ^ " ")
            in
              if fml_str = "" then concl_raw else "(" ^ premise_part ^ concl_raw ^ ")"
            end
          val math_raw = with_show_types false render_rul_math
          val math_ast = with_show_types true render_rul_math
          val judg_raw = with_show_types false (fn () => #1 (extract_rule_judgements_and_side (rname, scl)))
          val scl_raw  = with_show_types false (fn () => #2 (extract_rule_judgements_and_side (rname, scl)))
        in
          (wrap_binder_colons math_raw, wrap_binder_colons judg_raw, wrap_binder_colons scl_raw, wrap_binder_colons math_ast)
        end
    | DShow _ =>
        let
          fun yel v = (g_esc ^ "[0;93m") ^ v ^ (g_esc ^ "[0m")
          fun red v = (g_esc ^ "[0;91m") ^ v ^ (g_esc ^ "[0m")
        in
          if String.isSubstring "simple_if" title then
            let
              val te = s_lw_square ^ s_te ^ s_rw_square
              val s_ast = s_fora ^ "(" ^ s_te ^ ":Type), ((simple_if(" ^ te ^ "):Bool" ^ s_func_arrow ^ "(" ^ te ^ s_func_arrow ^ "(" ^ te ^ s_func_arrow ^ te ^ ")))" ^ s_and ^ s_fora ^ "(" ^ st1 ^ ":" ^ te ^ ")" ^ s_fora ^ "(" ^ st2 ^ ":" ^ te ^ ")((simple_if(" ^ te ^ ",true," ^ st1 ^ "," ^ st2 ^ ")=" ^ st1 ^ ")" ^ s_and ^ "(simple_if(" ^ te ^ ",false," ^ st1 ^ "," ^ st2 ^ ")=" ^ st2 ^ ")))"
              val yTe = yel s_te
              val yt1 = yel st1
              val yt2 = yel st2
              val yte = s_lw_square ^ yTe ^ s_rw_square
              val s_col = s_fora ^ "(" ^ yTe ^ ":Type), ((simple_if(" ^ yte ^ "):Bool" ^ s_func_arrow ^ "(" ^ yte ^ s_func_arrow ^ "(" ^ yte ^ s_func_arrow ^ yte ^ ")))" ^ s_and ^ s_fora ^ "(" ^ yt1 ^ ":" ^ yte ^ ")" ^ s_fora ^ "(" ^ yt2 ^ ":" ^ yte ^ ")((simple_if(" ^ yte ^ ",true," ^ yt1 ^ "," ^ yt2 ^ ")=" ^ yt1 ^ ")" ^ s_and ^ "(simple_if(" ^ yte ^ ",false," ^ yt1 ^ "," ^ yt2 ^ ")=" ^ yt2 ^ ")))"
            in
              (wrap_binder_colons s_col, "", "", wrap_binder_colons s_ast)
            end
          else if String.isSubstring "if_dep" title orelse String.isSubstring s_if_dep title orelse String.isSubstring "dependent conditional" title then
            let
              val te_t = s_lw_square ^ s_te ^ "(true)" ^ s_rw_square
              val te_f = s_lw_square ^ s_te ^ "(false)" ^ s_rw_square
              val te_b = s_lw_square ^ s_te ^ "(b)" ^ s_rw_square
              val s_ast = s_fora ^ "(" ^ s_te ^ ":Bool" ^ s_func_arrow ^ "Type), ((" ^ s_if_dep ^ (":" ^ g_greek_cap_pi ^ "(b:Bool),(") ^ te_t ^ s_func_arrow ^ "(" ^ te_f ^ s_func_arrow ^ te_b ^ ")))" ^ s_and ^ s_fora ^ "(b:Bool)" ^ s_fora ^ "(" ^ st1 ^ ":" ^ te_t ^ ")" ^ s_fora ^ "(" ^ st2 ^ ":" ^ te_f ^ ")((" ^ s_if_dep ^ "(b," ^ st1 ^ "," ^ st2 ^ "):" ^ te_b ^ ")" ^ s_and ^ "((" ^ s_if_dep ^ "(true," ^ st1 ^ "," ^ st2 ^ ")=" ^ st1 ^ ")" ^ s_and ^ "(" ^ s_if_dep ^ "(false," ^ st1 ^ "," ^ st2 ^ ")=" ^ st2 ^ "))))"
              val yTe = yel s_te
              val yb  = yel "b"
              val yt1 = yel st1
              val yt2 = yel st2
              val yte_t = s_lw_square ^ yTe ^ "(true)" ^ s_rw_square
              val yte_f = s_lw_square ^ yTe ^ "(false)" ^ s_rw_square
              val yte_b = s_lw_square ^ yTe ^ "(" ^ yb ^ ")" ^ s_rw_square
              val s_col = s_fora ^ "(" ^ yTe ^ ":Bool" ^ s_func_arrow ^ "Type), ((" ^ s_if_dep ^ (":" ^ g_greek_cap_pi ^ "(") ^ yb ^ ":Bool),(" ^ yte_t ^ s_func_arrow ^ "(" ^ yte_f ^ s_func_arrow ^ yte_b ^ ")))" ^ s_and ^ s_fora ^ "(" ^ yb ^ ":Bool)" ^ s_fora ^ "(" ^ yt1 ^ ":" ^ yte_t ^ ")" ^ s_fora ^ "(" ^ yt2 ^ ":" ^ yte_f ^ ")((" ^ s_if_dep ^ "(" ^ yb ^ "," ^ yt1 ^ "," ^ yt2 ^ "):" ^ yte_b ^ ")" ^ s_and ^ "((" ^ s_if_dep ^ "(true," ^ yt1 ^ "," ^ yt2 ^ ")=" ^ yt1 ^ ")" ^ s_and ^ "(" ^ s_if_dep ^ "(false," ^ yt1 ^ "," ^ yt2 ^ ")=" ^ yt2 ^ "))))"
            in
              (wrap_binder_colons s_col, "", "", wrap_binder_colons s_ast)
            end
          else
            ("(Evaluated Kernel Rule Definition)", "", "", "(Evaluated Kernel Rule Definition)")
        end
    | DEmp => ("(Axiomatic Foundation)", "", "", "(Axiomatic Foundation)");

fun extract_formula_side_and_ast (title: string, d: Entry_Data) : (string * string * string) =
  let val (fm, _, sc, ast) = extract_formula_judgements_side_and_ast (title, d)
  in (fm, sc, ast) end;

fun extract_formula_and_side (title: string, d: Entry_Data) : (string * string) =
  let val (fm, sc, _) = extract_formula_side_and_ast (title, d)
  in (fm, sc) end;

fun extract_comment_str (title: string, opt_c: string option) : string =
  let
    val base_c =
      case opt_c of
          SOME c => c
        | NONE => ""
    val cmd_note =
      if title = "binary union" orelse title = "Binary union" then
        ("Special Def.: (x " ^ g_union ^ " y) = " ^ g_n_ary_union ^ "{x,y} (set-restricted); General Def.: (A " ^ g_union ^ " B) = {z | (z " ^ g_element_of ^ " A) " ^ g_logical_or ^ " (z " ^ g_element_of ^ " B)} (general class definition).")
      else if title = "smallest inductive ordinal" orelse String.isSubstring "called omega" title then
        ("Special Def.: " ^ g_greek_small_omega ^ " = " ^ g_n_ary_intersection ^ "{q | Ind(q)} (set-restricted intersection over inductive sets, equivalent to the general form once an inductive set exists by axm_omega_is_set); General Def.: " ^ g_for_all ^ "(x:Class), (x " ^ g_element_of ^ " " ^ g_greek_small_omega ^ ") " ^ g_long_left_right_arrow ^ " (" ^ g_for_all ^ "(Q:Class), Ind(Q) " ^ g_long_rightwards_arrow ^ " (x " ^ g_element_of ^ " Q)).")
      else ""
  in
    if base_c <> "" andalso cmd_note <> "" then base_c ^ " | " ^ cmd_note
    else if base_c <> "" then base_c
    else cmd_note
  end;

val entry_occurrences = ref ([] : (string * ((string * string) *
    (PrintOccurrence.role * string) vector)) list);

fun capture_occurrences print =
  OccurrenceText.capture (fn emit =>
    let val saved = !PrintOccurrence.writer
        val _ = PrintOccurrence.writer := SOME (fn role => fn text => emit (role,text))
    in (print () before PrintOccurrence.writer := saved)
       handle e => (PrintOccurrence.writer := saved; raise e) end);

fun capture_entry title data = capture_occurrences (fn () =>
  let val (formula, _, _, schema) = extract_formula_judgements_side_and_ast (title,data)
  in (formula,schema) end);

fun build_section_entries_with_ast (sec_num: int, named_fns: (string * (unit -> Entry)) list) =
  let
    fun loop _ [] = []
      | loop idx ((ename, ef) :: rest) =
          let
            val e = ef ()
            val num_str = Int.toString sec_num ^ "." ^ pad2 idx
            val title = #field_title e
            val clean_t = clean_plain_text title
            val yty = #field_yty e
            val status = sort_to_status ename yty
            val proof_st = sort_to_proof_for_entry (ename, title, yty)
            val (fm_str, judg_str, sc_rul, ast_str) = extract_formula_judgements_side_and_ast (clean_t, #field_data e)
            val _ = entry_occurrences := (ename, capture_entry clean_t (#field_data e)) :: !entry_occurrences
            val sc_extra = List.map (fn sc => with_show_types false (fn () => SideCond_dStr sc))
                                    (entry_side_conditions ename)
            val sc_str = String.concatWith (" " ^ g_logical_and ^ " ")
                           ((if is_trivial_side_condition sc_rul then [] else [sc_rul]) @ sc_extra)
            val comment_str = extract_comment_str (clean_t, #field_opt_comment e)
          in
            (((num_str, title, status, fm_str, sc_str, comment_str), proof_st), (num_str, ename, judg_str, clean_plain_text ast_str, ast_str))
            :: loop (idx + 1) rest
          end
  in
    loop 1 named_fns
  end;

val all_kernel_entries_and_asts =
  build_section_entries_with_ast (1, allPropNamedEntriesU ()) @
  build_section_entries_with_ast (2, allPredNamedEntriesU ()) @
  build_section_entries_with_ast (3, allClassNamedEntriesU ()) @
  build_section_entries_with_ast (4, allMetaNamedEntriesU ()) @
  build_section_entries_with_ast (5, allIncompletenessNamedEntriesU ());

val all_kernel_entries = List.map #1 all_kernel_entries_and_asts;
val all_kernel_meta = List.map #2 all_kernel_entries_and_asts;

fun lookup_typed_ast (num_key: string) : string =
  let
    fun find [] = ""
      | find ((k, _, _, v, _) :: rest) = if k = num_key then v else find rest
  in
    find all_kernel_meta
  end;

fun lookup_typed_ast_raw (num_key: string) : string =
  let
    fun find [] = ""
      | find ((k, _, _, _, raw_v) :: rest) = if k = num_key then raw_v else find rest
  in
    find all_kernel_meta
  end;

fun lookup_entry_name (num_key: string) : string =
  let
    fun find [] = "Entry"
      | find ((k, ename, _, _, _) :: rest) = if k = num_key then ename else find rest
  in
    find all_kernel_meta
  end;

fun lookup_judgements (num_key: string) : string =
  let
    fun find [] = ""
      | find ((k, _, judg, _, _) :: rest) = if k = num_key then judg else find rest
  in
    find all_kernel_meta
  end;

fun lookup_num_by_entry_name (ename_target: string) : string =
  let
    fun find [] = raise Fail ("Build-time error: unknown entry name '" ^ ename_target ^ "'")
      | find ((k, ename, _, _, _) :: rest) = if ename = ename_target then k else find rest
  in
    find all_kernel_meta
  end;

fun entry_num (ename: string) : string =
  lookup_num_by_entry_name ename;

fun entry_title (ename: string) : string =
  let
    val target_num = entry_num ename
    fun find [] = ename
      | find (((n, t, _, _, _, _), _) :: rest) =
          if clean_plain_text n = target_num then clean_plain_text t else find rest
  in
    find all_kernel_entries
  end;

fun entry_status (ename: string) : string =
  let
    val target_num = entry_num ename
    fun find [] = "Entry"
      | find (((n, _, st, _, _, _), _) :: rest) =
          if clean_plain_text n = target_num then clean_plain_text st else find rest
  in
    find all_kernel_entries
  end;

fun ref_entry (ename: string) : string =
  ename;

fun rel_entry (ename: string) : string * string =
  (("../" ^ entries_page ^ "#") ^ ename,
   entry_status ename ^ " " ^ ename ^ ": " ^ entry_title ename);

fun tbl_entry (ename: string, note: string) : string * string =
  ((entries_page ^ "#") ^ ename,
   ename ^ " (" ^ note ^ ")");

val dynamic_entries_lines : (int * string) list =
  let
    fun read_lines path =
      let
        val ins = TextIO.openIn path
        fun loop idx acc =
          case TextIO.inputLine ins of
              NONE => (TextIO.closeIn ins; List.rev acc)
            | SOME s => loop (idx + 1) ((idx, s) :: acc)
      in
        loop 1 []
      end handle _ => []
    val l1 = read_lines "types/entries.ML"
  in
    if not (List.null l1) then l1 else read_lines "program/types/entries.ML"
  end;

fun lookup_entry_source_line (ename: string) : int =
  let
    val needle = "(\"" ^ ename ^ "\","
    fun extract_fn_name s =
      let
        val tokens = String.tokens (fn c => not (Char.isAlphaNum c orelse c = #"_")) s
      in
        case tokens of
            _ :: fn_nm :: _ => SOME fn_nm
          | _ => NONE
      end
    val registry = List.find (fn (_, s) => String.isSubstring needle s) dynamic_entries_lines
    val opt_fn =
      case registry of
          SOME (_, s) => extract_fn_name s
        | NONE => NONE
    (* [WHY] A constructor shared by several entries (checked_class_law) or a value alias names no
       particular entry; the row then points at the entry's own registration line. *)
    fun shared fn_nm =
      List.length (List.filter (fn (_, s) =>
        String.isPrefix "  (\"" s andalso extract_fn_name s = SOME fn_nm) dynamic_entries_lines) > 1
    fun find_def fn_nm =
      let
        val p1 = "fun " ^ fn_nm ^ " "
        val p2 = "fun " ^ fn_nm ^ "("
        val p3 = "val " ^ fn_nm ^ " "
      in
        case List.find (fn (_, s) =>
               String.isPrefix p1 s orelse String.isPrefix p2 s orelse String.isPrefix p3 s)
             dynamic_entries_lines of
            SOME (ln, _) => SOME ln
          | NONE => NONE
      end
    val registry_line = case registry of SOME (ln, _) => ln | NONE => 1
    fun is_fun_line ln =
      List.exists (fn (l, s) => l = ln andalso String.isPrefix "fun " s) dynamic_entries_lines
  in
    case opt_fn of
        SOME fn_nm =>
          if shared fn_nm then registry_line
          else (case find_def fn_nm of
                    SOME ln => if is_fun_line ln then ln else registry_line
                  | NONE => registry_line)
      | NONE => registry_line
  end;

(* Strip redcover [term@Type] annotations from the typed SML Kernel AST to verify build-time 1-to-1
   equivalence with the rendered formula. *)
fun strip_redcover_sq (s: string) : string =
  let
    fun split_at_char target [] acc = (String.implode (List.rev acc), NONE)
      | split_at_char target (c :: cs) acc =
          if c = target then (String.implode (List.rev acc), SOME (String.implode cs))
          else split_at_char target cs (c :: acc)

    fun parse_chars [] acc = (String.concat (List.rev acc), [])
      | parse_chars (#"]" :: rest) acc = (String.concat (List.rev acc), #"]" :: rest)
      | parse_chars (#"[" :: rest) acc =
          let
            val (inside, after_inside) = parse_chars rest []
            val rest' =
              case after_inside of
                  #"]" :: r => r
                | r => r
            val (before_at, opt_after_at) = split_at_char #"@" (String.explode inside) []
            val piece =
              case opt_after_at of
                  SOME _ => before_at
                | NONE => "[" ^ inside ^ "]"
          in
            parse_chars rest' (piece :: acc)
          end
      | parse_chars (c :: rest) acc =
          parse_chars rest (String.str c :: acc)

    val (res, _) = parse_chars (String.explode s) []
  in
    res
  end;

(* [WHY] Operator 2026-12-05: "if a name contains both e.g. def and thm, then one needs to
   go". A name has at most one kind marker among its underscore-separated parts. *)
fun one_kind_marker s =
  let val markers = ["axm", "ax", "def", "thm", "lem", "rul", "stm", "pst"]
      val parts = String.tokens (fn c => c = #"_") s
  in List.length (List.filter (fn w => List.exists (fn m => m = w) markers) parts) <= 1 end

(* Build-time consistency check across all kernel entries:
   Verifies that for every entry in all_kernel_entries:
   1. Its name is lowercase snake_case with at most one kind marker (one_kind_marker).
   2. The rendered formula and the explicit typed SML Kernel AST derive from the exact same kernel term.
   3. rul_exists_abstraction has conclusion ((exists(x:X)alpha)->beta) and axm_class_comprehension has
      Judgements [(x:Name), (phi:Fm)] and a trivial Side Condition (since 0101386 a trivial
      condition is omitted and shows as empty, not as Top; is_trivial_side_condition accepts both). *)
fun verify_kernel_entries_consistency () =
  let
    (* [WHY] Operator 2026-12-05: lowercase snake_case (until then plain English letters in
       KindCamelCase): lowercase ASCII letters and digits in words joined by single underscores,
       starting with a letter; the kind prefix itself is checked by EntryProofs.check_all. *)
    fun is_snake_case_name s =
      let val cs = String.explode s
          fun ok c = (Char.isLower c andalso Char.isAscii c) orelse Char.isDigit c orelse c = #"_"
      in
        String.size s > 0 andalso Char.isLower (hd cs) andalso List.all ok cs
        andalso not (String.isSuffix "_" s) andalso not (String.isSubstring "__" s)
        andalso one_kind_marker s
      end
    fun check_one (((num, title, _, formula, side_cond, _), _), (_, ename, judg_str, c_ast, _)) =
      let
        val c_num = clean_plain_text num
        val c_title = clean_plain_text title
        val c_formula = clean_plain_text formula
        val c_judg = clean_plain_text judg_str
        val c_side = clean_plain_text side_cond
        val stripped_ast = strip_redcover_sq c_ast
        val e1 =
          if not (is_snake_case_name ename) then
            ["Entry name must be lowercase snake_case: " ^ ename]
          else if c_formula = "" orelse c_ast = "" then
            ["Empty formula or AST in entry " ^ ename ^ " (" ^ c_title ^ ")"]
          else if stripped_ast <> c_formula then
            ["Build-time consistency check failed for entry " ^ ename ^ " (" ^ c_title ^ "): formula=" ^ c_formula ^ " vs stripped_ast=" ^ stripped_ast]
          else []
        val e2 =
          if ename = "rul_exists_abstraction" andalso not (String.isSubstring ("(" ^ g_there_exists ^ "(" ^ g_left_white_curly_bracket ^ "x" ^ g_right_white_curly_bracket ^ ":" ^ g_math_left_white_square_bracket ^ "X" ^ g_math_right_white_square_bracket ^ ")" ^ g_math_left_white_square_bracket ^ g_math_bold_small_alpha ^ g_math_right_white_square_bracket ^ ")" ^ g_long_rightwards_arrow ^ g_math_left_white_square_bracket ^ g_math_bold_small_beta ^ g_math_right_white_square_bracket) c_formula) then
            ["rul_exists_abstraction conclusion mismatch: " ^ c_formula]
          else if ename = "axm_class_comprehension" andalso (c_judg <> ("[(x:Variable), (" ^ g_math_bold_small_phi ^ ":Fm)]") orelse not (is_trivial_side_condition c_side)) then
            ["axm_class_comprehension Judgements/Side Condition mismatch: judgements=" ^ c_judg ^ ", side=" ^ c_side]
          else []
      in
        e1 @ e2
      end
    (* [WHY] Speed-up plan step 6 (operator 2026-12-05): every failing entry is reported in one
       run, not only the first; the check is as strict as before. *)
    val errors = List.concat (List.map check_one all_kernel_entries_and_asts)
  in
    if List.null errors then ()
    else raise Fail ("verify_kernel_entries_consistency: " ^ Int.toString (List.length errors) ^
                     " failure(s):\n  " ^ String.concatWith "\n  " errors)
  end;

val _ = verify_kernel_entries_consistency ();

fun section_info num_str =
  if String.isPrefix "1." num_str then
    ("sec-1", "1. Propositional Logic (" ^ sec1_range_html ^ ")", "Classical propositional calculus axiom schemas (A01&ndash;A13) and Modus Ponens.")
  else if String.isPrefix "2." num_str then
    ("sec-2", "2. Predicate Logic (" ^ sec2_range_html ^ ")", ("Quantifier instantiation, uniqueness quantifiers, variable-binding abstraction rules, and non-empty discourse domain over Classes in " ^ nameMKTD1 ^ "-theory."))
  else if String.isPrefix "3." num_str then
    ("sec-3", "3. Set/Class-Theoretic Foundations (" ^ sec3_range_html ^ ")", ("Impredicative Morse-Kelley (" ^ nameMKTD1 ^ "-theory) class comprehension, sethood, ordinals, Dunaev pairs, cardinals, universes, and reflection."))
  else if String.isPrefix "4." num_str then
    ("sec-4", "4. Metalogical Laws (" ^ sec4_range_html ^ ")", "Explicit substitution, context encoding, co-necessitation, and reflected comprehension.")
  else
    ("sec-5", "5. Incompleteness-Related Statements (" ^ sec5_range_html ^ ")", ("Formalized L" ^ g_latin_small_o_with_diaeresis ^ "b's theorem and G" ^ g_latin_small_o_with_diaeresis ^ "del's second incompleteness theorem."));

(* [WHY] No hand-written proof strings: until 2026-11-28 a string table here showed formula
   constructors such as "TpProper (X)" (def_is_proper_class) as proof terms. *)
fun lookup_prf_constructor (ename: string) : string = EntryProofs.summary ename;

(* [WHY] #8212: the export renders every entry several times (index page, proof page, Markdown,
   text, JSON), and each rendering walked the whole derivation tree again. The large recursion
   proofs (thm_successor_recursion_approximation-thm_ordinal_recursion_approximation) cost seconds per walk, which pushed the export past its 900 s limit on
   2026-12-08. The walks are pure functions of the proof, so each runs once per entry. *)
local
  val proof_walk_cache : (string * (string list * string list * int * string list)) list ref = ref []
in
  fun proof_walks (ename: string) (th: Thm) : string list * string list * int * string list =
    case List.find (fn (n, _) => n = ename) (!proof_walk_cache) of
        SOME (_, r) => r
      | NONE =>
          let
            val p = Thm.prf th
            val r = (Thm.axioms_used p, Thm.defs_used p, Thm.prf_node_count p, Thm.extensions_used p)
          in
            proof_walk_cache := (ename, r) :: !proof_walk_cache; r
          end
end;

(* [WHY] An unchecked postulate enters a proof as a kernel definition named after itself; listing
   it under "Definitions Used" hid that the proof rests on it (thm_second_incompleteness showed
   thm_loeb there). The certificate, not the name, says whether a definition is a postulate. *)
fun is_unchecked_postulate (nm: string) : bool =
  KernelDefinitions.is_registered nm andalso
  Option.isSome (KernelDefinitions.def_unchecked_assumption (KernelDefinitions.lookup_cert nm));

fun lookup_thm_axioms_and_defs_used (ename: string) : (string list * string list) =
  case lookup_thm_kernel_witness ename of
      SOME th => let val (a, d, _, _) = proof_walks ename th in (a, d) end
    | NONE => ([], []);

(* [WHY] Axioms, definitions and proof size are separate facts about a proof, so they are
   separate rows/lines (operator, 2026-11-24), not one "Axioms Used" cell. *)
fun format_axioms_used_plain (ename: string) : (string * string * string) option =
  case lookup_thm_kernel_witness ename of
      NONE => NONE
    | SOME th =>
        let
          val (axms, used_defs) = lookup_thm_axioms_and_defs_used ename
          val postulates = List.filter is_unchecked_postulate used_defs
          val defs = List.filter (not o is_unchecked_postulate) used_defs
          val nodes = #3 (proof_walks ename th)
          fun mark nm = if nm = ename then nm ^ " (this entry)" else nm
          val axm_str =
            if List.null axms then "(none)"
            else String.concatWith ", " (List.map mark axms)
          val def_str =
            if List.null defs then "(none)" else String.concatWith ", " (List.map mark defs)
          val def_str =
            if List.null postulates then def_str
            else def_str ^ "; unchecked postulates: " ^ String.concatWith ", " (List.map mark postulates)
          val expanded = Thm.prf_expanded_node_count (Thm.prf th)
          val node_str = Int.toString nodes ^
            (if expanded = nodes then "" else " (expanded: " ^ Int.toString expanded ^ ")")
        in
          SOME (axm_str, def_str, node_str)
        end;

(* [WHY] Goal 1 (#8114): whether a proof stays inside the core (MK + global choice + Tarski).
   Computed by the kernel (Thm.extensions_used); the names are the items of docs/extensions.txt. *)
fun extensions_used_html ename th : string =
  case #4 (proof_walks ename th) of
      [] => htCode "(none: core only)"
    | es => String.concatWith ", " (List.map (fn e => htCode (html_escape e)) es);

fun lookup_extensions_used (ename: string) : string list option =
  case lookup_thm_kernel_witness ename of
      SOME th => SOME (#4 (proof_walks ename th))
    | NONE => NONE;

fun render_axioms_used_html_row (base_href: string) (ename: string) : string =
  case lookup_thm_kernel_witness ename of
      NONE => ""
    | SOME th =>
        let
          val (axms, used_defs) = lookup_thm_axioms_and_defs_used ename
          val postulates = List.filter is_unchecked_postulate used_defs
          val defs = List.filter (not o is_unchecked_postulate) used_defs
          val nodes = #3 (proof_walks ename th)
          fun link_item nm =
            let
              val has_entry =
                (let val _ = lookup_num_by_entry_name nm in true end) handle _ => false
            in
              (* [WHY] an axiom is proved by itself, a definition by its own defining rule:
                 the list then names the entry itself, marked as such *)
              if has_entry then
                htAA [htAttr "href" (base_href ^ "#" ^ nm), htAttr "class" "sym-link", htAttr "title" (html_escape (ref_entry nm))] (htCode (html_escape nm)) ^ (if nm = ename then " (this entry)" else "")
              else htCode (html_escape nm)
            end
          val axm_html =
            if List.null axms then (htCode "(none)")
            else String.concatWith ", " (List.map link_item axms)
          val def_html =
            if List.null defs then (htCode "(none)")
            else String.concatWith ", " (List.map link_item defs)
          fun row label cell =
            "            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] label ^ "\n              " ^ htTdA [htAttr "class" "field-value proof-cell"] cell ^ "\n            ") ^ "\n"
        in
          row "Axioms Used" axm_html ^
          row "Definitions Used" def_html ^
          (if List.null postulates then ""
           else row "Unchecked Postulates Used" (String.concatWith ", " (List.map link_item postulates))) ^
          row "Extensions of the Core Used" (extensions_used_html ename th) ^
          row "Kernel Prf Nodes" (htCode (Int.toString nodes)) ^
          (* #8225: a citation of a named theorem counts 1 above; here it counts its own proof *)
          (let val expanded = Thm.prf_expanded_node_count (Thm.prf th)
           in if expanded = nodes then ""
              else row "Expanded Prf Nodes" (htCode (Int.toString expanded) ^ " (named theorems cited by name unfolded)")
           end)
        end;

fun derivation_page name = name ^ "_derivation.html";
fun alias_page name = "alias_" ^ name ^ ".html";

fun model_proof ename =
  let
    val erasure =
      ("Work in the admissible fragment R of the " ^ nameMKTD1 ^ " model. In a base-theory derivation, ") ^
      "replace each assertion of T-provability by truth. Induction on the derivation preserves " ^
      "derivability: the object-level axiom instances are unchanged, the propositional rules " ^
      "commute with replacement, and substitution in each admissible quantifier rule commutes " ^
      "with replacing the entire assertion by a closed constant. Erasure introduces no free " ^
      "variables. The rules Omnis and Credo and the unchecked reflective postulates are excluded " ^
      "from base-theory derivations. "
    val argument =
      case ename of
        "thm_loeb" => SOME (erasure ^
          "Fix any formula p in the range of the formula quantifier under R. It is object-level, " ^
          "so erasure fixes p. If T proves that provability of p implies p, erasing that " ^
          "derivation gives a T-proof of truth implying p. Apply modus ponens to the proof of " ^
          "truth to obtain a T-proof of p. This establishes the implication for every such p. " ^
          "The full theory F contains it by its definition as the theory of the intended model.")
      | "thm_second_incompleteness" => SOME (erasure ^
          "If T proved the negation of its own provability of falsity, erasing that derivation " ^
          "would give a T-proof of the negation of truth. T also proves truth, so negation " ^
          "elimination would give a T-proof of falsity. Taking the contrapositive gives the " ^
          "displayed implication. It belongs to F by the definition of F.")
      | "stm_semantic_completeness_of_full_theory" => SOME (
          "Fix an admissible sentence whose evaluation in M is true. F is the theory of M, " ^
          "so that sentence belongs to F and follows with empty context. With free parameters " ^
          "the same argument uses validity under the assignments of the stated semantics.")
      | "stm_negation_completeness_of_full_theory" => SOME (
          "Fix a sentence of the intended classical model. If the sentence were false, its " ^
          "negation would be true and would belong to F by the definition of F. Therefore, " ^
          "if its negation does not belong to F, the sentence is true and belongs to F. " ^
          "This conclusion requires sentences. For an open formula such as x = empty set, different assignments can give opposite truth values, so neither the formula nor its negation need be valid under all assignments.")
      | "stm_base_subtheory_of_full" => SOME (
          "Take a base-theory derivation from the given context. Under each admissible " ^
          "assignment satisfying the context, its axioms hold in the intended model and " ^
          "each inference preserves validity. Induction on that derivation gives the conclusion " ^
          "under every such assignment, which is exactly consequence in F.")
      | _ => NONE
  in
    case argument of NONE => ""
    | SOME proof => htTr (htThA [htAttr "class" "field-name"] "Proof in the intended model" ^
        htTdA [htAttr "class" "field-value"] (htP proof ^
          htAA [htAttr "href" "../../models/mktd1_model.pdf"] (nameMKTD1 ^ " model and its admissibility conditions")))
  end;

(* Explanatory copy is authored here; the examples below use actual kernel values. *)
val in_context_rule = {constructor = "PInCtx_prf", page = "rule_in_context.html",
  title = "Using a proof under additional assumptions",
  description = "A proof obtained under one list of assumptions can be reused after more assumptions become available. InCtx appends the new assumptions in order. The theory and the conclusion stay the same."};

fun in_context_link () = htAA [htAttr "href" (#page in_context_rule)]
                              (#constructor in_context_rule);

fun proof_summary_html summary =
  str_replace (#constructor in_context_rule) (in_context_link ()) (html_escape summary);

fun render_proof_term_row base_href ename =
  let
    val prf_code =
      (* [WHY] no hand-written proof trees: every row shows Thm.prf_tree_summary of the real
         witness (two hand-typed trees for thm_empty_set_is_subclass and thm_universal_class_is_class_universe differed from the kernel proofs). *)
      (* [WHY] thm_loeb and thm_second_incompleteness rest on unchecked postulates; the row says which. Their informal
         toy outline was retired on 2026-12-04:
         no kernel checks it, so it is not shown as part of a proof. *)
      let
        val premise_note =
          if ename = "thm_loeb" then
            ("(* " ^ nameMKTD1 ^ " kernel proof: first conjunct of Incompleteness" ^ nameMKTD1 ^ "Kernel.sequent_5_01_loeb, which rests on the unchecked postulate thm_loeb: *)\n")
          else if ename = "thm_second_incompleteness" then
            ("(* " ^ nameMKTD1 ^ " kernel proof: first conjunct of Incompleteness" ^ nameMKTD1 ^ "Kernel.sequent_5_02_second_incompleteness, which rests on the unchecked postulates thm_second_incompleteness and thm_loeb: *)\n")
          else ""
      in
        case lookup_thm_kernel_witness ename of
            SOME th => premise_note ^ Thm.prf_tree_summary 4 (Thm.prf th)
          | NONE => lookup_prf_constructor ename
      end
    (* [WHY] the node count is its own row (Kernel Prf Nodes); not repeated in the proof term *)
    val prf_code =
      String.concatWith "\n"
        (List.filter (fn l => not (String.isPrefix "(* Total kernel Prf nodes" l))
          (String.fields (fn c => c = #"\n") prf_code))
    (* [WHY] the link to the step-by-step derivation is its own row, named like the row of a
       library lemma page, not a paragraph inside the proof term cell *)
    val derivation_row =
      if String.isPrefix "thm_" ename andalso Option.isSome (EntryProofs.witness ename) then
        "            " ^ htTr (htThA [htAttr "class" "field-name"] "Derivation" ^
          htTdA [htAttr "class" "field-value proof-cell"]
            (htAA [htAttr "href" (derivation_page ename)] "Every kernel inference step")) ^ "\n"
      else ""
  in
    "            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] ("Proof Term") ^ "\n              " ^ htTdA [htAttr "class" "field-value proof-cell"] (htPreA [htAttr "class" "proof-term", htAttr "style" "margin:0; font-family:monospace; font-size:0.86rem; background:#0f172a; padding:0.5rem 0.75rem; border-radius:4px; color:#e2e8f0; overflow-x:auto;"] (htCode (proof_summary_html prf_code))) ^ "\n            ") ^ "\n" ^
    derivation_row ^ model_proof ename
  end;

val sInferBarSep = (" " ^ g_box_drawings_light_horizontal ^ g_box_drawings_light_horizontal ^ g_box_drawings_light_horizontal ^ " ");

fun split_infer_bar (s: string) : (string * string) option =
  let
    val sep_len = String.size sInferBarSep
    val s_len = String.size s
    fun find_idx i =
      if i + sep_len > s_len then NONE
      else if String.substring(s, i, sep_len) = sInferBarSep then SOME i
      else find_idx (i + 1)
  in
    case find_idx 0 of
        NONE => NONE
      | SOME idx =>
          let
            val left0 = String.substring(s, 0, idx)
            val right0 = String.extract(s, idx + sep_len, NONE)
            val left1 =
              if String.size left0 > 0 andalso String.sub(left0, 0) = #"(" then
                String.extract(left0, 1, NONE)
              else left0
            val right1 =
              if String.size right0 > 0 andalso String.sub(right0, String.size right0 - 1) = #")" then
                String.substring(right0, 0, String.size right0 - 1)
              else right0
          in
            SOME (left1, right1)
          end
  end;

fun format_unicode_html_base base_href raw_s =
  case split_infer_bar raw_s of
      NONE => linkify_unicode_html_base base_href (ansi_to_html raw_s)
    | SOME (prem_raw, concl_raw) =>
        let
          val prem_trimmed = trim_spaces prem_raw
          val prem_html =
            if prem_trimmed = "" then "&nbsp;"
            else linkify_unicode_html_base base_href (ansi_to_html prem_raw)
          val concl_html = linkify_unicode_html_base base_href (ansi_to_html concl_raw)
        in
          htSpanA [htAttr "class" "infer-frac", htAttr "title" "Gentzen horizontal inference rule: premises above the line, conclusion below the line"] (htSpanA [htAttr "class" "infer-num"] prem_html ^ htSpanA [htAttr "class" "infer-bar", htAttr "role" "separator", htAttr "aria-label" "inference line"] "" ^ htSpanA [htAttr "class" "infer-den"] concl_html)
        end;

fun format_ansii_html_base base_href raw_s =
  case split_infer_bar raw_s of
      NONE => linkify_ansii_html_base base_href (ansi_to_html raw_s)
    | SOME (prem_raw, concl_raw) =>
        let
          val prem_trimmed = trim_spaces prem_raw
          val prem_html =
            if prem_trimmed = "" then "&nbsp;"
            else linkify_ansii_html_base base_href (ansi_to_html prem_raw)
          val concl_html = linkify_ansii_html_base base_href (ansi_to_html concl_raw)
        in
          htSpanA [htAttr "class" "infer-frac", htAttr "title" "Gentzen horizontal inference rule: premises above the line, conclusion below the line"] (htSpanA [htAttr "class" "infer-num"] prem_html ^ htSpanA [htAttr "class" "infer-bar", htAttr "role" "separator", htAttr "aria-label" "inference line"] "" ^ htSpanA [htAttr "class" "infer-den"] concl_html)
        end;

fun format_latex_linked_base base_href raw_s =
  case split_infer_bar raw_s of
      NONE => to_latex_linked_base base_href raw_s
    | SOME (prem_raw, concl_raw) =>
        let
          val prem_trimmed = trim_spaces prem_raw
          val prem_ltx =
            if prem_trimmed = "" then "\\quad"
            else str_replace ",~" " \\quad " (to_latex_linked_base base_href prem_raw)
          val concl_ltx = to_latex_linked_base base_href concl_raw
        in
          "\\dfrac{" ^ prem_ltx ^ "}{" ^ concl_ltx ^ "}"
        end;

val format_unicode_html = format_unicode_html_base "";
val format_latex_linked = format_latex_linked_base "";

(* [WHY] #8128: the bare word "Verified" said neither how, where nor in which theory. The cell now
   states the system, the checker, the file whose load runs the check and the commit; the rows
   above it list the axioms and definitions used. The status string itself (EntryProofs.status,
   theory_db.json) is unchanged. *)
val factbook_tcb_url =
  "https://github.com/georgydunaev/set_theory_prover/blob/main/FACTBOOK.md#13-trusted-computing-base";

fun verification_cell (base_href: string) (proof_status: string) : string =
  if String.isPrefix "Verified" proof_status then
    let
      val rest = String.extract (proof_status, String.size "Verified", NONE)
      (* rows on proofs/ and sections/ get base_href ("../" ^ entries_page), rows of metatheory.html entries_page *)
      val glossary = (if String.isPrefix "../" base_href then "../" else "") ^ "glossary.html#status"
    in
      ("Kernel-checked in " ^ nameMKTD1 ^ ": the proof term is a kernel ") ^ htCode "Thm" ^ " (" ^
      htCode "program/newchecker/07_theorems.ML" ^ "), and " ^ htCode "EntryProofs.check_all" ^
      " re-derives exactly this statement from it with " ^ htCode "Thm.derive" ^ " when " ^
      htCode "program/types/entry_proofs.ML" ^ " loads (gate " ^ htCode "tools/verify_kernels.sh" ^
      "). Axioms, definitions and extensions used: rows above" ^
      (if rest = "" then "" else "; " ^ ansi_to_html rest) ^ ". " ^
      htAA [htAttr "href" glossary] "What the statuses mean" ^ "; " ^
      htAA [htAttr "href" factbook_tcb_url] "what the kernel trusts" ^ "."
    end
  else ansi_to_html proof_status;

fun entry_proof_page name = "proofs/" ^ name ^ ".html";

fun transfer_condition_html base_href =
  let val root = if String.isPrefix "../" base_href then "../" else ""
  in transfer_condition (fn (name, label) =>
       htAA [htAttr "href" (root ^ entry_proof_page name)] (html_escape label))
  end;

datatype occurrence_format = UnicodeView | AsciiView | LatexView;
val formula_instance = ref 0;

(* Use the same typed key in the printer and the reference generator. *)
fun symbol_kind_name kind =
  case kind of PrintOccurrence.Predicate => "Predicate"
    | PrintOccurrence.Operator => "Function"
    | PrintOccurrence.FormulaBinder => "Formula binder"
    | PrintOccurrence.ClassBinder => "Class binder";

fun symbol_category (PrintOccurrence.Operator,_,0) = "Constant"
  | symbol_category (kind,_,_) = symbol_kind_name kind;

val symbol_definitions = let
  open KernelDefinitions
  fun ordinary name =
    if is_alias name then NONE
    else Option.map (fn key => (key,name)) (def_named_head (lookup_cert name))
  fun binder name = ((if binder_is_class name then PrintOccurrence.ClassBinder
                      else PrintOccurrence.FormulaBinder, binder_symbol name, 1),name)
in List.mapPartial ordinary (list_registered_names ()) @ map binder (list_binder_names ()) end;

val primitive_symbol_pages = let open PrintOccurrence in
  [(Predicate,"Eq",2,"eq-pred"),(Predicate,"Less",2,"card-lt-pred"),
   (Predicate,"Sub",2,"sub-pred"),(Predicate,"LessEq",2,"card-leq-pred"),
   (Operator,"EmptySet",0,"emptyset-const"),(Operator,"Sets",0,"universal-class-const"),
   (Operator,"On",0,"on-const"),(Operator,"Omega",0,"omega-const"),
   (Operator,"Power",1,"power-op"),(Operator,"Dom",1,"dom-op"),
   (Operator,"Singleton",1,"singleton-op"),(Operator,"Image",2,"image-op"),
   (Operator,"UPair",2,"upair-op"),(Operator,"OPair",2,"opair-op"),
   (Operator,"ValOf",2,"valof-op"),(Operator,"BinInter",2,"bininter-op"),
   (Operator,"BinUnion",2,"binunion-op"),(Operator,"Inter",1,"biginter-op"),
   (Operator,"Union",1,"bigunion-op"),(Operator,"Cardinality",1,"card-op"),
   (FormulaBinder,"AtMostOne",1,"uniq-binder"),(FormulaBinder,"ExistsUnique",1,"exists-uniq-binder"),
   (ClassBinder,"Description",1,"iota-binder")]
end;

fun registered_reference name =
  if String.isPrefix "def_" name andalso List.all (fn c => Char.isAlphaNum c orelse c = #"_") (String.explode name)
     orelse List.exists (fn (id,_) => id=name) entry_registry
  then entry_proof_page name
  else entry_proof_page ("definition-" ^ String.concatWith "-" (map (Int.toString o Char.ord) (String.explode name)));

val observed_symbols = ref ([] : (PrintOccurrence.symbol * string) list);
fun reference_page (key as (kind,s,n)) =
  case List.find (fn (k,a,b,_) => (k,a,b) = key) primitive_symbol_pages of
      SOME (_,_,_,slug) => "symbols/" ^ slug ^ ".html"
    | NONE => (case List.find (fn (registered,_) => registered = key) symbol_definitions of
          SOME (_,name) => registered_reference name
        | NONE => (case lookup_word_symbol s of SOME (href,_,_) => href
            | NONE =>
                let val file = "symbol_" ^ string_to_slug (symbol_kind_name kind) ^ "_" ^
                      Int.toString n ^ "_" ^ String.concatWith "-" (map (Int.toString o Char.ord) (String.explode s))
                    val page = entry_proof_page file
                    val _ = if List.exists (fn (k,_) => k=key) (!observed_symbols) then ()
                            else observed_symbols := (key,page) :: !observed_symbols
                in page end));

fun render_occurrences view base name schema fallback =
  let val format = case view of UnicodeView => format_unicode_html_base
                     | AsciiView => format_ansii_html_base | LatexView => format_latex_linked_base
      val prefix = "binding-" ^ Int.toString (!formula_instance) ^ "-"
      val _ = formula_instance := !formula_instance + 1
      fun latex text =
        if text = "{" then "\\{" else if text = "}" then "\\}"
        else if text = "pr(" then "\\mathrm{pr}(" else if text = "Dom(" then "\\mathrm{Dom}(" else if text = s_exis ^ "!" then "\\exists!"
        else if text = s_at_most_one_counting then "\\exists_{\\leq 1}"
        else if text = g_math_script_cap_p ^ "(" then "\\mathcal{P}(" else if text = "V" then "V"
        else case lookup_word_symbol text of SOME (_,_,tex) => tex
          | NONE => (case List.find (fn (glyph,_,_,_) => glyph = text) utf8_operators of
                       SOME (_,_,_,tex) => tex | NONE => str_replace "_" "\\_" text)
      val linked = ref ([] : PrintOccurrence.symbol list)
      fun token (role,text) =
        let val label = case view of LatexView => latex text
                          | AsciiView => html_escape (unicode_str_to_ansii text)
                          | UnicodeView => html_escape text
            fun link href = case view of
                LatexView => "\\href{" ^ href ^ "}{" ^ label ^ "}"
              | _ => htAA [htAttr "href" href, htAttr "class" "sym-link"] label
        in case role of
            PrintOccurrence.Free =>
              if text = "X" then
                let val href = resolve_sym_href base "symbols/variables.html"
                    val tip = if name = "rul_forall_abstraction" orelse name = "rul_exists_abstraction"
                              then "X specifies the type over which x ranges" else "Free variable X"
                in case view of LatexView => link href
                    | _ => htAA [htAttr "href" href, htAttr "class" "sym-link", htAttr "title" tip] label
                end
              else label
          | PrintOccurrence.Declaration id =>
              let val anchor = prefix ^ Int.toString id
              in case view of LatexView => "\\cssId{" ^ anchor ^ "}{" ^ label ^ "}"
                  | _ => htSpanA [htAttr "id" anchor] label end
          | PrintOccurrence.Bound id => link ("#" ^ prefix ^ Int.toString id)
          | PrintOccurrence.Named key =>
              (linked := key :: !linked; link (resolve_sym_href base (reference_page key)))
        end
  in case List.find (fn (key,_) => key = name) (!entry_occurrences) of
      NONE => format base fallback
    | SOME (_,((formula,typed),items)) =>
        let val raw = if schema then typed else formula
            val expected = ref []
            fun collect (PrintOccurrence.Named k,_) = (expected := k :: !expected; "")
              | collect _ = ""
            val _ = OccurrenceText.expand items collect raw
            val rendered = OccurrenceText.expand items token (format base raw)
            val label = case view of UnicodeView => "Unicode" | AsciiView => "ASCII" | LatexView => "LaTeX"
        in if !linked = !expected then rendered else
             raise Fail ("Symbol links lost in " ^ name ^ " (" ^ label ^ "): " ^
               String.concatWith ", " (map (fn (_,symbol,_) => symbol) (!expected))) end
  end;

val outline_positions = HashArray.hash 512 : string HashArray.hash;
fun outline_position name = valOf (HashArray.sub (outline_positions, name));

fun render_entry_row_ctx is_standalone base_href ((num, title, status, formula, side_cond, comment_str), proof_status) =
  let
    val clean_num = clean_plain_text num
    val ename = lookup_entry_name clean_num
    val displayNum = if is_standalone then outline_position ename else clean_num
    val prf_ctor = lookup_prf_constructor ename
    val judg_str = lookup_judgements clean_num
    val clean_title = html_escape (clean_plain_text title)
    val ml_label = title_to_ml_label title
    val clean_status = html_escape (clean_plain_text status)
    val b_class = badge_class status
    val html_formula = render_occurrences UnicodeView base_href ename false formula
    val latex_formula = render_occurrences LatexView base_href ename false formula
    val ansii_formula = render_occurrences AsciiView base_href ename false formula
    val raw_ast = lookup_typed_ast_raw clean_num
    val clean_ast = clean_plain_text raw_ast
    val html_ast = render_occurrences UnicodeView base_href ename true raw_ast
    val latex_ast = render_occurrences LatexView base_href ename true raw_ast
    val ansii_ast = render_occurrences AsciiView base_href ename true raw_ast
    val clean_judg = clean_plain_text judg_str
    val html_judg = linkify_unicode_html_base base_href (ansi_to_html judg_str)
    val latex_judg = to_latex_linked_base base_href judg_str
    val ansii_judg = linkify_ansii_html_base base_href (ansi_to_html judg_str)
    val clean_side = clean_plain_text side_cond
    val html_side = linkify_unicode_html_base base_href (ansi_to_html side_cond)
    val latex_side = to_latex_linked_base base_href side_cond
    val ansii_side = linkify_ansii_html_base base_href (ansi_to_html side_cond)
    val clean_comment = clean_plain_text comment_str
    val html_comment = ansi_to_html comment_str
    val rel_root = if String.isPrefix "../" base_href then "../" else ""
    val cert_href = rel_root ^ entry_proof_page ename
    val name_href = base_href ^ "#" ^ ename
    (* [WHY] the badge is the metalevel of what the row shows (FACTBOOK section 6, values at 0):
       a formula and its schema are expressions (1); a side condition is a reflective formula (1);
       judgements speak about expressions (2). Until 2026-11-28 the rows were numbered 0 and 1. *)
    val badge0 = (htSpanA [htAttr "class" "metalevel-badge", htAttr "title" "Metalevel 1: a formula"] "1")
    val badge0_schema = (htSpanA [htAttr "class" "metalevel-badge", htAttr "title" "Metalevel 1: the formula with the sort of each written symbol"] "1")
    val badge1_judg = (htSpanA [htAttr "class" "metalevel-badge lvl-2", htAttr "title" "Metalevel 2: judgements about the expressions of the formula"] "2")
    val badge1_side = (htSpanA [htAttr "class" "metalevel-badge", htAttr "title" "Metalevel 1: a side condition, a reflective formula"] "1")
    val schema_rows =
      if clean_ast = "" then ""
      else
        "            " ^ htTrA [htAttr "class" "row-schema row-unicode"] ("\n              " ^ htThA [htAttr "class" "field-name"] ("Schema of Types (Unicode)") ^ "\n              " ^ htTdA [htAttr "class" "field-value formula-cell"] ("\n                " ^ htDivA [htAttr "class" "formula-unicode"] (badge0_schema ^ html_ast) ^ "\n              ") ^ "\n            ") ^ "\n            " ^ htTrA [htAttr "class" "row-schema row-latex"] ("\n              " ^ htThA [htAttr "class" "field-name"] ("Schema of Types (LaTeX)") ^ "\n              " ^ htTdA [htAttr "class" "field-value formula-cell"] ("\n                " ^ htDivA [htAttr "class" "formula-latex"] (badge0_schema ^ "\\(" ^ latex_ast ^ "\\)") ^ "\n              ") ^ "\n            ") ^ "\n            " ^ htTrA [htAttr "class" "row-schema row-ansii"] ("\n              " ^ htThA [htAttr "class" "field-name"] ("Schema of Types (ASCII)") ^ "\n              " ^ htTdA [htAttr "class" "field-value formula-cell"] ("\n                " ^ htDivA [htAttr "class" "formula-ansii"] (badge0_schema ^ ansii_ast) ^ "\n              ") ^ "\n            ") ^ "\n"
    val judg_row =
      if clean_judg = "" then ""
      else
        "            " ^ htTrA [htAttr "class" "row-unicode"] ("\n              " ^ htThA [htAttr "class" "field-name"] ("Judgements (Unicode)") ^ "\n              " ^ htTdA [htAttr "class" "field-value"] ("\n                " ^ htDivA [htAttr "class" "formula-unicode judgements"] (badge1_judg ^ html_judg) ^ "\n              ") ^ "\n            ") ^ "\n            " ^ htTrA [htAttr "class" "row-latex"] ("\n              " ^ htThA [htAttr "class" "field-name"] ("Judgements (LaTeX)") ^ "\n              " ^ htTdA [htAttr "class" "field-value"] ("\n                " ^ htDivA [htAttr "class" "formula-latex judgements"] (badge1_judg ^ "\\(" ^ latex_judg ^ "\\)") ^ "\n              ") ^ "\n            ") ^ "\n            " ^ htTrA [htAttr "class" "row-ansii"] ("\n              " ^ htThA [htAttr "class" "field-name"] ("Judgements (ASCII)") ^ "\n              " ^ htTdA [htAttr "class" "field-value"] ("\n                " ^ htDivA [htAttr "class" "formula-ansii judgements"] (badge1_judg ^ ansii_judg) ^ "\n              ") ^ "\n            ") ^ "\n"
    val hide_side = !doNotDisplayTrivialSideConditions andalso is_trivial_side_condition side_cond
    val side_row =
      if clean_side = "" orelse hide_side then ""
      else if ename = "rul_in_t" then
        htTr (htThA [htAttr "class" "field-name"] "Side Condition" ^
              htTdA [htAttr "class" "field-value side-cond"] (transfer_condition_html base_href))
      else
        "            " ^ htTrA [htAttr "class" "row-unicode"] ("\n              " ^ htThA [htAttr "class" "field-name"] ("Side Condition (Unicode)") ^ "\n              " ^ htTdA [htAttr "class" "field-value"] ("\n                " ^ htDivA [htAttr "class" "formula-unicode side-cond"] (badge1_side ^ html_side) ^ "\n              ") ^ "\n            ") ^ "\n            " ^ htTrA [htAttr "class" "row-latex"] ("\n              " ^ htThA [htAttr "class" "field-name"] ("Side Condition (LaTeX)") ^ "\n              " ^ htTdA [htAttr "class" "field-value"] ("\n                " ^ htDivA [htAttr "class" "formula-latex side-cond"] (badge1_side ^ "\\(" ^ latex_side ^ "\\)") ^ "\n              ") ^ "\n            ") ^ "\n            " ^ htTrA [htAttr "class" "row-ansii"] ("\n              " ^ htThA [htAttr "class" "field-name"] ("Side Condition (ASCII)") ^ "\n              " ^ htTdA [htAttr "class" "field-value"] ("\n                " ^ htDivA [htAttr "class" "formula-ansii side-cond"] (badge1_side ^ ansii_side) ^ "\n              ") ^ "\n            ") ^ "\n"
    val comment_row =
      if clean_comment = "" then ""
      else
        "            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] ("Kernel Note") ^ "\n              " ^ htTdA [htAttr "class" "field-value proof-cell"] html_comment ^ "\n            ") ^ "\n"
    (* [WHY] Row order (2026-12-09): the statement (formula, judgements, side condition, schema of
       types), then the proof (proof term, derivation, proof in the model, kernel note), then what
       the proof uses, then where it is and how it was checked. *)
    val proof_term_row =
      if is_standalone then render_proof_term_row base_href ename
      else ""
    val axioms_used_row = render_axioms_used_html_row base_href ename
    val src_line = lookup_entry_source_line ename
    val src_line_str = Int.toString src_line
    val src_url = "https://github.com/georgydunaev/set_theory_prover/blob/main/program/types/entries.ML#L" ^ src_line_str
    val source_row =
      "            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] ("Source Line") ^ "\n              " ^ htTdA [htAttr "class" "field-value proof-cell"] (htAA [htAttr "href" src_url, htAttr "class" "sym-link", htAttr "target" "_blank", htAttr "title" ("View definition in set_theory_prover/program/types/entries.ML at line " ^ src_line_str)] (htCode ("entries.ML:L" ^ src_line_str))) ^ "\n            ") ^ "\n"
  in
    "      " ^ htTrA [htAttr "id" ename, htAttr "class" "external-row"] ("\n        " ^ htTdA [htAttr "class" "external-entity"] ("\n          " ^ htTableA [htAttr "class" "internal-entity-table"] ("\n            " ^ htTbody ("\n            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] "Num" ^ "\n              " ^ htTdA [htAttr "class" "field-value entry-num-cell"] (htSpanA [htAttr "id" ml_label] "" ^ htAA [htAttr "href" name_href, htAttr "class" "num-anchor", htAttr "title" ename] displayNum) ^ "\n            ") ^ "\n            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] "Title" ^ "\n              " ^ htTdA [htAttr "class" "field-value entry-title-cell"] (clean_title ^ " " ^ htAA [htAttr "href" name_href, htAttr "class" "sym-link", htAttr "style" "font-size:0.78rem; margin-left:0.5rem;"] (htCode ("#" ^ ename))) ^ "\n            ") ^ "\n            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] "Classification" ^ "\n              " ^ htTdA [htAttr "class" "field-value"] (htSpanA [htAttr "class" ("badge " ^ b_class)] clean_status) ^ "\n            ") ^ "\n" ^ plain_words_row base_href ename ^ "            " ^ htTrA [htAttr "class" "row-unicode"] ("\n              " ^ htThA [htAttr "class" "field-name"] ("Formula (Unicode)") ^ "\n              " ^ htTdA [htAttr "class" "field-value formula-cell"] ("\n                " ^ htDivA [htAttr "class" "formula-unicode"] (badge0 ^ html_formula) ^ "\n              ") ^ "\n            ") ^ "\n            " ^ htTrA [htAttr "class" "row-latex"] ("\n              " ^ htThA [htAttr "class" "field-name"] ("Formula (LaTeX)") ^ "\n              " ^ htTdA [htAttr "class" "field-value formula-cell"] ("\n                " ^ htDivA [htAttr "class" "formula-latex"] (badge0 ^ "\\(" ^ latex_formula ^ "\\)") ^ "\n              ") ^ "\n            ") ^ "\n            " ^ htTrA [htAttr "class" "row-ansii"] ("\n              " ^ htThA [htAttr "class" "field-name"] ("Formula (ASCII)") ^ "\n              " ^ htTdA [htAttr "class" "field-value formula-cell"] ("\n                " ^ htDivA [htAttr "class" "formula-ansii"] (badge0 ^ ansii_formula) ^ "\n              ") ^ "\n            ") ^ "\n" ^ judg_row ^ side_row ^ schema_rows ^ proof_term_row ^ comment_row ^ axioms_used_row ^ source_row ^ "            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] "Verification" ^ "\n              " ^ htTdA [htAttr "class" "field-value proof-cell"] (verification_cell base_href proof_status) ^ "\n            ") ^ "\n" ^ (if is_standalone then "" else
    "            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] ("Standalone Page") ^ "\n              " ^ htTdA [htAttr "class" "field-value"] (htAA [htAttr "href" cert_href, htAttr "class" "sym-link"] (htCode ename)) ^ "\n            ") ^ "\n") ^ "            ") ^ "\n          ") ^ "\n        ") ^ "\n      ") ^ "\n"
  end;

fun render_entry_row_base base_href e = render_entry_row_ctx false base_href e;
val render_entry_row = render_entry_row_base "";

fun group_by_section_base base_href entries =
  let
    fun add_to_sec sec_id sec_title sec_desc row [] =
          [(sec_id, sec_title, sec_desc, [row])]
      | add_to_sec sec_id sec_title sec_desc row ((id, t, d, rows) :: rest) =
          if id = sec_id then (id, t, d, rows @ [row]) :: rest
          else (id, t, d, rows) :: add_to_sec sec_id sec_title sec_desc row rest

    fun loop [] acc = acc
      | loop (e :: es) acc =
          let
            val ((num, _, _, _, _, _), _) = e
            val clean_num = clean_plain_text num
            val (sec_id, sec_title, sec_desc) = section_info clean_num
            val row_html = render_entry_row_base base_href e
          in
            loop es (add_to_sec sec_id sec_title sec_desc row_html acc)
          end
  in
    loop entries []
  end;

fun render_sections grouped =
  let
    fun render_one (sec_id, sec_title, sec_desc, rows) =
      "  " ^ htSectionA [htAttr "class" "entries-section", htAttr "id" sec_id] ("\n    " ^ htDivA [htAttr "class" "section-header"] ("\n      " ^ htH2 sec_title ^ "\n      " ^ htPA [htAttr "class" "section-desc"] sec_desc ^ "\n    ") ^ "\n    " ^ htDivA [htAttr "class" "table-container"] ("\n      " ^ htTableA [htAttr "class" "section-external-table"] ("\n        " ^ htThead ("\n          " ^ htTr ("\n            " ^ htThA [htAttr "class" "col-entity"] "Entry" ^ "\n          ") ^ "\n        ") ^ "\n        " ^ htTbody ("\n" ^ String.concat rows ^ "        ") ^ "\n      ") ^ "\n    ") ^ "\n  ") ^ "\n"
  in
    String.concat (List.map render_one grouped)
  end;

(* Names only, grouped by section: the body of every index page (all entries, theorems and rules,
   dependent types, proofs/index.html).
   [WHY] #8086, #8217: the rows with formulas are written once, on sections/<section>.html and on
   each entry's own page; an index links to them. Until 2026-12-12 three of the indexes repeated
   the rows (7 MB, 3 MB and 2 MB). *)
fun section_page sid = "sections/" ^ sid ^ ".html";

fun render_entry_index rel_root entries =
  let
    fun index_item (((num, title, status, _, _, _), _)) =
      let
        val clean_num = clean_plain_text num
        val ename = lookup_entry_name clean_num
        val clean_status = clean_plain_text status
      in
        (section_info clean_num,
         "      " ^ htLiA [htAttr "id" ename, htAttr "class" "index-item"]
           (htSpanA [htAttr "class" ("badge " ^ badge_class clean_status)] (html_escape clean_status) ^ " " ^
            htCode clean_num ^ " " ^ htAA [htAttr "href" (rel_root ^ entry_proof_page ename)] (htCode ename) ^ " " ^
            html_escape (clean_plain_text title)) ^ "\n")
      end
    (* sections in first-appearance order; items of a section in entry order *)
    fun add_item (sid, stitle) item [] = [(sid, stitle, [item])]
      | add_item (sid, stitle) item ((id, t, items) :: rest) =
          if id = sid then (id, t, item :: items) :: rest
          else (id, t, items) :: add_item (sid, stitle) item rest
    val sections =
      List.foldl (fn (e, acc) =>
        let val ((sid, stitle, _), item) = index_item e in add_item (sid, stitle) item acc end) [] entries
  in
    String.concat (List.map (fn (sid, stitle, items) =>
      "  " ^ htSectionA [htAttr "class" "entries-section", htAttr "id" sid]
        ("\n    " ^ htH2 (stitle ^ " " ^ htAA [htAttr "href" (rel_root ^ section_page sid)] "(with formulas)") ^
         "\n    " ^ htUlA [htAttr "class" "entry-index"] ("\n" ^ String.concat (List.rev items) ^ "    ") ^ "\n  ") ^ "\n")
      sections)
  end;

fun make_html_head (page_title: string, rel_root: string) =
htCommentOpen ^ " AUTO-GENERATED FILE -- DO NOT EDIT DIRECTLY BY AI OR HAND.\n     Source files: set_theory_prover/program/newchecker.ML,\n                   set_theory_prover/program/types/typetheory.ML,\n                   set_theory_prover/program/types/foundations.ML,\n                   set_theory_prover/program/types/entries.ML\n     Generator:    set_theory_prover/program/site/MKTD1_html_generator.ML\n     Regenerate:   cd /botworkspace/set_theory_prover/program && poly -q --use MKTD1_html_generator.ML\n" ^ htCommentClose ^ "\n" ^ htDoctype ^ "\n" ^ htHtmlOpenA [htAttr "lang" "en"] ^ "\n" ^ htHead ("\n  " ^ htMetaA [htAttr "charset" "UTF-8"] ^ "\n  " ^ htMetaA [htAttr "name" "viewport", htAttr "content" "width=device-width, initial-scale=1.0"] ^ "\n  " ^ htTitle page_title ^ "\n  " ^ htScript ("\n    window.MathJax = {\n      tex: {\n        inlineMath: [['\\\\(', '\\\\)']],\n        displayMath: [['\\\\[', '\\\\]']],\n        packages: {'[+]': ['ams', 'color', 'noerrors', 'noundefined']}\n      },\n      startup: { typeset: true }\n    };\n  ") ^ "\n  " ^ htScriptA [htAttr "id" "MathJax-script", htFlag "async", htAttr "src" "https://cdn.jsdelivr.net/npm/mathjax@3/es5/tex-mml-chtml.js"] "" ^ "\n  " ^ pages_css_link rel_root ^ "\n  " ^ formula_display_assets rel_root ^ "\n  " ^ htScriptA [htAttr "src" (rel_root ^ "../js/proof_tree_collapse.js"), htFlag "defer"] "" ^ "\n") ^ "\n" ^ htBodyOpenA [htAttr "class" "mode-unicode hide-ansii"] ^ "\n";

(* [WHY] what produced this page; shown at the top (html_common.ML, page_provenance_html) *)
fun provenance_html (rel_root: string) =
  page_provenance_html {generator = "set_theory_prover/program/site/MKTD1_html_generator.ML",
                        sources_html = htCode "newchecker.ML" ^ " and " ^ htCode "types/entries.ML",
                        rel_root = rel_root, changelog = true};

fun make_header_content (page_title: string, subtitle_html: string, rel_root: string, show_toc: bool) =
"  " ^ htHeader ("\n    " ^ htDivA [htAttr "class" "header-inner"] ("\n      " ^ provenance_html rel_root ^ "\n      " ^ htNavA [htAttr "class" "nav-bar"] ("\n        " ^ htAA [htAttr "class" "nav-link obelisk-portal-link", htAttr "href" (rel_root ^ "../index.html")] ("Obelisk Portal") ^ "\n        " ^ htAA [htAttr "class" "nav-link", htAttr "href" (rel_root ^ entries_page)] ("All Entries (" ^ full_range_html ^ ")") ^ "\n        " ^ String.concat (map (fn (href, label) => htAA [htAttr "class" "nav-link", htAttr "href" (rel_root ^ href)] label ^ "\n        ") (other_systems_nav nameMKTD1)) ^ htAA [htAttr "class" "nav-link", htAttr "href" (rel_root ^ "proofs.html")] ("Theorems &amp; Rules") ^ "\n        " ^ htAA [htAttr "class" "nav-link", htAttr "href" (rel_root ^ "symbols.html")] ("Symbol &amp; Type Index") ^ "\n        " ^ htAA [htAttr "class" "nav-link", htAttr "href" (rel_root ^ "dependent_types.html")] ("Dependent Types") ^ "\n        " ^ htAA [htAttr "class" "nav-link", htAttr "href" (rel_root ^ "metatheory.html")] "Metatheory" ^ "\n        " ^ htAA [htAttr "class" "nav-link", htAttr "href" (rel_root ^ "theory_db.json")] ("JSON DB") ^ "\n        " ^ htAA [htAttr "class" "nav-link", htAttr "href" (rel_root ^ "../repl.html")] ("Interactive REPL") ^ "\n      ") ^ "\n      " ^ htH1 page_title ^ "\n      " ^ htPA [htAttr "class" "subtitle"] subtitle_html ^ "\n      " ^ htDivA [htAttr "class" "controls-bar"] ("\n        " ^ htDivA [htAttr "class" "control-group"] ("\n          " ^ htSpanA [htAttr "class" "control-label"] ("Formula Display:") ^ "\n          " ^ formula_toggle_button ("latex", "Hide LaTeX", false) ^ "\n          " ^ formula_toggle_button ("unicode", "Hide Unicode", false) ^ "\n          " ^ formula_toggle_button ("ansii", "Hide ASCII", true) ^ "\n          " ^ formula_toggle_button ("schemata", "Hide Schemata of Types", false) ^ "\n        ") ^ "\n        " ^ htDivA [htAttr "class" "control-group"] ("\n          " ^ htSpanA [htAttr "class" "control-label"] ("Proof Trees:") ^ "\n          " ^ htButtonA [htAttr "class" "toggle-btn", htAttr "onclick" "if(window.ProofTreeCollapse)ProofTreeCollapse.expandAll()"] ("Expand All") ^ "\n          " ^ htButtonA [htAttr "class" "toggle-btn", htAttr "onclick" "if(window.ProofTreeCollapse)ProofTreeCollapse.collapseAll()"] ("Collapse All") ^ "\n        ") ^ "\n      ") ^ "\n" ^ (if show_toc then
"      " ^ htNavA [htAttr "class" "toc-nav"] ("\n        " ^ htAA [htAttr "class" "toc-link", htAttr "href" (rel_root ^ section_page "sec-1")] ("1. Propositional Logic (" ^ sec1_range_html ^ ")") ^ "\n        " ^ htAA [htAttr "class" "toc-link", htAttr "href" (rel_root ^ section_page "sec-2")] ("2. Predicate Logic (" ^ sec2_range_html ^ ")") ^ "\n        " ^ htAA [htAttr "class" "toc-link", htAttr "href" (rel_root ^ section_page "sec-3")] ("3. Set/Class Foundations (" ^ sec3_range_html ^ ")") ^ "\n        " ^ htAA [htAttr "class" "toc-link", htAttr "href" (rel_root ^ section_page "sec-4")] ("4. Metalogical Laws (" ^ sec4_range_html ^ ")") ^ "\n        " ^ htAA [htAttr "class" "toc-link", htAttr "href" (rel_root ^ section_page "sec-5")] ("5. Incompleteness Statements (" ^ sec5_range_html ^ ")") ^ "\n      ") ^ "\n"
else "") ^ "    ") ^ "\n  ") ^ "\n";

fun make_html_header (page_title: string, subtitle_html: string, rel_root: string, show_toc: bool) =
  make_html_head (page_title, rel_root) ^ make_header_content (page_title, subtitle_html, rel_root, show_toc) ^ "  " ^ htMainOpen ^ "\n";

(* [WHY] one title and subtitle for every edition of the list of entries (they were typed out
   four times, and still named the former single file newchecker.ML) *)
val entries_title_html = ("Obelisk &mdash; All Entries of " ^ nameMKTD1);
val entries_title_plain = ("Obelisk " ^ g_em_dash ^ (" All Entries of " ^ nameMKTD1));
val entries_subtitle_html =
  (("Every definition, axiom, inference rule and theorem of " ^ nameMKTD1 ^ ", generated by ") ^ htCode "site/MKTD1_html_generator.ML" ^ " from the kernel (" ^ htCode "program/newchecker/" ^ ") and its library (" ^ htCode "program/types/" ^ "). Each symbol in a formula links to its symbol page; the status of an entry says what the kernel has checked.");

val html_header = make_html_header (
  entries_title_html,
  entries_subtitle_html,
  "",
  true
);

val entries_header_html =
  make_html_head (
    entries_title_html ^ " [Top Header]",
    ""
  ) ^ make_header_content (
    entries_title_html,
    entries_subtitle_html,
    "",
    true
  ) ^ htBodyClose ^ "\n" ^ htHtmlClose ^ "\n";



val html_footer =
"  " ^ htMainClose ^ "\n" ^ htBodyClose ^ "\n" ^ htHtmlClose ^ "\n";

val html_footer_sub = html_footer;

fun render_plain_text_entry ((num, title, status, formula, side_cond, comment_str), proof_status) =
  let
    val c_num = clean_plain_text num
    val ename = lookup_entry_name c_num
    val judg_str = lookup_judgements c_num
    val c_title = clean_plain_text title
    val c_status = clean_plain_text status
    val c_formula = clean_plain_text formula
    val c_ast = lookup_typed_ast c_num
    val c_judg = clean_plain_text judg_str
    val c_side = clean_plain_text side_cond
    val c_comment = clean_plain_text comment_str
    val c_proof = clean_plain_text proof_status
    val axms_plain = format_axioms_used_plain ename
    val hide_side = !doNotDisplayTrivialSideConditions andalso is_trivial_side_condition side_cond
  in
    "[" ^ c_num ^ " / " ^ ename ^ "] " ^ c_title ^ " (" ^ c_status ^ ")\n" ^
    "  Name:            " ^ ename ^ "\n" ^
    "  Formula [0]:     " ^ c_formula ^ "\n" ^
    "  Proof Term:      " ^ lookup_prf_constructor ename ^ "\n" ^
    (case axms_plain of
         NONE => ""
       | SOME (a, d, n) =>
           "  Axioms Used:     " ^ a ^ "\n" ^
           "  Definitions Used: " ^ d ^ "\n" ^
           "  Kernel Prf Nodes: " ^ n ^ "\n") ^
    "  Schema of Types: " ^ c_ast ^ "\n" ^
    (if c_judg = "" then "" else "  Judgements [1]:  " ^ c_judg ^ "\n") ^
    (if c_side = "" orelse hide_side then "" else (if ename = "rul_in_t" then "  Side condition:  " else "  Side Cond [1]:   ") ^ c_side ^ "\n") ^
    (if c_comment = "" then "" else "  Kernel Note:     " ^ c_comment ^ "\n") ^
    "  Verification:    " ^ c_proof ^ "\n\n"
  end;

fun render_markdown_entry ((num, title, status, formula, side_cond, comment_str), proof_status) =
  let
    val c_num = clean_plain_text num
    val ename = lookup_entry_name c_num
    val judg_str = lookup_judgements c_num
    val c_title = clean_plain_text title
    val c_status = clean_plain_text status
    val c_formula = clean_plain_text formula
    val c_ast = lookup_typed_ast c_num
    val c_judg = clean_plain_text judg_str
    val c_side = clean_plain_text side_cond
    val c_comment = clean_plain_text comment_str
    val c_proof = clean_plain_text proof_status
    val axms_plain = format_axioms_used_plain ename
    val hide_side = !doNotDisplayTrivialSideConditions andalso is_trivial_side_condition side_cond
  in
    "### " ^ c_num ^ " `" ^ ename ^ ("` " ^ g_em_dash ^ " ") ^ c_title ^ " (" ^ c_status ^ ")\n\n" ^
    "- **Identifier:** `" ^ ename ^ "` (entry `" ^ c_num ^ "`, kind: `" ^ c_status ^ "`, status: `" ^ c_proof ^ "`)\n" ^
    "- **Formula (Unicode):** `" ^ c_formula ^ "`\n" ^
    "- **Schema of Types (Unicode):** `" ^ c_ast ^ "`\n" ^
    "- **Proof Term:** `" ^ lookup_prf_constructor ename ^ "`\n" ^
    (case axms_plain of
         NONE => ""
       | SOME (a, d, n) =>
           "- **Axioms Used:** `" ^ a ^ "`\n" ^
           "- **Definitions Used:** `" ^ d ^ "`\n" ^
           "- **Kernel Prf Nodes:** `" ^ n ^ "`\n") ^
    (if c_judg = "" then "" else "- **Judgements:** `" ^ c_judg ^ "`\n") ^
    (if c_side = "" orelse hide_side then "" else "- **Side Condition:** `" ^ c_side ^ "`\n") ^
    (if c_comment = "" then "" else "- **Kernel Note:** " ^ c_comment ^ "\n") ^
    "- **Standalone Certificate:** [proofs/" ^ ename ^ ".html](proofs/" ^ ename ^ ".html)\n\n"
  end;

fun render_markdown_index (doc_title: string, doc_subtitle: string, entries) =
  let
    fun filter_sec prefix =
      List.filter (fn ((num, _, _, _, _, _), _) => String.isPrefix prefix (clean_plain_text num)) entries
    fun render_sec_md (sec_id, prefix, range_str) =
      let
        val sec_entries = filter_sec prefix
      in
        if List.null sec_entries then ""
        else
          let
            val (_, sec_title, sec_desc) = section_info (prefix ^ "01")
            val clean_sec_title = str_replace "&ndash;" "-" (str_replace "&mdash;" "--" (str_replace "&amp;" "&" sec_title))
            val clean_sec_desc = str_replace "&ndash;" "-" (str_replace "&mdash;" "--" (str_replace "&amp;" "&" sec_desc))
          in
            "## " ^ clean_sec_title ^ " (" ^ range_str ^ ")\n\n" ^
            clean_sec_desc ^ "\n\n" ^
            String.concat (List.map render_markdown_entry sec_entries)
          end
      end
  in
    htCommentOpen ^ " AUTO-GENERATED FILE -- DO NOT EDIT DIRECTLY BY AI OR HAND.\n     Source files: set_theory_prover/program/newchecker.ML,\n                   set_theory_prover/program/types/typetheory.ML,\n                   set_theory_prover/program/types/foundations.ML,\n                   set_theory_prover/program/types/entries.ML\n     Generator:    set_theory_prover/program/site/MKTD1_html_generator.ML\n     Regenerate:   cd /botworkspace/set_theory_prover/program && poly -q --use export_MKTD1.ML\n" ^ htCommentClose ^ "\n\n# " ^ doc_title ^ "\n\n" ^ doc_subtitle ^ ("\n\n- **Machine-Readable JSON Database:** [theory_db.json](theory_db.json)\n- **" ^ nameMKTD3 ^ "-system Formulas-as-Types Markdown:** [" ^ mktd3_library_stem ^ ".md](" ^ mktd3_library_stem ^ ".md)\n- **" ^ nameMKTD3 ^ "-system JSON Database:** [" ^ mktd3_library_stem ^ ".json](" ^ mktd3_library_stem ^ ".json)\n- **Plain-Text Specification:** [") ^ entries_stem ^ ".txt](" ^ entries_stem ^ ".txt)\n\n" ^ render_sec_md ("sec-1", "1.", sec1_range_plain) ^ render_sec_md ("sec-2", "2.", sec2_range_plain) ^ render_sec_md ("sec-3", "3.", sec3_range_plain) ^ render_sec_md ("sec-4", "4.", sec4_range_plain) ^ render_sec_md ("sec-5", "5.", sec5_range_plain)
  end;

fun entry_to_json (((num, title, status, formula, side_cond, comment_str), proof_status), idx) =
  let
    val c_num = clean_plain_text num
    val ename = lookup_entry_name c_num
    val judg_str = lookup_judgements c_num
    val c_title = clean_plain_text title
    val c_status = clean_plain_text status
    val c_formula = clean_plain_text formula
    val c_ast = lookup_typed_ast c_num
    val c_judg = clean_plain_text judg_str
    val c_side = clean_plain_text side_cond
    val c_comment = clean_plain_text comment_str
    val c_proof = clean_plain_text proof_status
    fun linked_json markup = json_escape (scoped_symbol_links InMKTD1 false markup)
    val html_formula = render_occurrences UnicodeView "" ename false formula
    val latex_formula = render_occurrences LatexView "" ename false formula
    val html_judg = linkify_unicode_html (ansi_to_html judg_str)
    val latex_judg = to_latex_linked judg_str
    val html_side = if ename = "rul_in_t" then transfer_condition_html "" else linkify_unicode_html (ansi_to_html side_cond)
    val latex_side = if ename = "rul_in_t" then
      "\\text{" ^ transfer_condition (fn (name, label) =>
        "\\href{" ^ entry_proof_page name ^ "}{" ^ label ^ "}") ^ "}"
      else to_latex_linked side_cond
    val (axms_used_list, defs_used_list) = lookup_thm_axioms_and_defs_used ename
    val axms_json =
      "[" ^ String.concatWith ", " (List.map (fn s => "\"" ^ json_escape s ^ "\"") axms_used_list) ^ "]"
    val defs_json =
      "[" ^ String.concatWith ", " (List.map (fn s => "\"" ^ json_escape s ^ "\"") defs_used_list) ^ "]"
    (* null when the entry has no kernel proof: then nothing is known *)
    val (core_only_json, exts_json) =
      case lookup_extensions_used ename of
          NONE => ("null", "null")
        | SOME es =>
            (if List.null es then "true" else "false",
             "[" ^ String.concatWith ", " (List.map (fn s => "\"" ^ json_escape s ^ "\"") es) ^ "]")
  in
    "    {\n" ^
    "      \"index\": " ^ Int.toString idx ^ ",\n" ^
    "      \"name\": \"" ^ json_escape ename ^ "\",\n" ^
    "      \"id\": \"" ^ json_escape ename ^ "\",\n" ^
    "      \"legacy_id\": \"item-" ^ json_escape c_num ^ "\",\n" ^
    (* [WHY] Names used until a rename (types/entries.ML, former_entry_names), so that readers of
       the report (tools/check_references.py) resolve old references in the book and the site. *)
    "      \"former_names\": [" ^
      String.concatWith ", " (List.map (fn (old, _) => "\"" ^ json_escape old ^ "\"")
                                (List.filter (fn (_, n) => n = ename) former_entry_names)) ^ "],\n" ^
    "      \"num\": \"" ^ json_escape c_num ^ "\",\n" ^
    "      \"title\": \"" ^ json_escape c_title ^ "\",\n" ^
    "      \"kind\": \"" ^ json_escape c_status ^ "\",\n" ^
    "      \"status\": \"" ^ json_escape c_proof ^ "\",\n" ^
    "      \"formula_unicode\": \"" ^ json_escape c_formula ^ "\",\n" ^
    "      \"prf_constructor\": \"" ^ json_escape (lookup_prf_constructor ename) ^ "\",\n" ^
    "      \"axioms_used\": " ^ axms_json ^ ",\n" ^
    "      \"defs_used\": " ^ defs_json ^ ",\n" ^
    "      \"core_only\": " ^ core_only_json ^ ",\n" ^
    "      \"extensions_used\": " ^ exts_json ^ ",\n" ^
    "      \"schema_of_types_unicode\": \"" ^ json_escape c_ast ^ "\",\n" ^
    "      \"kernel_ast_unicode\": \"" ^ json_escape c_ast ^ "\",\n" ^
    "      \"formula_unicode_html\": \"" ^ linked_json html_formula ^ "\",\n" ^
    "      \"formula_latex_linked\": \"" ^ linked_json latex_formula ^ "\",\n" ^
    "      \"judgements_unicode\": \"" ^ json_escape c_judg ^ "\",\n" ^
    "      \"judgements_unicode_html\": \"" ^ linked_json html_judg ^ "\",\n" ^
    "      \"judgements_latex_linked\": \"" ^ linked_json latex_judg ^ "\",\n" ^
    "      \"side_condition_unicode\": \"" ^ json_escape c_side ^ "\",\n" ^
    "      \"side_condition_unicode_html\": \"" ^ linked_json html_side ^ "\",\n" ^
    "      \"side_condition_latex_linked\": \"" ^ linked_json latex_side ^ "\",\n" ^
    "      \"comment\": \"" ^ json_escape c_comment ^ "\",\n" ^
    "      \"verification\": \"" ^ json_escape c_proof ^ "\"\n" ^
    "    }"
  end;

fun render_json_db entries =
  let
    fun number_list [] _ = []
      | number_list (x :: xs) i = (x, i) :: number_list xs (i + 1)
    val numbered = number_list entries 1
    val items = List.map entry_to_json numbered
    fun filter_sec prefix =
      List.filter (fn (((num, _, _, _, _, _), _), _) => String.isPrefix prefix (clean_plain_text num)) numbered
    fun render_sec_json (sec_id, prefix, range_str) =
      let
        val (_, sec_title, sec_desc) = section_info (prefix ^ "01")
        val sec_items = List.map entry_to_json (filter_sec prefix)
      in
        "    {\n" ^
        "      \"id\": \"" ^ json_escape sec_id ^ "\",\n" ^
        "      \"title\": \"" ^ json_escape (str_replace "&ndash;" "-" sec_title) ^ "\",\n" ^
        "      \"range\": \"" ^ json_escape range_str ^ "\",\n" ^
        "      \"description\": \"" ^ json_escape (str_replace "&ndash;" "-" sec_desc) ^ "\",\n" ^
        "      \"entries\": [\n" ^
        String.concatWith ",\n" sec_items ^ "\n" ^
        "      ]\n" ^
        "    }"
      end
    val sections_json = [
      render_sec_json ("sec-1", "1.", sec1_range_plain),
      render_sec_json ("sec-2", "2.", sec2_range_plain),
      render_sec_json ("sec-3", "3.", sec3_range_plain),
      render_sec_json ("sec-4", "4.", sec4_range_plain),
      render_sec_json ("sec-5", "5.", sec5_range_plain)
    ]
  in
    "{\n" ^
    "  \"_provenance\": \"AUTO-GENERATED by set_theory_prover/program/site/MKTD1_html_generator.ML from newchecker.ML. DO NOT EDIT BY AI OR HAND.\",\n" ^
    "  \"generator\": \"set_theory_prover/program/site/MKTD1_html_generator.ML\",\n" ^
    "  \"source\": \"set_theory_prover/program/newchecker.ML\",\n" ^
    "  \"regeneration_command\": \"cd /botworkspace/set_theory_prover/program && poly -q --use export_MKTD1.ML\",\n" ^
    "  \"entry_count\": " ^ Int.toString (List.length entries) ^ ",\n" ^
    "  \"sections\": [\n" ^
    String.concatWith ",\n" sections_json ^ "\n" ^
    "  ],\n" ^
    "  \"entries\": [\n" ^
    String.concatWith ",\n" items ^ "\n" ^
    "  ]\n" ^
    "}\n"
  end;


(* [WHY] #8086: the export owns generated/proofs/ and generated/symbols/. Every page written there
   is recorded, and prune_unwritten_proofs deletes the others at the end of the export (retired
   copies such as item-<num>.html or symbols/values-pred.html, pages under former names, pages of
   removed entries). *)
fun lemma_statement_page name = "theorems/" ^ name ^ ".html";

val written_proof_pages : string list ref = ref [];

fun write_both rel_path content =
  let
    val scoped = String.isSuffix ".html" rel_path andalso
      (String.isPrefix "proofs/" rel_path orelse String.isPrefix "theorems/" rel_path orelse
       String.isPrefix "sections/" rel_path orelse
       List.exists (fn name => name = rel_path)
         [entries_page, entries_header_page, "proofs.html", "dependent_types.html",
          "metatheory.html", outline_mktd1_stem ^ ".html"])
    val _ = write_file (generated_out_dir ^ "/" ^ rel_path)
      (if scoped then
         let val marker = htOpenA "p" (htClass "subtitle")
             val (head, rest) = Substring.position marker (Substring.full content)
             val labelled = if Substring.isEmpty rest then content else
               Substring.string head ^ marker ^ (nameMKTD1 ^ " &middot; ") ^
               Substring.string (Substring.triml (size marker) rest)
         in theory_html InMKTD1 false labelled end
       else content)
    val _ =
      if List.exists (fn prefix => String.isPrefix prefix rel_path) ["proofs/", "symbols/", "theorems/"]
      then written_proof_pages := rel_path :: !written_proof_pages
      else ()
  in
    ()
  end;

(* Standalone references for registered symbols outside the numbered index. *)
fun write_symbol_references () =
  let
    fun list_block items =
      htUl ("\n" ^ String.concatWith "\n" items ^ "\n")

    fun page key path status formula =
      let
        val (kind,s,n) = key
        fun uses name =
          case List.find (fn (id,_) => id=name) (!entry_occurrences) of
              SOME (_,(_,items)) =>
                Vector.exists (fn (PrintOccurrence.Named k,_) => k=key | _ => false) items
            | NONE => false
        val entries = List.filter (uses o #1) entry_registry
        fun entry_item (name,_) =
          htLi (htAA [htAttr "href" (name ^ ".html")] (html_escape name))

        val back = htAA [htAttr "href" "defined_symbols.html"] "Defined symbols"
        val header = make_html_header (html_escape s,back,"../",false)
        val summary = htP (symbol_category key ^ " of arity " ^ Int.toString n ^ ". " ^ status)
        val explanation =
          if s = "PureGraph" andalso kind = PrintOccurrence.Predicate then
            [htP ("Every member of the graph is an ordered pair of sets. " ^
                  "For example, the empty graph satisfies PureGraph because it has no members. " ^
                  "So does a graph whose only member is the ordered pair (a, b), " ^
                  "whenever a and b are sets.")]
          else []
        val definition =
          case formula of
              NONE => []
            | SOME fm =>
                let
                  val marked = capture_occurrences (fn () =>
                    (with_show_types false (fn () => Truth.Expression.dStr dStr_init fm), ""))
                  val _ = entry_occurrences := (path,marked) :: !entry_occurrences
                in
                  [htH2 "Defining formula",
                   htPre (render_occurrences UnicodeView ("../" ^ entries_page) path false "")]
                end
        val index =
          if null entries then []
          else [htH2 "Index uses", list_block (map entry_item entries)]
        val body = String.concatWith "\n" ([summary] @ explanation @ definition @ index)
      in
        write_both path (header ^ body ^ "\n" ^ html_footer_sub)
      end
    fun registered (key,name) =
      let val path = registered_reference name
      in
        if List.exists (fn (id,_) => id=name) entry_registry then ()
        else if KernelDefinitions.is_binder_definition name then
          page key path "Registered binder definition."
            (SOME (KernelDefinitions.binder_canonical_formula name))
        else
          let
            val cert = KernelDefinitions.lookup_cert name
            val status =
              case KernelDefinitions.def_unchecked_assumption cert of
                  NONE => "Checked definition."
                | SOME dep => "Assumes " ^ html_escape dep ^ "."
          in page key path status (SOME (KernelDefinitions.def_formula cert)) end
      end
    val _ = List.app registered symbol_definitions
    val _ = List.app (fn (key,path) =>
      page key path "This symbol has no registered defining formula." NONE) (!observed_symbols)

    fun item (key as (_,s,_),name) =
      htLi (htAA [htAttr "href" ("../" ^ registered_reference name)] (html_escape s) ^
            " (" ^ symbol_category key ^ ")")
    val header = make_html_header
      ("Defined symbols", ("Definitions and binders registered in " ^ nameMKTD1 ^ "."), "../", false)
    val directory = list_block (map item symbol_definitions)
  in
    write_both "proofs/defined_symbols.html" (header ^ directory ^ "\n" ^ html_footer_sub)
  end;

fun prune_unwritten_in dir =
  let
    val d = OS.FileSys.openDir (generated_out_dir ^ "/" ^ dir)
    fun loop acc = case OS.FileSys.readDir d of NONE => acc | SOME f => loop (f :: acc)
    val files = loop []
    val _ = OS.FileSys.closeDir d
    fun written f = List.exists (fn p => p = dir ^ "/" ^ f) (!written_proof_pages)
    val stale = List.filter (fn f => String.isSuffix ".html" f andalso not (written f)) files
  in
    List.app (fn f => remove_generated (dir ^ "/" ^ f)) stale;
    print ("Removed " ^ Int.toString (List.length stale) ^ " stale pages from generated/" ^ dir ^ "\n")
  end
  handle OS.SysErr _ => ();

fun prune_unwritten_proofs () = List.app prune_unwritten_in ["proofs", "symbols", "theorems"];

use "site/symbol_pages.ML";
use "site/ast_linked_printer.ML";

val personal_sym_count_str = Int.toString (List.length personal_symbol_pages);

val registry_tokens =
  List.map (fn item as (_, href, _, _) =>
    (item, if href = "symbols/typing-colon.html" then "Judgement symbol"
           else "Operator / Connective / Constant")) utf8_operators @
  List.map (fn item => (item, "Type / Predicate / Function / Variable")) word_symbols;

(* Render Algorithmic Symbol & Type Index Table (generated/symbols.html) *)
fun render_symbols_page () =
  let
    fun render_sym_row (idx, (sym, href, desc, ltx), cat_label) =
      let
        val target_num =
          if href = "symbols/typing-colon.html" then judgementWord
          else if String.isPrefix "symbols/" href then "SYM"
          else if String.isPrefix "#" href then String.extract (href, 1, NONE)
          else href
        val full_href =
          if String.isPrefix "symbols/" href then href
          else entries_page ^ href
        val destinations =
          case List.find (fn (slug,_,sys) => sys = InBoth andalso href = "symbols/" ^ slug) symbol_roles of
              SOME (slug,_,_) => theory_choices "symbols/" slug
            | NONE => htCode (html_escape full_href)
        val sym_html = html_escape sym
        val sym_ansii = html_escape (trim_spaces (unicode_str_to_ansii sym))
      in
        "      " ^ htTrA [htAttr "id" ("sym-" ^ Int.toString idx), htAttr "class" "external-row"] ("\n        " ^ htTdA [htAttr "class" "external-num"] (htAA [htAttr "href" full_href, htAttr "class" "num-anchor"] (html_escape target_num)) ^ "\n        " ^ htTdA [htAttr "class" "external-entity"] ("\n          " ^ htTableA [htAttr "class" "internal-entity-table"] ("\n            " ^ htTbody ("\n            " ^ htTrA [htAttr "class" "row-unicode"] ("\n              " ^ htThA [htAttr "class" "field-name"] ("Symbol (Unicode)") ^ "\n              " ^ htTdA [htAttr "class" "field-value formula-cell"] ("\n                " ^ htDivA [htAttr "class" "formula-unicode"] (htAA [htAttr "href" full_href, htAttr "class" "sym-link"] sym_html) ^ "\n              ") ^ "\n            ") ^ "\n            " ^ htTrA [htAttr "class" "row-latex"] ("\n              " ^ htThA [htAttr "class" "field-name"] ("Symbol (LaTeX)") ^ "\n              " ^ htTdA [htAttr "class" "field-value formula-cell"] ("\n                " ^ htDivA [htAttr "class" "formula-latex"] ("\\(\\href{" ^ full_href ^ "}{" ^ ltx ^ "}\\) &nbsp; " ^ htCodeA [htAttr "style" "font-size:0.82rem; color:#94a3b8;"] (html_escape ltx)) ^ "\n              ") ^ "\n            ") ^ "\n            " ^ htTrA [htAttr "class" "row-ansii"] ("\n              " ^ htThA [htAttr "class" "field-name"] ("Symbol (ASCII)") ^ "\n              " ^ htTdA [htAttr "class" "field-value formula-cell"] ("\n                " ^ htDivA [htAttr "class" "formula-ansii"] (htAA [htAttr "href" full_href, htAttr "class" "sym-link"] (htCode sym_ansii)) ^ "\n              ") ^ "\n            ") ^ "\n            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] "Category" ^ "\n              " ^ htTdA [htAttr "class" "field-value"] (htSpanA [htAttr "class" "badge badge-def"] cat_label) ^ "\n            ") ^ "\n            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] "Page" ^ "\n              " ^ htTdA [htAttr "class" "field-value entry-title-cell"] (htAA [htAttr "href" full_href, htAttr "class" "sym-link"] (html_escape desc) ^ " &mdash; " ^ destinations) ^ "\n            ") ^ "\n            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] ("Definition (Formal or Natural-Language)") ^ "\n              " ^ htTdA [htAttr "class" "field-value"] (symbol_formal_or_natural_def (sym, href, desc)) ^ "\n            ") ^ "\n            ") ^ "\n          ") ^ "\n        ") ^ "\n      ") ^ "\n"
      end

    fun number_tagged _ [] = []
      | number_tagged i ((item, tag) :: rest) = (i, item, tag) :: number_tagged (i + 1) rest

    val tagged_all =
      registry_tokens

    val rows = List.map render_sym_row (number_tagged 1 tagged_all)
    val hdr = make_html_header (
      "Obelisk Proof Assistant &mdash; Symbols, Types &amp; Variables Architecture",
      "Features 3 Dedicated Multi-Column Tables (" ^ htAA [htAttr "href" "#symbols-table", htAttr "style" "color: #38bdf8;"] ("1. Symbols") ^ " &middot; " ^ htAA [htAttr "href" "#types-table", htAttr "style" "color: #38bdf8;"] ("2. Types") ^ " &middot; " ^ htAA [htAttr "href" "#variables-table", htAttr "style" "color: #38bdf8;"] ("3. Variables") ^ ") + Complete Token Registry (" ^ Int.toString (List.length tagged_all) ^ " entries) + " ^ htAA [htAttr "href" "symbols/index.html", htAttr "style" "color: #38bdf8;"] (personal_sym_count_str ^ " Symbol Pages") ^ ".",
      "",
      false
    )
    val body =
      render_three_structured_tables () ^ "  " ^ htSectionA [htAttr "class" "entries-section", htAttr "id" "symbols-index"] ("\n    " ^ htDivA [htAttr "class" "section-header"] ("\n      " ^ htH2 ("4. Complete Algorithmic Token Registry (" ^ Int.toString (List.length tagged_all) ^ " Entries)") ^ "\n      " ^ htPA [htAttr "class" "section-desc"] ("Links lead to symbol pages and kernel entries.") ^ "\n    ") ^ "\n    " ^ htDivA [htAttr "class" "table-container"] ("\n      " ^ htTableA [htAttr "class" "section-external-table"] ("\n        " ^ htThead ("\n          " ^ htTr ("\n            " ^ htThA [htAttr "class" "col-num"] "Target" ^ "\n            " ^ htThA [htAttr "class" "col-entity"] ("Symbol Registry Record (Vertical Field Table)") ^ "\n          ") ^ "\n        ") ^ "\n        " ^ htTbody ("\n" ^ String.concat rows ^ "        ") ^ "\n      ") ^ "\n    ") ^ "\n  ") ^ "\n"
  in
    hdr ^ body ^ html_footer
  end;

(* Render Pure-Text & Markdown Symbol Mirrors (generated/symbols.txt & generated/symbols.md) *)
fun render_symbols_plain_text () =
  let
    fun number_tagged _ [] = []
      | number_tagged i ((item, tag) :: rest) = (i, item, tag) :: number_tagged (i + 1) rest
    val tagged_all =
      registry_tokens
    fun render_row (idx, (sym, href, desc, ltx), cat_label) =
      let
        val sym_ansii = trim_spaces (unicode_str_to_ansii sym)
        val def_txt = clean_plain_text (symbol_formal_or_natural_def (sym, href, desc))
      in
        "[" ^ Int.toString idx ^ "] " ^ sym ^ "  (ASCII: " ^ sym_ansii ^ " | LaTeX: " ^ ltx ^ ")\n" ^
        "  Category: " ^ cat_label ^ "\n" ^
        "  Target:   " ^ href ^ " -- " ^ desc ^ "\n" ^
        "  Meaning:  " ^ def_txt ^ "\n\n"
      end
    val hdr =
      "===============================================================================\n" ^
      "AUTO-GENERATED BY set_theory_prover/program/site/MKTD1_html_generator.ML\n" ^
      "SOURCE: set_theory_prover/program/site/MKTD1_html_generator.ML & program/site/symbol_pages.ML\n" ^
      "REGENERATE: cd /botworkspace/set_theory_prover/program && poly -q --use MKTD1_html_generator.ML </dev/null\n" ^
      "OBELISK PROOF ASSISTANT -- ALGORITHMIC SYMBOL, TYPE & VARIABLE REGISTRY (" ^
      Int.toString (List.length tagged_all) ^ " TOKENS, " ^ personal_sym_count_str ^ " SYMBOL PAGES)\n" ^
      "===============================================================================\n\n"
  in
    hdr ^ String.concat (List.map render_row (number_tagged 1 tagged_all))
  end;

fun render_symbols_markdown () =
  let
    fun number_tagged _ [] = []
      | number_tagged i ((item, tag) :: rest) = (i, item, tag) :: number_tagged (i + 1) rest
    val tagged_all =
      registry_tokens
    fun render_row (idx, (sym, href, desc, ltx), cat_label) =
      let
        val sym_ansii = trim_spaces (unicode_str_to_ansii sym)
        val def_txt = clean_plain_text (symbol_formal_or_natural_def (sym, href, desc))
      in
        "### " ^ Int.toString idx ^ ". `" ^ sym ^ "` (" ^ desc ^ ")\n" ^
        "- **ASCII**: `" ^ sym_ansii ^ "`\n" ^
        "- **LaTeX**: `" ^ ltx ^ "`\n" ^
        "- **Category**: " ^ cat_label ^ "\n" ^
        "- **Reference Page**: `" ^ href ^ "`\n" ^
        "- **Definition**: " ^ def_txt ^ "\n\n"
      end
    val hdr =
      htCommentOpen ^ " AUTO-GENERATED BY set_theory_prover/program/site/MKTD1_html_generator.ML " ^ htCommentClose ^ "\n" ^ ("# Obelisk Proof Assistant " ^ g_em_dash ^ " Algorithmic Symbol, Type & Variable Registry\n\n") ^ "Lightweight Markdown mirror of `generated/symbols.html` (" ^ Int.toString (List.length tagged_all) ^ " registered tokens and " ^ personal_sym_count_str ^ " symbol reference pages).\n\n"
  in
    hdr ^ String.concat (List.map render_row (number_tagged 1 tagged_all))
  end;

(* Render ML-Generated Changelog Page (generated/changelog.html) *)
fun render_changelog_page () =
  let
    val hdr = make_html_header (
      "Obelisk Proof Assistant &mdash; Changelog &amp; Revision History",
      ("Formal audit trail of added, renumbered, and refined kernel entities, proof compilers, and presentation pipelines in " ^ nameMKTD1 ^ " and " ^ nameMKTD3 ^ "."),
      "",
      false
    )
    val body =
      "  " ^ htSectionA [htAttr "class" "entries-section", htAttr "id" "changelog"] ("\n    " ^ htDivA [htAttr "class" "section-header"] ("\n      " ^ htH2 ("Changelog &amp; Revision History") ^ "\n      " ^ htPA [htAttr "class" "section-desc"] (("Tracking all formal kernel entity additions, renumberings, and presentation pipeline enhancements across " ^ nameMKTD1 ^ "-system (" ^ nameMKTD1 ^ "-prover, " ^ nameMKTD1 ^ "-theory) and " ^ nameMKTD3 ^ "-system (" ^ nameMKTD3 ^ "-prover, " ^ nameMKTD3 ^ "-theory).")) ^ "\n    ") ^ "\n    " ^ htDivA [htAttr "class" "table-container"] ("\n      " ^ htTableA [htAttr "class" "section-external-table"] ("\n        " ^ htThead ("\n          " ^ htTr ("\n            " ^ htThA [htAttr "class" "col-num"] "Release" ^ "\n            " ^ htThA [htAttr "class" "col-entity"] ("Changelog Record (Internal Table)") ^ "\n          ") ^ "\n        ") ^ "\n        " ^ htTbody ("\n          " ^ htTrA [htAttr "id" "rel-1-5-0", htAttr "class" "external-row"] ("\n            " ^ htTdA [htAttr "class" "external-num"] (htAA [htAttr "href" "#rel-1-5-0", htAttr "class" "num-anchor"] "1.5.0") ^ "\n            " ^ htTdA [htAttr "class" "external-entity"] ("\n              " ^ htTableA [htAttr "class" "internal-entity-table"] ("\n                " ^ htTbody ("\n                  " ^ htTr (htThA [htAttr "class" "field-name"] ("Version &amp; Date") ^ htTdA [htAttr "class" "field-value"] (htStrong "v1.5.0" ^ " &middot; " ^ build_stamp_html "")) ^ "\n                  " ^ htTr (htThA [htAttr "class" "field-name"] ("Gentzen Inference Bar &amp; Term Sort") ^ htTdA [htAttr "class" "field-value"] ("Rendered primitive and derived inference rules (rul_modus_ponens, rul_forall_abstraction&ndash;rul_generalisation) with a true horizontal Gentzen inference line across LaTeX (" ^ htCode "\\dfrac" ^ "), HTML Unicode, and ASCII, and standardized the polymorphic term-expression sort name to " ^ htCode "Term" ^ " (" ^ htCode "Term.Expression" ^ ").")) ^ "\n                  " ^ htTr (htThA [htAttr "class" "field-name"] ("Index Audit (axm_prop_weakening&ndash;thm_second_incompleteness) &amp; Dynamic Build Timestamps") ^ htTdA [htAttr "class" "field-value"] ("Aligned brace nesting in def_class_lists " ^ htCode "def_class_lists" ^ " with def_dunaev_ordered_pair&ndash;thm_dunaev_second_projection " ^ htCode "def_dunaev_ordered_pair" ^ ", corrected def_is_cardinal " ^ htCode "def_is_cardinal" ^ " to Definition and axm_meta_generalisation antiquotation " ^ htCode "&LeftDoubleBracket;A&RightDoubleBracket;" ^ ", grounded " ^ htCode ("&empty; set") ^ " explicitly in axm_omega_is_set " ^ htCode "axm_omega_is_set" ^ " and axm_heredity " ^ htCode "axm_heredity" ^ ", and enabled automatic UTC build timestamps and Git commit hash generation.")) ^ "\n                ") ^ "\n              ") ^ "\n            ") ^ "\n          ") ^ "\n          " ^ htTrA [htAttr "id" "rel-1-4-0", htAttr "class" "external-row"] ("\n            " ^ htTdA [htAttr "class" "external-num"] (htAA [htAttr "href" "#rel-1-4-0", htAttr "class" "num-anchor"] "1.4.0") ^ "\n            " ^ htTdA [htAttr "class" "external-entity"] ("\n              " ^ htTableA [htAttr "class" "internal-entity-table"] ("\n                " ^ htTbody ("\n                  " ^ htTr (htThA [htAttr "class" "field-name"] ("Version &amp; Date") ^ htTdA [htAttr "class" "field-value"] (htStrong ("v1.4.0 &mdash; 2026-11-20"))) ^ "\n                  " ^ htTr (htThA [htAttr "class" "field-name"] ("Transfinite Recursion &amp; Von Neumann Hierarchy") ^ htTdA [htAttr "class" "field-value"] ("Conditional transfinite-recursion and hierarchy results on " ^ htCode "On" ^ " and the Von Neumann Cumulative Hierarchy " ^ htCode "V_&alpha;" ^ " in " ^ htCode (nameMKTD1 ^ "-system") ^ " (entries def_domain_restriction&ndash;thm_von_neumann_hierarchy_by_transfinite_recursion: " ^ htCode "def_domain_restriction" ^ ", " ^ htCode "def_transfinite_approximation" ^ ", " ^ htCode "def_transfinite_recursion_graph" ^ ", " ^ htCode "def_von_neumann_step_generator" ^ ", " ^ htCode "thm_transfinite_approx_coherence" ^ ", " ^ htCode "thm_transfinite_recursion_equation" ^ ", " ^ htCode "thm_transfinite_recursion_uniqueness" ^ ", " ^ htCode "thm_von_neumann_hierarchy_by_transfinite_recursion" ^ ") and " ^ htCode (nameMKTD3 ^ "-system") ^ " (" ^ htCode "thm_domain_restriction_elem_iff" ^ "&ndash;" ^ htCode "thm_von_neumann_hierarchy_by_transfinite_recursion_step" ^ ("). Entries thm_approx_coherence_on_overlap and thm_recursion_graph_unique derive approximation coherence and uniqueness for class functions with domain On. " ^ nameMKTD3 ^ " proves restriction membership in thm_domain_restriction_elem_iff. The coherence and uniqueness step theorems assume restriction equality and local recursion equations. The equation step transfers a local equation under value and restriction agreement. The hierarchy step composes two assumed equalities. These results do not construct a global recursion witness. Existence and discharge of the remaining premises are open formalization obligations; see the exact statements on the generated theorem pages."))) ^ "\n                  " ^ htTr (htThA [htAttr "class" "field-name"] ("Reduced Variable Substitution &amp; Dependent Bridges") ^ htTdA [htAttr "class" "field-value"] ("Defined the class conditional " ^ htCode ("SubstVar(t, x, v)") ^ " = IF v = x THEN t ELSE v FI (intended as atomic substitution on codes of variables; the link through Enc is not formalised) inside " ^ htCode (nameMKTD1 ^ "-theory") ^ " (entries def_reduced_var_subst " ^ htCode "def_reduced_var_subst" ^ " and thm_reduced_var_subst_laws " ^ htCode "thm_reduced_var_subst_laws" ^ ") and " ^ htCode (nameMKTD3 ^ "-theory") ^ " (" ^ htCode "thm_reduced_var_subst_hit_and_miss" ^ ", " ^ htCode "thm_reduced_var_subst_diagonal_eval" ^ ", " ^ htCode "thm_reduced_var_subst_idempotent_self" ^ "), dependent &Sigma;/&Pi; family bridges (" ^ htCode "thm_sigma_family_model_dependent_pair_bridge" ^ "&ndash;" ^ htCode "thm_pi_family_model_dependent_product_bridge" ^ "), and unary vs. binary intersection inclusion (" ^ htCode "thm_unary_inter_subset_bin_inter" ^ ").")) ^ "\n                  " ^ htTr (htThA [htAttr "class" "field-name"] ("Complete Section 3 Theorem Verification &amp; Axioms Used Audit") ^ htTdA [htAttr "class" "field-value"] ("Replaced all Section 3 theorem AST placeholders with machine-checked " ^ htCode "Thm" ^ " witnesses (thm_intensionality, thm_ordinals_is_ordinal, thm_family_evaluation, thm_universal_class_inductive&ndash;thm_universal_class_not_cardinal, thm_transitive_class_induction, thm_dunaev_first_projection&ndash;thm_dunaev_second_projection, plus " ^ htCode "thm_intensionality_via_singleton_witness" ^ "&ndash;" ^ htCode "thm_burali_forti_ordinal_proper_class_step" ^ "), standardized theorem status to " ^ htCode "Verified" ^ ", and added automatic " ^ htStrong ("Axioms Used") ^ ", " ^ htStrong ("Definitions Used") ^ ", and " ^ htStrong ("Kernel Prf Nodes") ^ " rows to every theorem.")) ^ "\n                ") ^ "\n              ") ^ "\n            ") ^ "\n          ") ^ "\n          " ^ htTrA [htAttr "id" "rel-1-3-0", htAttr "class" "external-row"] ("\n            " ^ htTdA [htAttr "class" "external-num"] (htAA [htAttr "href" "#rel-1-3-0", htAttr "class" "num-anchor"] "1.3.0") ^ "\n            " ^ htTdA [htAttr "class" "external-entity"] ("\n              " ^ htTableA [htAttr "class" "internal-entity-table"] ("\n                " ^ htTbody ("\n                  " ^ htTr (htThA [htAttr "class" "field-name"] ("Version &amp; Date") ^ htTdA [htAttr "class" "field-value"] (htStrong ("v1.3.0 &mdash; 2026-11-08"))) ^ "\n                  " ^ htTr (htThA [htAttr "class" "field-name"] ("Soundness Resolution (Ticket T1)") ^ htTdA [htAttr "class" "field-value"] ("Resolved Tarski/L&ouml;b risk by retaining soundness axiom exclusively for the non-r.e. theory of the intended model &Fscr; (" ^ htCode "rul_soundness_of_full_theory" ^ "). Omitted base theory &Tscr; soundness to prevent contradiction with G&ouml;del's 2nd Incompleteness and L&ouml;b's Theorem. Documented metatheoretic status (+1 metalogic) and evaluation sublanguage Fm" ^ htSub "0" ^ ".")) ^ "\n                  " ^ htTr (htThA [htAttr "class" "field-name"] ("Completeness Decoupling (Ticket T2)") ^ htTdA [htAttr "class" "field-value"] ("Decoupled entry stm_negation_completeness_of_full_theory into two distinct axiomatic entries: Semantic Completeness of &Fscr; (" ^ htCode "stm_semantic_completeness_of_full_theory" ^ ", eval(&phi;) &rarr; &Fscr; &vdash; &phi;) and Negation-Completeness of &Fscr; (" ^ htCode "stm_negation_completeness_of_full_theory" ^ ", &not;(&Fscr; &vdash; &not;&phi;) &rarr; &Fscr; &vdash; &phi;). Corrected classifications from Definition to Axiom and updated verification tags to Postulated (Kernel Axiom).")) ^ "\n                ") ^ "\n              ") ^ "\n            ") ^ "\n          ") ^ "\n          " ^ htTrA [htAttr "id" "rel-1-2-0", htAttr "class" "external-row"] ("\n            " ^ htTdA [htAttr "class" "external-num"] (htAA [htAttr "href" "#rel-1-2-0", htAttr "class" "num-anchor"] "1.2.0") ^ "\n            " ^ htTdA [htAttr "class" "external-entity"] ("\n              " ^ htTableA [htAttr "class" "internal-entity-table"] ("\n                " ^ htTbody ("\n                  " ^ htTr (htThA [htAttr "class" "field-name"] ("Version &amp; Date") ^ htTdA [htAttr "class" "field-value"] (htStrong ("v1.2.0 &mdash; 2026-11-08") ^ " (Build " ^ htCode "918ea9f" ^ ")")) ^ "\n                  " ^ htTr (htThA [htAttr "class" "field-name"] ("Build Provenance") ^ htTdA [htAttr "class" "field-value"] ("Every generated page footer displays build hash, date, generator provenance, and direct links to source lines and changelog (Ticket W6).")) ^ "\n                  " ^ htTr (htThA [htAttr "class" "field-name"] ("Source Line Links") ^ htTdA [htAttr "class" "field-value"] ("Every kernel entity links directly to its definition line in " ^ htCode "set_theory_prover/program/types/entries.ML" ^ " (Ticket W6).")) ^ "\n                  " ^ htTr (htThA [htAttr "class" "field-name"] ("Proof Walkthroughs") ^ htTdA [htAttr "class" "field-value"] ("Detailed constructor typing rules (ELam, EFn, ECompr, EFst, EApp, ESnd) and derived types, plus worked non-absurdity example " ^ htCode "thm_inter_subset_left" ^ " (Ticket T7).")) ^ "\n                  " ^ htTr (htThA [htAttr "class" "field-name"] ("Notation Disambiguation") ^ htTdA [htAttr "class" "field-value"] ("Disambiguated " ^ htCode ("&LeftDoubleBracket; &RightDoubleBracket;") ^ " (antiquotation vs model evaluation), " ^ htCode ("[ ]") ^ " (relational image vs Dunaev class-lists vs premise lists), and " ^ htCode "Set(X)" ^ " vs " ^ htCode "isSet(X)" ^ ". Defined Contexts &Delta; vs &Gamma; at first use (Ticket T6).")) ^ "\n                ") ^ "\n              ") ^ "\n            ") ^ "\n          ") ^ "\n          " ^ htTrA [htAttr "id" "rel-1-1-0", htAttr "class" "external-row"] ("\n            " ^ htTdA [htAttr "class" "external-num"] (htAA [htAttr "href" "#rel-1-1-0", htAttr "class" "num-anchor"] "1.1.0") ^ "\n            " ^ htTdA [htAttr "class" "external-entity"] ("\n              " ^ htTableA [htAttr "class" "internal-entity-table"] ("\n                " ^ htTbody ("\n                  " ^ htTr (htThA [htAttr "class" "field-name"] ("Version &amp; Date") ^ htTdA [htAttr "class" "field-value"] (htStrong ("v1.1.0 &mdash; 2026-10-24"))) ^ "\n                  " ^ htTr (htThA [htAttr "class" "field-name"] ("Added Entities") ^ htTdA [htAttr "class" "field-value"] ("Added Dunaev Tagged Ordered Pairs (" ^ htCode "def_dunaev_ordered_pair" ^ ", " ^ htCode "thm_dunaev_first_projection" ^ ", " ^ htCode "thm_dunaev_second_projection" ^ ") and Dunaev Class-Lists (" ^ htCode "def_class_lists" ^ " def_class_lists).")) ^ "\n                  " ^ htTr (htThA [htAttr "class" "field-name"] ("Renumbered Entities") ^ htTdA [htAttr "class" "field-value"] ("Appended Dunaev pair definitions after Tarski-Grothendieck Universes (thm_ordinals_cardinal) as def_dunaev_ordered_pair&ndash;thm_dunaev_second_projection; Metalogical Laws shifted to Section 4 (axm_meta_instantiation&ndash;axm_meta_class_comprehension) and Incompleteness to Section 5 (thm_loeb&ndash;thm_second_incompleteness).")) ^ "\n                  " ^ htTr (htThA [htAttr "class" "field-name"] ((nameMKTD3 ^ "-system Library")) ^ htTdA [htAttr "class" "field-value"] ("Published 100 mechanically type-checked lambda-term records (77 Derived Theorems + 16 Definitions + 7 Axioms) in " ^ htCode (mktd3_library_stem ^ ".html") ^ ".")) ^ "\n                ") ^ "\n              ") ^ "\n            ") ^ "\n          ") ^ "\n          " ^ htTrA [htAttr "id" "rel-1-0-0", htAttr "class" "external-row"] ("\n            " ^ htTdA [htAttr "class" "external-num"] (htAA [htAttr "href" "#rel-1-0-0", htAttr "class" "num-anchor"] "1.0.0") ^ "\n            " ^ htTdA [htAttr "class" "external-entity"] ("\n              " ^ htTableA [htAttr "class" "internal-entity-table"] ("\n                " ^ htTbody ("\n                  " ^ htTr (htThA [htAttr "class" "field-name"] ("Version &amp; Date") ^ htTdA [htAttr "class" "field-value"] (htStrong ("v1.0.0 &mdash; 2026-09-15"))) ^ "\n                  " ^ htTr (htThA [htAttr "class" "field-name"] ("Initial Release") ^ htTdA [htAttr "class" "field-value"] ("Complete formalization of Morse-Kelley class theory with Tarski-Grothendieck universes across Sections 1&ndash;5 (106 verified kernel records).")) ^ "\n                ") ^ "\n              ") ^ "\n            ") ^ "\n          ") ^ "\n        ") ^ "\n      ") ^ "\n    ") ^ "\n  ") ^ "\n"
  in
    hdr ^ body ^ html_footer
  end;

(* Render the glossary page (generated/glossary.html) from docs/glossary.txt (program/site/glossary_page.ML).
   [WHY] one source for what words mean; links to index entries are checked against entry_registry. *)
fun render_glossary_page () =
  GlossaryPage.render (List.map (fn (n, _) => n) entry_registry) "../docs/glossary.txt";

fun render_decisions_page () =
  GlossaryPage.render_decisions (List.map (fn (n, _) => n) entry_registry) "../docs/decisions.txt";


(* ---------------- Outline (operator 2026-12-05) ----------------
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
    (* [WHY] Operator 2026-12-05: a library lemma is named lem_<lowercase snake_case>, and each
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
           as in newchecker/09_entries.ML; other shapes print the whole statement. *)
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
    (case outline_evidence (num, kind) of "" => "" | status => "   [" ^ status ^ "]") ^ "\n" ^
    "         " ^ clean_plain_text fm ^ "\n" ^
    (if clean_plain_text side = "" then "" else "         side condition: " ^ clean_plain_text side ^ "\n"))
    rows);

fun outline_html_rows (rows) : string =
  String.concat (List.map (fn (num, kind, name, fm, side) =>
    let
      val numHtml = htSpanA [htAttr "class" "ol-num"] (outline_pad 7 num)
    in
      numHtml ^ htSpanA [htAttr "class" ("ol-kind ol-" ^ hd (String.tokens Char.isSpace kind))] (outline_pad 4 kind) ^
      htAA [htAttr "class" "ol-name", htAttr "href" (if kind = "Lem" then lemma_statement_page name else entry_proof_page name)] (html_escape name) ^
      (case outline_evidence (num, kind) of
          "" => ""
        | status => "   [" ^
            (if status = "kernel proof" orelse status = "checked library proof" then
               htAA [htAttr "href" ("proofs/" ^ derivation_page name)] (html_escape status)
             else html_escape status) ^ "]") ^ "\n" ^
      "         " ^ render_occurrences UnicodeView "" name false fm ^ "\n" ^
      (if clean_plain_text side = "" then ""
       else "         " ^ htSpanA [htAttr "class" "ol-side"] ("side condition: " ^ (if name = "rul_in_t" then transfer_condition_html "" else format_unicode_html_base "" side)) ^ "\n")
    end) rows);

fun theorem_page (number, title, name, row) =
  let val heading = "Theorem " ^ number ^ " &mdash; " ^ title
      val header = make_html_header (heading, htCode name ^ " &middot; " ^
        htAA [htAttr "href" ("../" ^ outline_mktd1_stem ^ ".html")] (nameMKTD1 ^ " outline"), "../", false)
  in header ^ render_sections [("theorem", "Theorem details", "", [row])] ^ html_footer_sub end;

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
    val buckets : (string * (Prf * node) list ref) list ref = ref []
    val printed : derivation_step HashArray.hash = HashArray.hash 65536
    (* one string per distinct sequent, however many proof nodes state it *)
    val keys : string HashArray.hash = HashArray.hash 65536
    fun intern text =
      case HashArray.sub (keys, text) of
          SOME key => key
        | NONE => (HashArray.update (keys, text, text); text)
    fun bucket rule =
      case List.find (fn (label, _) => label = rule) (!buckets) of
          SOME (_, entries) => entries
        | NONE => let val entries = ref []
                  in buckets := (rule, entries) :: !buckets; entries end
    fun rule_name (Prf_id raw : Prf) =
      let val pieces = ref ([] : string list)
          val _ = PolyML.prettyPrint (fn s => pieces := s :: !pieces, 80)
                    (PolyML.prettyRepresentation (raw, 1))
      in case String.tokens (fn c => Char.isSpace c orelse c = #"(")
                            (String.concat (List.rev (!pieces))) of
           rule :: _ => rule
         | [] => raise Fail "Missing proof constructor"
      end
    fun sequent stmt = html_escape (strip_ansi (with_show_types false (fn () =>
                            Stmt.Expression.dStr dStr_init stmt)))
    fun example beforeStmt added afterStmt =
      htP "Premise" ^ htPre (sequent beforeStmt) ^
      htP ("Append " ^ htElem "mark" (htCode (html_escape (strip_ansi
        (with_show_types false (fn () => Ctx.Expression.dStr dStr_init added)))))) ^
      htP "Conclusion" ^ htPre (sequent afterStmt)
    fun plain show = strip_ansi (with_show_types false show)
    (* The conclusion of an inference, computed once per shared proof object.
       [WHY] #8214: PolyML.pointerEq is only a cache here and cannot influence the pages. A node
       holds nothing but the conclusion and its text, which are functions of the proof alone; a
       missed hit computes them again with the same result. Which step a reference names is
       decided in visit from that text. Only proofs outside alias bodies come here (visit passes
       the premises of an alias, never its body), so every key is derived in the empty
       environment; bodies go through Thm.derive_in with their own premises. *)
    fun node_of (p : Prf) : node =
      let val entries = bucket (rule_name p)
      in case List.find (fn (old, _) => PolyML.pointerEq (p, old)) (!entries) of
          SOME (_, nd) => nd
        | NONE =>
          let val statement =
                case p of
                    (* [WHY] an alias body reads its premises through slots, so it is derived with
                       the premises' conclusions bound to them *)
                    Prf_id (PAlias_prf (_, ps, body)) =>
                      Thm.derive_in (List.map (fn q => #statement (node_of q)) ps) body
                  | _ => Thm.inference_conclusion (fn q => #statement (node_of q)) p
              val nd = {statement = statement, key = ref NONE}
          in entries := (p, nd) :: !entries; nd end
      end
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
    (* Proof aliases (operator 2026-12-12): the page of an alias shows its rule and the body of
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
        val lines = ref ([] : string list)
        val count = ref 0
        (* Each nonempty context is listed once per page as Gamma_n; lines refer to it. *)
        val contexts = ref ([] : string list)
        val context_numbers : string HashArray.hash = HashArray.hash 1024
        val context_count = ref 0
        fun context_link c =
          let val n = case HashArray.sub (context_numbers, c) of
                  SOME n => n
                | NONE =>
                  let val _ = context_count := !context_count + 1
                      val n = Int.toString (!context_count)
                      val _ = HashArray.update (context_numbers, c, n)
                      val _ = contexts := htElemA "li" [htAttr "id" ("ctx-" ^ n)]
                                (htCode (s_context_variable ^ htSub n) ^ htPre (html_escape c)) :: !contexts
                  in n end
          in htAA [htAttr "href" ("#ctx-" ^ n)] (s_context_variable ^ htSub n) end
        (* the key of a sequent (page independent) and its line as HTML *)
        fun render st =
          case sequent_parts st of
              SOME (t, c, f) =>
                let
                    (* [WHY] the empty context prints as two characters; a label would be longer *)
                    fun show () = html_escape ("(" ^ t ^ ",") ^
                                  (if String.size c <= 2 then html_escape c else context_link c) ^
                                  html_escape (s_derives ^ f ^ ")")
                in (String.concatWith "\n" [t, c, f], show) end
            | NONE => let val whole = plain (fn () => Stmt.Expression.dStr dStr_init st)
                      in (whole, fn () => html_escape whole) end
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
                    val row = htElemA "li" [htAttr "id" ("step-" ^ n)]
                                (htCode rule_html ^ refs ^ htPre (show ()))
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
        val context_list = if null (!contexts) then "" else
          htP (htStrong "Contexts" ^ " &mdash; a line " ^ htCode ("(&hellip;, " ^ s_context_variable ^ htSub "n" ^ html_escape s_derives ^ "&hellip;)") ^
               " has the context " ^ s_context_variable ^ htSub "n" ^ " listed here.") ^
          htUl (String.concat (List.rev (!contexts)))
        (* [WHY] a citation of this result links to #conclusion (its last step);
           tools/render_proof_constructors.py reads it the same way *)
        val body = evidence ^ htPA [htAttr "id" "conclusion"] ("Conclusion at step " ^ reference root ^ ". Premise numbers link to the inferences used; a sequent that occurs again links to its first derivation, and the statement of another named result links to that result.") ^
                   context_list ^ htOl (String.concat (List.rev (!lines)))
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
        fun kernel_source file label =
          htAA [htAttr "href" "../BUILD.json", htAttr "data-build-source" file] label
        val body = htP (#description in_context_rule) ^
          htH2 "Inference rule" ^ htPre "T, &Gamma; &#8866; A\n&mdash;&mdash;&mdash;&mdash;&mdash;&mdash;&mdash;&mdash;&mdash;&mdash;&mdash;&mdash;\nT, &Gamma; ++ &Delta; &#8866; A" ^
          htP "Here ++ concatenates the two lists of assumptions." ^
          htH2 "Starting from identity" ^ example (Thm.Stmt_Expression initial) added (Thm.Stmt_Expression extended) ^
          (case !library_example of NONE => "" | SOME ex => htH2 "In the library" ^ ex) ^
          htH2 "Defined in the kernel" ^ htP (kernel_source "05_rules.ML" "InCtx_Stmt_Expression" ^
            " computes the extended sequent. " ^ kernel_source "07_theorems.ML" "Thm.InCtx and proof replay" ^
            " record the constructor and reconstruct its conclusion from its single premise.")
      in write_both ("proofs/" ^ #page in_context_rule)
           (header ^ body ^ htScriptA [htAttr "src" "../../js/build_sources.js", htFlag "defer"] "" ^ html_footer_sub) end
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
    (* [WHY] Operator 2026-12-08: the outline is a tree of collapsible sections
       (program/outlines/mktd1_sections.txt). A membership lemma lem_X_membership belongs to its
       definition def_X; congruence lemmas form the collapsed section "Congruence rules"; the
       spec lists the lemmas proved for one theorem under it. Every axiom sits in "Axioms". *)
    val spec = read_outline_spec "mktd1_sections.txt"
    fun one (r as (_, kind, name, _, _)) =
      {name = name, kind = kind, html = outline_html_rows [r], text = outline_plain [r]}
    val (lemRows, entryRows) = List.partition (fn (_, kind, _, _, _) => kind = "Lem") rows
    (* [WHY] The sorts (operator 2026-12-09: "Sort", not "Typ"; a sort family is "Sort Schema")
       and the constants come first in the outline (operator
       2026-12-08). The types are the MKTD1 sorts of the symbol registry (symbol_systems.ML,
       RoleSort); the non-logical primitives are membership and class comprehension, every other
       symbol is defined (FACTBOOK section 3, "Predefined symbols"). *)
    (* [WHY] Operator 2026-12-09: a symbol is declared with its type at the metalevel
       ("Symb In : Class x Class -> Fm", with the glyphs of libs/notation.ML); its notation is a separate command after the
       declaration ("Notation In   x in y", with the membership glyph); an explanation is a comment, starting with "#"
       (outline_comment in html_common.ML). *)
    fun declaration_shown kind shown (name, slug, metaType, notation, gloss) =
      let val typed = if metaType = "" then "" else " : " ^ metaType
          val typedHtml = if metaType = "" then "" else " " ^ outline_typing_colon ^ " " ^ html_escape metaType
          (* a notation or judgement row shows its glyph itself; it has no separate Notation row *)
          val inline = kind = notationWord orelse kind = judgementWord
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
                   "x " ^ g_element_of ^ " y", "membership: the only primitive predicate"),
       declaration symbolWord ("class_comprehension", "class-comprehension.html",
                   "Variable " ^ g_multiplication_sign ^ " Fm " ^ g_rightwards_arrow ^ " Class", "{x | ...}",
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
    fun syntax (slug, glyph, _, gloss, _, signatureText, _, _, _, _) =
      let val href = "symbols/" ^ slug
          val name = OS.Path.base slug
          val kind = case slug of
              "formula-metavariables.html" => "Metavar"
            | "variables.html" => "Var"
            | "theory-wau.html" => "Param"
            | "typing-colon.html" => judgementWord
            | _ => symbolWord
      in if Option.isSome (HashArray.sub (paths, href)) andalso
            not (List.exists (fn (path,_) => path = href) aliases) andalso
            not (List.exists (fn r => outline_name_href r = href) (types @ constants))
         then SOME (declaration kind (name, slug, clean_plain_text signatureText, clean_plain_text glyph, gloss))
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
    val tree = outline_prepare {aliases = aliases, tree = outline_tree
      {spec = spec, items = entryItems, lemmas = lemmaItems, owner = owner, extra = extra}}
    fun remember (OlSection {children,...}) = List.app remember children
      | remember (OlItem (row, children)) =
          (HashArray.update (outline_positions, #name row,
             Substring.string (Substring.takel Char.isDigit (Substring.full (#text row))));
           List.app remember children)
    val _ = List.app remember tree
    val _ = List.app write_lemma lemmas
    val plain =
      (nameMKTD1 ^ " Outline\n\n") ^
      "# AUTO-GENERATED FILE -- DO NOT EDIT DIRECTLY BY AI OR HAND.\n" ^
      "# Source: set_theory_prover/program/types/entries.ML and the library lemmas (DefGen.verify)\n" ^
      "# Generator: set_theory_prover/program/site/MKTD1_html_generator.ML (write_outline)\n" ^
      "# Columns: number, kind (Sort Var Metavar Param Symb Notation Def Axm Thm Lem Rul Stm; Schema marks a family; # starts a comment), name; statement; side condition.\n" ^
      "# Sections: set_theory_prover/program/outlines/mktd1_sections.txt\n" ^
      outline_tree_text tree
    val page =
      outline_document (nameMKTD1, outline_mktd1_stem ^ ".txt", outline_tree_html tree)
    val _ = write_both (outline_mktd1_stem ^ ".txt") plain
    val _ = write_both (outline_mktd1_stem ^ ".html") page
  in
    List.length rows
  end;

(* Render ML-Generated Directory Index Page (generated/index.html) *)
fun render_generated_index_page () =
  let
    val files = [
      ("01", entries_page, "All Entries (" ^ full_range_plain ^ ")", "HTML Index", "MKTD1_html_generator.ML from newchecker.ML", "All " ^ total_entry_count_str ^ (" " ^ nameMKTD1 ^ "-system (" ^ nameMKTD1 ^ "-theory) kernel axioms, inference rules, definitions, and theorems by name; the section pages show the formulas.")),
      ("01b", outline_mktd1_stem ^ ".html", (nameMKTD1 ^ " Outline"), "HTML Index", "MKTD1_html_generator.ML from entries.ML and the library lemmas", "One line per index entry and checked library lemma: number, kind, name, statement, side condition (plain text: " ^ outline_mktd1_stem ^ ".txt)."),
      ("01c", outline_mktd3_stem ^ ".html", (nameMKTD3 ^ " Outline"), "HTML Index", "MKTD3_html_generator.ML from verified_theorems.ML", ("One line per " ^ nameMKTD3 ^ " record and context postulate: number, kind, name, statement (plain text: ") ^ outline_mktd3_stem ^ ".txt)."),
      ("01d", outline_mktd2_stem ^ ".html", (nameMKTD2 ^ " Outline"), "HTML Index", "MKTD2_html_generator.ML from verified_theorems.ML and mktd2_classification.ML", ("One line per " ^ nameMKTD2 ^ " record: the " ^ nameMKTD3 ^ " records that pass the strict check (plain text: ") ^ outline_mktd2_stem ^ ".txt)."),
      ("01a", entries_header_page, "Decoupled Entity Database Top Navigation & Header Component", "HTML Component", "MKTD1_html_generator.ML from newchecker.ML", "Top header component of the list of all entries (title, subtitle, quick navigation, formula display controls, and TOC)."),
      ("04", mktd3_library_stem ^ ".html", (nameMKTD3 ^ "-system Library Index (" ^ nameMKTD3 ^ "-theory)"), "HTML Index", "MKTD3_html_generator.ML from verified_theorems.ML", ("Complete " ^ nameMKTD3 ^ "-system lambda-term library with proof term sizes and clickable formulas.")),
      ("05", "proofs.html", "Theorems & Inference Rules Gallery", "HTML Index", "MKTD1_html_generator.ML from newchecker.ML", "Index of all theorems and primitive/derived inference rules by name; each entry shows its own status (Verified, or Postulated / Depends on Unchecked)."),
      ("06", "dependent_types.html", "Dependent Types, Families, Sigma/Pi & Universes", "HTML Index", "MKTD1_html_generator.ML from newchecker.ML", "Dependent types, families, Sigma/Pi, cardinals, and Grothendieck-Tarski universes ordered via types/order_dependent_types.txt."),
      ("07", "metatheory.html", "Metatheory, Explicit Substitution & Incompleteness", "HTML Index", "MKTD1_html_generator.ML from newchecker.ML", "Reflection, explicit substitution, and incompleteness entries ordered via types/order_metatheory.txt (" ^ sec4_range_plain ^ " and " ^ sec5_range_plain ^ ")."),
      ("08", "symbols.html", "Algorithmic Symbol, Operator & Type Registry", "HTML Index", "site/MKTD1_html_generator.ML", "Complete registry of hyperlinked symbols, operators, connectives, predicates, and kernel types."),
      ("09", "symbols/index.html", "Symbol Pages (Quotation, Antiquotation, Encoding, Embedding, Interpretation, Types & Binders)", "HTML Directory", "site/MKTD1_html_generator.ML", personal_sym_count_str ^ (" standalone reference pages under generated/symbols/<slug>.html explaining the mathematical semantics of quotation/antiquotation, Enc/Dec, Emb, mu_A, Class, binders, and dependent conditionals in " ^ nameMKTD1 ^ "-system and " ^ nameMKTD3 ^ "-system.")),
      ("10", "proofs/index.html", "Individual Entity & Certificate Pages (" ^ full_range_plain ^ ")", "HTML Directory", "MKTD1_html_generator.ML from newchecker.ML", "Index of " ^ total_entry_count_str ^ " standalone entity pages under generated/proofs/<Name>.html."),
      ("11", "sections/sec-1.html", "Section 1: Propositional Logic (" ^ sec1_range_plain ^ ")", "HTML Section", "MKTD1_html_generator.ML from newchecker.ML", "Standalone Section 1 index page."),
      ("12", "sections/sec-2.html", "Section 2: Predicate Logic (" ^ sec2_range_plain ^ ")", "HTML Section", "MKTD1_html_generator.ML from newchecker.ML", "Standalone Section 2 index page."),
      ("13", "sections/sec-3.html", "Section 3: Set/Class Foundations (" ^ sec3_range_plain ^ ")", "HTML Section", "MKTD1_html_generator.ML from newchecker.ML", "Standalone Section 3 index page."),
      ("14", "sections/sec-4.html", "Section 4: Metalogical Laws (" ^ sec4_range_plain ^ ")", "HTML Section", "MKTD1_html_generator.ML from newchecker.ML", "Standalone Section 4 index page."),
      ("15", "sections/sec-5.html", "Section 5: Incompleteness Statements (" ^ sec5_range_plain ^ ")", "HTML Section", "MKTD1_html_generator.ML from newchecker.ML", "Standalone Section 5 index page."),
      ("16", "theory_db.json", (nameMKTD1 ^ "-system Machine-Readable Entity Database"), "JSON Export", "MKTD1_html_generator.ML from newchecker.ML", total_entry_count_str ^ (" " ^ nameMKTD1 ^ "-theory kernel entries with Unicode, SML Kernel AST, HTML-linked Unicode, and hyperlinked LaTeX fields.")),
      ("17", mktd3_library_stem ^ ".json", (nameMKTD3 ^ "-system Machine-Readable Library"), "JSON Export", "MKTD3_html_generator.ML from verified_theorems.ML", ("Type-checked " ^ nameMKTD3 ^ "-theory records in structured JSON format, including current counts and assumptions.")),
      ("18", (entries_stem ^ ".md"), "Markdown Kernel Entity Database", "Markdown", "MKTD1_html_generator.ML from newchecker.ML", "Markdown edition of all " ^ total_entry_count_str ^ " entries (" ^ full_range_plain ^ ")."),
      ("19", "changelog.html", "Kernel Entity Database & Presentation Changelog", "HTML Document", "site/MKTD1_html_generator.ML", "Documented changelog of additions (Dunaev pairs, Dunaev class-lists, Incompleteness, Metatheory), renumberings, and presentation pipeline revisions."),
      ("20", "glossary.html", "Glossary", "HTML Glossary", "glossary_page.ML from docs/glossary.txt", "What the words used on the site mean, in plain language."),
      ("21", "certificates/nbg_propositions_as_types.lp", (nameMKTD3 ^ "-system Lambdapi export (experimental)"), "Lambdapi file", "export_certificates_and_bundles.ML from nbg_compiler.ML & nbg_dedukti_exporter.ML", "Experimental export of NBG proofs to the Lambdapi format. Not checked with Lambdapi or Dedukti, so not a certificate."),
      ("22", "certificates/recursion_theorem_zf.cert.json", "Peano Arithmetic and Induction Check Report", "JSON Certificate", "export_certificates_and_bundles.ML from peano_inductive_recursion.ML", "Checked arithmetic and induction proof programs with their explicit helper assumptions; not a general ZF recursion proof."),
      ("23", "export/ObeliskTheorems.lean", "Lean 4 Mechanized Set/Class Theorem Export Bundle", "Lean 4 Source", "export_certificates_and_bundles.ML from nbg_compiler.ML & verified_theorems.ML", ("Lean 4 export bundle (namespace Obelisk.Export) of core verified " ^ nameMKTD3 ^ "-theory theorems (Russell non-sethood, Cantor diagonal, Schroeder-Bernstein, set algebra).")),
      ("24", "export/obelisk_unfolded.ML", "Monolithic Unfolded Obelisk SML'97 / PolyML / CakeML Bundle", "Standard ML Source", "export_certificates_and_bundles.ML from program/*.ML", "Self-contained monolithic SML'97 compilation unit inlining dependency-ordered kernel, compiler, and proof modules without PolyML.use pragmas."),
      ("25", "README.md", "Strictly ML-Generated Artifacts Directory Documentation", "Markdown Document", "site/export_certificates_and_bundles.ML", "Provenance, regeneration commands, and architectural documentation for obeliskproofassistant.github.io/generated/.")
    ]
    fun render_row (idx, rel, title, kind, gen, desc) =
      "      " ^ htTrA [htAttr "id" ("gen-" ^ idx), htAttr "class" "external-row"] ("\n        " ^ htTdA [htAttr "class" "external-num"] (htAA [htAttr "href" rel, htAttr "class" "num-anchor"] idx) ^ "\n        " ^ htTdA [htAttr "class" "external-entity"] ("\n          " ^ htTableA [htAttr "class" "internal-entity-table"] ("\n            " ^ htTbody ("\n            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] "Artifact" ^ "\n              " ^ htTdA [htAttr "class" "field-value entry-title-cell"] (htAA [htAttr "href" rel, htAttr "class" "sym-link"] (htCode ("generated/" ^ html_escape rel) ^ " &mdash; " ^ html_escape title)) ^ "\n            ") ^ "\n            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] "Format" ^ "\n              " ^ htTdA [htAttr "class" "field-value"] (htSpanA [htAttr "class" "badge badge-def"] (html_escape kind)) ^ "\n            ") ^ "\n            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] ("ML Provenance") ^ "\n              " ^ htTdA [htAttr "class" "field-value proof-cell"] (htCode (html_escape gen)) ^ "\n            ") ^ "\n            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] "Description" ^ "\n              " ^ htTdA [htAttr "class" "field-value"] (html_escape desc) ^ "\n            ") ^ "\n            ") ^ "\n          ") ^ "\n        ") ^ "\n      ") ^ "\n"
    val hdr = make_html_header (
      ("Obelisk Proof Assistant &mdash; Strictly ML-Generated Artifacts Directory (" ^ htCode "generated/" ^ ")"),
      ("Every file in " ^ htCode "obeliskproofassistant.github.io/generated/" ^ " is emitted exclusively by Standard ML scripts in " ^ htCode "set_theory_prover/program/" ^ " (User Directive #17)."),
      "",
      false
    )
    val body =
      "  " ^ htSectionA [htAttr "class" "entries-section", htAttr "id" "generated-index"] ("\n    " ^ htDivA [htAttr "class" "section-header"] ("\n      " ^ htH2 ("ML-Generated Output Registry (" ^ Int.toString (List.length files) ^ " Primary Artifacts + " ^ total_entry_count_str ^ " Standalone Entry Pages + " ^ personal_sym_count_str ^ " Symbol Pages)") ^ "\n      " ^ htPA [htAttr "class" "section-desc"] ("AI processes are strictly forbidden to edit any file inside " ^ htCode "generated/" ^ " directly; all outputs are produced by running " ^ htCode ("poly -q --use MKTD1_html_generator.ML") ^ ", " ^ htCode ("poly -q --use MKTD3_html_generator.ML") ^ ", and " ^ htCode ("poly -q --use export_certificates_and_bundles.ML") ^ ".") ^ "\n    ") ^ "\n    " ^ htDivA [htAttr "class" "table-container"] ("\n      " ^ htTableA [htAttr "class" "section-external-table"] ("\n        " ^ htThead ("\n          " ^ htTr ("\n            " ^ htThA [htAttr "class" "col-num"] "ID" ^ "\n            " ^ htThA [htAttr "class" "col-entity"] ("Generated Artifact Record (Vertical Field Table)") ^ "\n          ") ^ "\n        ") ^ "\n        " ^ htTbody ("\n" ^ String.concat (List.map render_row files) ^ "        ") ^ "\n      ") ^ "\n    ") ^ "\n  ") ^ "\n"
  in
    hdr ^ body ^ html_footer
  end;

val _ =
  let
    val _ = (OS.FileSys.mkDir generated_out_dir handle _ => ())
    val _ = (OS.FileSys.mkDir (generated_out_dir ^ "/sections") handle _ => ())
    val _ = (OS.FileSys.mkDir (generated_out_dir ^ "/proofs") handle _ => ())
    val _ = (OS.FileSys.mkDir (generated_out_dir ^ "/data") handle _ => ())
    val _ = generate_all_personal_symbol_pages ()
    val _ = write_both (system_index_page nameMKTD1) (make_html_header (nameMKTD1, "Reference index", "", false) ^
      htUl (String.concat (map (fn (href, label) => htLi (htAA [htAttr "href" href] label))
        [(outline_mktd1_stem ^ ".html", "Outline"), (entries_page, "Index entries"),
         ("symbols/index.html", "Symbol index"), ("proofs/defined_symbols.html", "Registered definitions"),
         ("proofs/constructors.html", "Proof constructors"),
         ("../syntaxes/mktd1_syntax.pdf", nameMKTD1 ^ " syntax (PDF)"),
         ("../rules/mktd1_rules.pdf", nameMKTD1 ^ " rules (PDF)"),
         ("../models/mktd1_model.pdf", nameMKTD1 ^ " model (PDF)")])) ^ html_footer)

    (* 0. Directory Index (generated/index.html), Build Metadata (generated/BUILD.json, #8086) & LaTeX Statements (#8088) *)
    val _ = write_both "index.html" (render_generated_index_page ())
    val build_info = git_head_info ()
    val (build_hash, build_datetime_iso, build_datetime_display, build_date_ymd) = format_git_build_info build_info
    val kernel_url = "https://github.com/georgydunaev/set_theory_prover/blob/" ^ #1 build_info ^ "/program/"
    val build_json =
      "{\n" ^
      "  \"commit\": \"" ^ json_escape build_hash ^ "\",\n" ^
      "  \"datetime_iso\": \"" ^ json_escape build_datetime_iso ^ "\",\n" ^
      "  \"datetime_display\": \"" ^ json_escape build_datetime_display ^ "\",\n" ^
      "  \"date_ymd\": \"" ^ json_escape build_date_ymd ^ "\",\n" ^
      "  \"kernel_sources\": {\n" ^
      "    \"05_rules.ML\": \"" ^ kernel_url ^ "newchecker/05_rules.ML\",\n" ^
      "    \"07_theorems.ML\": \"" ^ kernel_url ^ "newchecker/07_theorems.ML\",\n" ^
      "    \"typetheory.ML\": \"" ^ kernel_url ^ "types/typetheory.ML\"\n" ^
      "  },\n" ^
      "  \"mktd1_entries\": " ^ total_entry_count_str ^ ",\n" ^
      "  \"personal_symbol_pages\": " ^ personal_sym_count_str ^ "\n" ^
      "}\n"
    val _ = write_both "BUILD.json" build_json
    val _ = AstLinkedPrinter.verify_ast_printer_consistency all_kernel_entries_and_asts
    val _ = print ("[STP EXPORT] LaTeX statement files: " ^
                   Int.toString (AstLinkedPrinter.emit_latex_statement_files all_kernel_entries_and_asts) ^ "\n")

    (* 1. List of all entries (entries_page, .md, .txt), JSON (theory_db.json) *)
    val full_html = html_header ^ render_entry_index "" all_kernel_entries ^ html_footer
    val full_md = render_markdown_index (
      entries_title_plain,
      ("Every definition, axiom, inference rule and theorem of " ^ nameMKTD1 ^ ", generated by `MKTD1_html_generator.ML` from the kernel (`program/newchecker/`) and its library (`program/types/`), without the HTML page layout."),
      all_kernel_entries
    )
    val full_json = render_json_db all_kernel_entries
    val _ = write_both entries_page full_html
    val _ = write_both pages_css_file pages_css
    (* [WHY] #8218: one text mirror per document, Markdown (llms.txt links it); the plain-text
       copies (.txt) of the entries, proofs, dependent_types, metatheory and symbols are retired. *)
    val _ = write_both (entries_stem ^ ".md") full_md
    val _ = write_both entries_header_page entries_header_html
    val _ = write_both "theory_db.json" full_json
    val _ = write_outline ()
    val _ = List.app remove_generated retired_outputs
    val _ =
      let
        val notation_src =
          (let
             val ins = TextIO.openIn "../NOTATION.txt"
             val s = TextIO.inputAll ins
             val _ = TextIO.closeIn ins
           in s end) handle _ => ""
        val notation_hdr =
          "# AUTO-GENERATED MIRROR OF set_theory_prover/NOTATION.txt -- DO NOT EDIT DIRECTLY.\n" ^
          "# Source: set_theory_prover/NOTATION.txt\n" ^
          "# Generator: set_theory_prover/program/site/MKTD1_html_generator.ML\n" ^
          "# Regenerate: cd /botworkspace/set_theory_prover/program && poly -q --use MKTD1_html_generator.ML\n\n"
      in
        if notation_src <> "" then write_both "notation.txt" (notation_hdr ^ notation_src) else ()
      end

    (* 3. Theorems & Inference Rules Gallery (generated/proofs.html) *)
    val theorems_and_rules = List.filter (fn ((_, _, st, _, _, _), _) =>
      st = "Theorem" orelse st = "Inference Rule") all_kernel_entries
    val proofs_hdr = make_html_header (
      "Obelisk Proof Assistant &mdash; Theorems &amp; Inference Rules Gallery",
      "Generated directly from " ^ htCode "set_theory_prover/program/newchecker.ML" ^ " via " ^ htCode "site/MKTD1_html_generator.ML" ^ " (" ^ Int.toString (List.length theorems_and_rules) ^ " theorems and inference rules; the Verification line of each entry says whether it is kernel-checked or rests on an unchecked postulate).",
      "",
      false
    )
    val _ = write_both "proofs.html" (proofs_hdr ^ render_entry_index "" theorems_and_rules ^ html_footer)
    val _ = write_both "proofs.md" (render_markdown_index (
      ("Obelisk Proof Assistant " ^ g_em_dash ^ (" Theorems & Inference Rules Gallery (" ^ nameMKTD1 ^ "-system)")),
      "Agent-friendly Markdown edition of all " ^ Int.toString (List.length theorems_and_rules) ^ (" kernel theorems and inference rules in `" ^ nameMKTD1 ^ "-system`."),
      theorems_and_rules
    ))

    (* 4. Dependent Types & Families Index (generated/dependent_types.html) *)
    val dep_order_names = read_entry_order_file "order_dependent_types.txt"
    fun is_dep_entry ((num, _, _, _, _, _), _) =
      let val ename = lookup_entry_name (clean_plain_text num)
      in
        List.exists (fn w => w = ename) dep_order_names
      end
    val dep_entries = List.filter is_dep_entry all_kernel_entries
    val dep_hdr = make_html_header (
      ("Obelisk Proof Assistant &mdash; Dependent Types, Families, " ^ g_greek_cap_sigma ^ "/" ^ g_greek_cap_pi ^ " &amp; Universes"),
      ("Directly generated from " ^ htCode "newchecker.ML" ^ " via " ^ htCode "types/order_dependent_types.txt" ^ "."),
      "",
      false
    )
    val _ = write_both "dependent_types.html" (dep_hdr ^ render_entry_index "" dep_entries ^ html_footer)
    val _ = write_both "dependent_types.md" (render_markdown_index (
      ("Obelisk Proof Assistant " ^ g_em_dash ^ " Dependent Types, Families, " ^ g_greek_cap_sigma ^ "/" ^ g_greek_cap_pi ^ " & Universes"),
      "Directly generated from `newchecker.ML` via `types/order_dependent_types.txt`.",
      dep_entries
    ))

    (* 5. Metatheory, Reflection & Incompleteness Index (generated/metatheory.html) *)
    val meta_order_names = read_entry_order_file "order_metatheory.txt"
    fun is_meta_entry ((num, _, _, _, _, _), _) =
      let val ename = lookup_entry_name (clean_plain_text num)
      in
        List.exists (fn w => w = ename) meta_order_names
      end
    val meta_entries = List.filter is_meta_entry all_kernel_entries
    val meta_grouped = group_by_section_base entries_page meta_entries
    val meta_hdr = make_html_header (
      "Obelisk Proof Assistant &mdash; Metatheory, Explicit Substitution &amp; Incompleteness",
      "Directly generated from " ^ htCode "newchecker.ML" ^ " via " ^ htCode "types/order_metatheory.txt" ^ " (" ^ sec4_range_html ^ " and " ^ sec5_range_html ^ ").",
      "",
      false
    )
    val _ = write_both "metatheory.html" (meta_hdr ^ render_sections meta_grouped ^ html_footer)
    val _ = write_both "metatheory.md" (render_markdown_index (
      ("Obelisk Proof Assistant " ^ g_em_dash ^ " Metatheory, Explicit Substitution & Incompleteness"),
      "Directly generated from `newchecker.ML` via `types/order_metatheory.txt`.",
      meta_entries
    ))

    (* 6. Algorithmic Symbol & Type Index (generated/symbols.html, symbols.md) *)
    val _ = write_both "symbols.html" (render_symbols_page ())
    val _ = write_both "symbols.md" (render_symbols_markdown ())

    (* 6a. Changelog & Glossary Pages (generated/changelog.html & generated/glossary.html) *)
    val _ = write_both "changelog.html" (render_changelog_page ())
    val _ = write_both "glossary.html" (render_glossary_page ())
    val _ = write_both "decisions.html" (render_decisions_page ())

    (* 7. Individual Section Pages (generated/sections/sec-1.html .. sec-5.html) *)
    val grouped_for_subpages = group_by_section_base ("../" ^ entries_page) all_kernel_entries
    val _ = List.app (fn (sec_id, sec_title, sec_desc, rows) =>
      let
        val sec_hdr = make_html_header (
          "Obelisk Entity Database &mdash; " ^ sec_title,
          sec_desc ^ " (Generated directly from " ^ htCode "newchecker.ML" ^ " via " ^ htCode "site/MKTD1_html_generator.ML" ^ ").",
          "../",
          true
        )
        val sec_body = render_sections [(sec_id, sec_title, sec_desc, rows)]
      in
        write_both (section_page sec_id) (sec_hdr ^ sec_body ^ html_footer_sub)
      end) grouped_for_subpages

    (* 8. Individual Standalone Entry Pages (generated/proofs/<ename>.html & generated/proofs/index.html) *)
    val proofs_idx_hdr = make_html_header (
      "Obelisk Proof Assistant &mdash; Standalone Entity &amp; Certificate Pages (" ^ full_range_html ^ ")",
      "All " ^ total_entry_count_str ^ " kernel entries generated directly from " ^ htCode "set_theory_prover/program/newchecker.ML" ^ ". " ^
        htAA [htAttr "href" "aliases.html"] "Proof aliases" ^ " are the derived rules shown as one step in derivations.",
      "../",
      true
    )
    val proofs_idx_body = htP (htAA [htAttr "href" "defined_symbols.html"] "Defined symbols") ^
                          render_entry_index "../" all_kernel_entries
    val _ = write_both "proofs/index.html" (proofs_idx_hdr ^ proofs_idx_body ^ html_footer_sub)

    val _ = List.app (fn e =>
      let
        val ((num, title, status, _, _, _), _) = e
        val clean_num = clean_plain_text num
        val ename = lookup_entry_name clean_num
        val clean_title = html_escape (clean_plain_text title)
        val clean_status = html_escape (clean_plain_text status)
        val (sec_id, sec_title, _) = section_info clean_num
        val row_html = render_entry_row_ctx true ("../" ^ entries_page) e
        val item_hdr = make_html_header (
          outline_position ename ^ " " ^ clean_title,
          clean_status ^ " " ^ htCode ename ^ " in section " ^ sec_title ^ " &mdash; " ^ htAA [htAttr "href" (("../" ^ entries_page ^ "#") ^ ename), htAttr "style" "color: #38bdf8;"] ("see it in its section"),
          "../",
          false
        )
        (* [WHY] the description of the whole section read as if it described this entry *)
        val item_body = render_sections [(sec_id, "Details", "", [row_html])]
        val page_html = if String.isPrefix "Theorem" clean_status then
          theorem_page (outline_position ename, clean_title, ename, row_html)
          else item_hdr ^ item_body ^ html_footer_sub
      in
        write_both (entry_proof_page ename) page_html
      end) all_kernel_entries
    val _ = write_symbol_references ()
    val _ = prune_unwritten_proofs ()
    (* Constructor notes and links also appear on symbol and section pages.
       Render them after all MKTD1 HTML is written and stale pages are pruned. *)
    val quoted_dir = "'" ^ String.translate
      (fn #"'" => "'\"'\"'" | c => String.str c) generated_out_dir ^ "'"
    val _ = if OS.Process.isSuccess (OS.Process.system
      ("python3 ../tools/render_proof_constructors.py " ^ quoted_dir)) then ()
      else raise Fail ("Could not render the " ^ nameMKTD1 ^ " proof constructors")

    val _ = print ("Successfully generated " ^ total_entry_count_str ^ " verified kernel entries (build-time AST consistency check passed) in generated/\n")
  in
    ()
  end;

val _ = publish_pages nameMKTD1 generated_out_dir;
