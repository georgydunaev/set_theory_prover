(* ========================================================================= *)
(* set_theory_prover/ai_playground/symbol_ontology.ML                        *)
(*                                                                           *)
(* Typed Algebraic Datatype Ontology for Obelisk Symbols, Variable Sorts,    *)
(* Binders, Metalevels, Sorts/Types, and Reference Page Generation           *)
(*                                                                           *)
(* [WHY] Replaces ad-hoc N-tuples of strings ((string * string * ...) list)  *)
(* with explicit SML'97 algebraic datatypes that state what each mathematical*)
(* and syntactic entity in MKTD1-system and MKTD2-system actually IS.        *)
(* Enforces FACTBOOK.md invariants (Facts 1, 2, 3, 4, 6, 8, 14) by type      *)
(* structure and executable boolean checks, and generates HTML, LaTeX,       *)
(* ANSII, Plain-Text, Markdown, and JSON directly by pattern matching.       *)
(* [SEE: /botworkspace/FACTBOOK.md]                                          *)
(* [SEE: set_theory_prover/program/types/typetheory.ML]                      *)
(* ========================================================================= *)

structure SymbolOntology =
struct

  (* ----------------------------------------------------------------------- *)
  (* 1. Foundational Systems & Theories (Fact 14)                            *)
  (* ----------------------------------------------------------------------- *)
  datatype SystemVariant =
      MKTD1_SequentCalculus   (* MKTD1-framework / MKTD1-system / MKTD1-theory: Gamma |- phi *)
    | MKTD2_DependentTypes    (* MKTD2-framework / MKTD2-system / MKTD2-theory: p : A *)
    | SharedMKTD              (* Common to both MKTD1 and MKTD2 *)

  fun variant_to_string MKTD1_SequentCalculus = "MKTD1-system (MKTD1-theory, MKTD1-framework)"
    | variant_to_string MKTD2_DependentTypes  = "MKTD2-system (MKTD2-theory, MKTD2-framework)"
    | variant_to_string SharedMKTD            = "MKTD1-system & MKTD2-system (Shared MKTD)"

  (* ----------------------------------------------------------------------- *)
  (* 2. Metalevels & Yellow Metalevel Badges (Fact 4)                        *)
  (*    - Object formulas live at Metalevel 0 (+0 theory).                   *)
  (*    - Side conditions & typing/hygiene judgements live at Metalevel 1.   *)
  (* ----------------------------------------------------------------------- *)
  datatype Metalevel =
      Metalevel0_ObjectFormula
    | Metalevel1_SideCondition

  fun metalevel_int Metalevel0_ObjectFormula = 0
    | metalevel_int Metalevel1_SideCondition = 1

  fun metalevel_badge_html ml =
    let
      val n_str = Int.toString (metalevel_int ml)
      val title_str =
        case ml of
            Metalevel0_ObjectFormula => "Metalevel 0 (+0 object theory formula)"
          | Metalevel1_SideCondition => "Metalevel 1 (+1 metatheory side condition / typing judgement)"
    in
      "<span class=\"metalevel-badge ansi-light-yellow\" title=\"" ^ title_str ^ "\">" ^ n_str ^ "</span>"
    end

  (* ----------------------------------------------------------------------- *)
  (* 3. Strict Distinction Between Variable Sorts (Fact 1 & Fact 2)          *)
  (*    Semantic objects (Class, Bool, Type) CANNOT be free or bound.        *)
  (*    Only syntactic variables of these 8 distinct sorts have occurrences. *)
  (* ----------------------------------------------------------------------- *)
  datatype VariableSort =
      VarSort_SyntacticName       (* v : Variable / x : Name (+1 metavariable over variable names) *)
    | VarSort_Class               (* x, y, X, Y : Class (variable ranging over semantic classes) *)
    | VarSort_ClassExpression     (* t, k : Class.Expression (metavariable over class term ASTs) *)
    | VarSort_Formula             (* alpha, beta, gamma, phi, psi, chi : Fm (= Bool.Expression) *)
    | VarSort_Type                (* A, B, X, T_e : Type (= Class -> Bool conglomerate predicate) *)
    | VarSort_Context             (* Gamma, G : Ctx (metavariable over hypothesis contexts) *)
    | VarSort_Theory              (* T, F, E, Q, W : Theory (metavariable/constant over theories) *)
    | VarSort_Proof               (* p, h : Prf (proof witness / derivation variable) *)

  fun variable_sort_noun VarSort_SyntacticName   = "variable-name variable"
    | variable_sort_noun VarSort_Class           = "class variable"
    | variable_sort_noun VarSort_ClassExpression = "class expression variable"
    | variable_sort_noun VarSort_Formula         = "formula variable"
    | variable_sort_noun VarSort_Type            = "type variable"
    | variable_sort_noun VarSort_Context         = "context variable"
    | variable_sort_noun VarSort_Theory          = "theory variable"
    | variable_sort_noun VarSort_Proof           = "proof variable"

  fun variable_sort_signature VarSort_SyntacticName   = "Variable (Name)"
    | variable_sort_signature VarSort_Class           = "Class"
    | variable_sort_signature VarSort_ClassExpression = "Class.Expression (ClassTerm)"
    | variable_sort_signature VarSort_Formula         = "Fm (= Bool.Expression)"
    | variable_sort_signature VarSort_Type            = "Type (= Class -> Bool)"
    | variable_sort_signature VarSort_Context         = "Ctx"
    | variable_sort_signature VarSort_Theory          = "Theory"
    | variable_sort_signature VarSort_Proof           = "Prf"

  (* ----------------------------------------------------------------------- *)
  (* 4. Variable Occurrences (Free vs Bound) vs. Variable Binders (Fact 3)   *)
  (*                                                                         *)
  (*    CRITICAL ONTOLOGICAL DISTINCTION:                                    *)
  (*    - A BINDER of a variable (at the binding site, e.g. x in {x | bot}   *)
  (*      or \forall(x:Class). phi(x)) is NOT an "occurrence" of the         *)
  (*      variable, even though it visually looks like a bound variable.     *)
  (*    - Only uses of a variable inside an expression are OCCURRENCES:      *)
  (*        * BoundVarOccurrence (bound by an enclosing binder)              *)
  (*        * FreeVarOccurrence  (unbound in the expression)                 *)
  (*    - Moreover, a binder works in the opposite direction to a free       *)
  (*      variable occurrence: whereas changing a free variable alters the   *)
  (*      meaning/reference of an open formula, alpha-renaming a binder      *)
  (*      together with the bound occurrences in its scope to a fresh        *)
  (*      variable (respecting capture-avoidance / FFI / NFV) preserves      *)
  (*      the exact meaning of the formula or class expression.              *)
  (* ----------------------------------------------------------------------- *)
  datatype VariableOccurrence =
      BoundVarOccurrence
    | FreeVarOccurrence

  datatype VariablePositionKind =
      VarPos_Binder                           (* Binding declaration site; NOT an occurrence *)
    | VarPos_Occurrence of VariableOccurrence (* Usage occurrence (Bound or Free) inside an expression *)

  fun is_variable_occurrence VarPos_Binder           = false
    | is_variable_occurrence (VarPos_Occurrence _)   = true

  (* A binder and its bound occurrences allow meaning-preserving alpha-renaming
     when the target variable is fresh / free-for-instantiation; a free occurrence does not. *)
  fun admits_meaning_preserving_alpha_rename VarPos_Binder = true
    | admits_meaning_preserving_alpha_rename (VarPos_Occurrence BoundVarOccurrence) = true
    | admits_meaning_preserving_alpha_rename (VarPos_Occurrence FreeVarOccurrence)  = false

  fun variable_position_color_class VarPos_Binder                         = "ansi-light-yellow"
    | variable_position_color_class (VarPos_Occurrence BoundVarOccurrence) = "ansi-light-yellow"
    | variable_position_color_class (VarPos_Occurrence FreeVarOccurrence)  = "ansi-light-cyan"

  (* Fact 1 & Fact 3 compliant tooltip generator:
     Never emits "Bound Class x" or "Free Class x" (Fact 1 category error).
     For a binder (VarPos_Binder), emits the bound-variable tooltip with " (binder)" concatenated. *)
  fun variable_position_tooltip (pos : VariablePositionKind, vsort : VariableSort, var_name : string) : string =
    let
      val noun = variable_sort_noun vsort
    in
      case pos of
          VarPos_Binder                         => "Bound " ^ noun ^ " " ^ var_name ^ " (binder)"
        | VarPos_Occurrence BoundVarOccurrence  => "Bound " ^ noun ^ " " ^ var_name
        | VarPos_Occurrence FreeVarOccurrence   => "Free " ^ noun ^ " " ^ var_name
    end

  (* Executable model of capture-avoiding alpha-renaming of a binder and its scope *)
  datatype TinyFormula =
      TF_VarOcc of string
    | TF_Rel2 of string * string * string
    | TF_Forall of { binder_var : string, vsort : VariableSort, body : TinyFormula }

  fun free_vars_tiny (TF_VarOcc v) = [v]
    | free_vars_tiny (TF_Rel2 (_, u, w)) = [u, w]
    | free_vars_tiny (TF_Forall { binder_var, body, ... }) =
        List.filter (fn x => x <> binder_var) (free_vars_tiny body)

  fun subst_bound_occurrences (old_v : string, new_v : string, fm : TinyFormula) : TinyFormula =
    let
      fun ren v = if v = old_v then new_v else v
    in
      case fm of
          TF_VarOcc v => TF_VarOcc (ren v)
        | TF_Rel2 (rel, u, w) => TF_Rel2 (rel, ren u, ren w)
        | TF_Forall { binder_var, vsort, body } =>
            if binder_var = old_v then
              (* Inner binder shadows old_v; do not rename inside inner scope *)
              TF_Forall { binder_var = binder_var, vsort = vsort, body = body }
            else
              TF_Forall {
                binder_var = binder_var,
                vsort = vsort,
                body = subst_bound_occurrences (old_v, new_v, body)
              }
    end

  (* Accurate alpha-renaming of a binder and its bound occurrences:
     Succeeds iff new_var is not free in body (no capture), producing an
     alpha-equivalent formula with the exact same meaning. *)
  fun alpha_rename_binder (new_v : string, TF_Forall { binder_var, vsort, body }) : TinyFormula option =
        if new_v = binder_var then
          SOME (TF_Forall { binder_var = binder_var, vsort = vsort, body = body })
        else if List.exists (fn fv => fv = new_v) (free_vars_tiny body) then
          NONE (* Capture would occur; rejected by hygiene side condition *)
        else
          SOME (TF_Forall {
            binder_var = new_v,
            vsort = vsort,
            body = subst_bound_occurrences (binder_var, new_v, body)
          })
    | alpha_rename_binder (_, _) = NONE

  (* ----------------------------------------------------------------------- *)
  (* 5. What Is a Symbol? Algebraic Taxonomy of All Kernel Symbols           *)
  (*    Covers Binders (User Directive #17), Type-Qualified Hygiene (Fact 8),*)
  (*    Reflection/Coding, Connectives, Predicates, Class Ops, Delimiters.   *)
  (* ----------------------------------------------------------------------- *)
  datatype Fixity =
      Fixity_Nullary
    | Fixity_PrefixUnary
    | Fixity_PostfixUnary
    | Fixity_InfixBinary of int
    | Fixity_FunctionalApp of int
    | Fixity_BinderScope
    | Fixity_EnclosingDelimiter of { open_delim : string, middle_delims : string list, close_delim : string }

  (* General term "binder" (variable-binding operator) per User Directive #17 *)
  datatype BinderKind =
      Binder_Forall               (* \forall(x:Class), phi *)
    | Binder_Exists               (* \exists(x:Class), phi *)
    | Binder_ExistsUnique         (* \exists!(x:Class), phi *)
    | Binder_AtMostOne            (* !(x:Class), phi *)
    | Binder_ClassComprehension   (* \kappa / { x : Class | phi(x) } -- MUST bind Class variable *)
    | Binder_DefiniteDescription  (* \iota(x:Class), phi *)
    | Binder_ChoiceTau            (* \tau \equiv \tau^{Un} *)
    | Binder_ChoiceEpsilon        (* \epsilon \equiv \tau^{\exists!}_{\emptyset} / \varepsilon *)
    | Binder_Lambda               (* \lambda(x:A). t(x) *)
    | Binder_DependentPi          (* \Pi(x:A), B(x) *)
    | Binder_DependentSigma       (* \Sigma(x:A), B(x) *)
    | Binder_LetIn                (* let v = t in expr *)

  (* Fact 8: Type-Qualified FV, FFI, and Binary IFV *)
  datatype HygieneSortQualifier =
      Qual_Fm         (* Fm.FV, Fm.IFV(x, psi), Fm.FFI(t, x, phi) *)
    | Qual_Ctx        (* Ctx.FV, Ctx.IFV(v, Gamma), Ctx.FFI *)
    | Qual_ClassTerm  (* ClassTerm.FV, ClassTerm.IFV(x, k), ClassTerm.FFI *)
    | Qual_Generic    (* Unqualified schema token orNFV / Fresh *)

  datatype HygieneOperatorKind =
      Hygiene_IFV of HygieneSortQualifier   (* Binary predicate: Fm.IFV(x, psi), Ctx.IFV(v, Gamma) *)
    | Hygiene_FFI of HygieneSortQualifier   (* Ternary predicate qualified by 3rd arg: Fm.FFI(t, x, phi) *)
    | Hygiene_FV  of HygieneSortQualifier   (* Retained syntactic operator: Fm.FV, Ctx.FV, ClassTerm.FV *)
    | Hygiene_NFV                           (* Not-Free-Variable predicate NFV(X, x, beta) *)
    | Hygiene_Fresh                         (* Freshness side-condition predicate *)

  datatype ReflectionOperatorKind =
      Refl_Quotation          (* < ... > : A.Expression -> Class *)
    | Refl_Antiquotation      (* < ... > : syntactic splicing inside quotation *)
    | Refl_SemanticValuation  (* [[ ... ]] : semantic evaluation Val_rho *)
    | Refl_BinderSplice       (* {| ... |} : binder-variable splice *)
    | Refl_MetaPackaging      (* << ... >> : metalevel packaging *)
    | Refl_Enc                (* Enc : A.Expression -> Class *)
    | Refl_Dec                (* Dec : Class -> A.Expression *)
    | Refl_CodeSuperscript    (* ^code postfix shorthand for Enc *)
    | Refl_Emb                (* Emb / \hookrightarrow *)
    | Refl_MuValuation        (* \mu_A : A.Expression -> Class.Expression *)
    | Refl_Eval               (* eval *)

  datatype ConditionalKind =
      Cond_ClassIfThenElse    (* IF phi THEN A ELSE B FI : Class.Expression *)
    | Cond_SimpleIf           (* simple_if(T_e, b, t_1, t_2) *)
    | Cond_DependentIf        (* if_dep(b, t_1, t_2) : [[T_e(b)]] rendered as if^d_ep / \mathsf{if}_{\mathsf{dep}} *)

  (* Fact 6: Personal Symbol Page Allocation Policy
     Different symbols MUST have different personal symbol pages, with ONLY two exceptions:
       1) DualPage: paired parentheses, brackets, and multi-token delimiters
       2) AlphabetVariablePage: Latin variables (variables.html) or Greek formula metavariables (formula-metavariables.html) *)
  datatype SymbolPageAllocation =
      DedicatedPersonalPage of string                       (* e.g. "symbols/in-pred.html" *)
    | DualSymbolPage of { page : string, pair_id : string } (* e.g. { page = "symbols/parentheses.html", pair_id = "()" } *)
    | AlphabetVariablePage of { page : string, alphabet_group : string }

  fun page_href (DedicatedPersonalPage p) = p
    | page_href (DualSymbolPage { page, ... }) = page
    | page_href (AlphabetVariablePage { page, ... }) = page

  (* The core algebraic classification of what a Symbol actually IS *)
  datatype SymbolEssence =
      Essence_LogicalConnective of {
        is_primitive : bool,
        arity : int,
        ast_constructor : string
      }
    | Essence_PredicateSymbol of {
        is_primitive : bool,
        arity : int,
        domain_sort : string,
        ast_constructor : string
      }
    | Essence_ClassConstant of {
        is_primitive : bool,
        ast_constructor : string
      }
    | Essence_ClassFunctionOp of {
        is_primitive : bool,
        arity : int,
        ast_constructor : string
      }
    | Essence_Binder of {
        kind : BinderKind,
        bound_var_sort : VariableSort, (* Fact 2 & Directive 17: ClassComprehension MUST bind VarSort_Class *)
        ast_constructor : string
      }
    | Essence_Conditional of {
        kind : ConditionalKind,
        ast_constructor : string
      }
    | Essence_SortOrType of {
        is_semantic_object : bool,     (* Fact 1: true for Class, Bool, Type -> cannot be free or bound! *)
        stored_sml_type : string,      (* Off-by-One rule: e.g. "Nonstored.t (expressions in Class_Expre)" *)
        ast_constructor : string
      }
    | Essence_ReflectionOp of {
        kind : ReflectionOperatorKind,
        metalevel : Metalevel,
        ast_constructor : string
      }
    | Essence_HygieneOp of {
        kind : HygieneOperatorKind,
        metalevel : Metalevel,         (* Fact 4: hygiene side conditions live at Metalevel 1 *)
        ast_constructor : string
      }
    | Essence_DerivabilityTurnstile of {
        variant : SystemVariant,
        metalevel : Metalevel,
        ast_constructor : string
      }
    | Essence_StructuralDelimiter of {
        pair_group : string,
        role_summary : string
      }
    | Essence_SchematicVariable of {
        var_sort : VariableSort
      }

  (* Surface notation triple: Unicode, LaTeX, and ANSII (with whitespace rule for " in ") *)
  type SurfaceNotation = {
    unicode : string,
    latex   : string,
    ansii   : string
  }

  (* Complete typed specification of a Symbol *)
  type SymbolDef = {
    sym_id        : string,
    notation      : SurfaceNotation,
    fixity        : Fixity,
    essence       : SymbolEssence,
    variant       : SystemVariant,
    page_target   : SymbolPageAllocation,
    signature_str : string,
    short_title   : string,
    formal_or_nl_def : string,
    canonical_entries : (string * string) list
  }

  (* ----------------------------------------------------------------------- *)
  (* 6. Pure Pattern-Matching Accessors & Renderers from the Datatype        *)
  (* ----------------------------------------------------------------------- *)
  fun essence_category_badge (Essence_LogicalConnective { is_primitive, ... }) =
        if is_primitive then "Primitive Logical Connective" else "Defined Logical Connective"
    | essence_category_badge (Essence_PredicateSymbol { is_primitive, arity, ... }) =
        (if is_primitive then "Primitive " else "Defined ") ^ Int.toString arity ^ "-ary Predicate Symbol"
    | essence_category_badge (Essence_ClassConstant { is_primitive, ... }) =
        if is_primitive then "Primitive Class Constant" else "Defined Class Constant"
    | essence_category_badge (Essence_ClassFunctionOp { is_primitive, arity, ... }) =
        (if is_primitive then "Primitive " else "Defined ") ^ Int.toString arity ^ "-ary Class Operator"
    | essence_category_badge (Essence_Binder _) =
        "Variable-Binding Operator (Binder)"
    | essence_category_badge (Essence_Conditional { kind = Cond_DependentIf, ... }) =
        "Dependent Conditional Functional Symbol"
    | essence_category_badge (Essence_Conditional _) =
        "Conditional Functional Symbol"
    | essence_category_badge (Essence_SortOrType { is_semantic_object, ... }) =
        if is_semantic_object then "Semantic Sort / Conglomerate Type" else "Syntactic Expression Sort"
    | essence_category_badge (Essence_ReflectionOp _) =
        "Metatheoretic Reflection / Coding Operator"
    | essence_category_badge (Essence_HygieneOp _) =
        "Type-Qualified Syntactic Hygiene Operator (+1 Metatheory)"
    | essence_category_badge (Essence_DerivabilityTurnstile _) =
        "Formal Derivability / Typing Judgment Turnstile"
    | essence_category_badge (Essence_StructuralDelimiter _) =
        "Paired Structural Delimiter"
    | essence_category_badge (Essence_SchematicVariable { var_sort }) =
        "Schematic Variable (" ^ variable_sort_noun var_sort ^ ")"

  fun essence_ast_constructor (Essence_LogicalConnective { ast_constructor, ... }) = ast_constructor
    | essence_ast_constructor (Essence_PredicateSymbol { ast_constructor, ... })   = ast_constructor
    | essence_ast_constructor (Essence_ClassConstant { ast_constructor, ... })     = ast_constructor
    | essence_ast_constructor (Essence_ClassFunctionOp { ast_constructor, ... })   = ast_constructor
    | essence_ast_constructor (Essence_Binder { ast_constructor, ... })            = ast_constructor
    | essence_ast_constructor (Essence_Conditional { ast_constructor, ... })       = ast_constructor
    | essence_ast_constructor (Essence_SortOrType { ast_constructor, ... })        = ast_constructor
    | essence_ast_constructor (Essence_ReflectionOp { ast_constructor, ... })      = ast_constructor
    | essence_ast_constructor (Essence_HygieneOp { ast_constructor, ... })         = ast_constructor
    | essence_ast_constructor (Essence_DerivabilityTurnstile { ast_constructor, ... }) = ast_constructor
    | essence_ast_constructor (Essence_StructuralDelimiter _)                      = "DelimiterToken"
    | essence_ast_constructor (Essence_SchematicVariable { var_sort })             =
        "Var(" ^ variable_sort_signature var_sort ^ ")"

  (* ----------------------------------------------------------------------- *)
  (* 7. Executable Factbook & Epistemic Invariant Checkers                   *)
  (* ----------------------------------------------------------------------- *)

  (* Fact 1: Semantic objects (Class, Bool, Type) cannot be free or bound. *)
  fun check_fact1_semantic_sort_not_variable (sym : SymbolDef) : bool =
    let
      val d = #formal_or_nl_def sym ^ " " ^ #short_title sym
    in
      not (String.isSubstring "Bound Class" d)
      andalso not (String.isSubstring "Free Class" d)
      andalso not (String.isSubstring "Bound or free Class" d)
    end

  (* Directive 17: Class comprehension {x | phi(x)} MUST bind a Class variable (never Set). *)
  fun check_comprehension_binds_class (sym : SymbolDef) : bool =
    case #essence sym of
        Essence_Binder { kind = Binder_ClassComprehension, bound_var_sort, ... } =>
          bound_var_sort = VarSort_Class
      | _ => true

  (* Set Theory Rule #21: In ANSII mode, membership " in " and " notin " must have surrounding spaces. *)
  fun check_ansii_in_whitespace (sym : SymbolDef) : bool =
    let
      val a = #ansii (#notation sym)
    in
      if #sym_id sym = "in" then a = " in "
      else if #sym_id sym = "notin" then a = " notin "
      else true
    end

  (* Fact 6: Distinct symbols must have distinct personal pages, except DualSymbolPage and AlphabetVariablePage. *)
  fun check_fact6_distinct_personal_pages (syms : SymbolDef list) : (bool * string list) =
    let
      fun loop [] _ errs = (List.null errs, List.rev errs)
        | loop (s :: rest) seen errs =
            case #page_target s of
                DedicatedPersonalPage p =>
                  if List.exists (fn (_, p2) => p = p2) seen then
                    loop rest seen (("Duplicate DedicatedPersonalPage: " ^ p ^ " on " ^ #sym_id s) :: errs)
                  else
                    loop rest ((#sym_id s, p) :: seen) errs
              | DualSymbolPage _ => loop rest seen errs
              | AlphabetVariablePage _ => loop rest seen errs
    in
      loop syms [] []
    end

  (* Fact 8: Hygiene operators must be type-qualified (Fm.IFV, Ctx.IFV, Fm.FFI, etc.) and at Metalevel 1. *)
  fun check_fact8_hygiene_qualification (sym : SymbolDef) : bool =
    case #essence sym of
        Essence_HygieneOp { kind, metalevel, ... } =>
          metalevel = Metalevel1_SideCondition andalso
          (case kind of
               Hygiene_IFV Qual_Generic => false
             | Hygiene_FFI Qual_Generic => false
             | _ => true)
      | _ => true

  fun verify_all_invariants (syms : SymbolDef list) : {
    passed : bool,
    total_symbols : int,
    fact1_ok : bool,
    comprehension_ok : bool,
    ansii_in_ok : bool,
    fact6_ok : bool,
    fact8_ok : bool,
    errors : string list
  } =
    let
      val f1 = List.all check_fact1_semantic_sort_not_variable syms
      val comp = List.all check_comprehension_binds_class syms
      val ans = List.all check_ansii_in_whitespace syms
      val (f6, f6_errs) = check_fact6_distinct_personal_pages syms
      val f8 = List.all check_fact8_hygiene_qualification syms
      val all_ok = f1 andalso comp andalso ans andalso f6 andalso f8
    in
      {
        passed = all_ok,
        total_symbols = List.length syms,
        fact1_ok = f1,
        comprehension_ok = comp,
        ansii_in_ok = ans,
        fact6_ok = f6,
        fact8_ok = f8,
        errors = f6_errs
      }
    end

  (* ----------------------------------------------------------------------- *)
  (* 8. Multi-Format Generators Driven Purely by the SymbolDef Datatype      *)
  (* ----------------------------------------------------------------------- *)
  fun html_escape s =
    let
      fun esc #"&" = "&amp;"
        | esc #"<" = "&lt;"
        | esc #">" = "&gt;"
        | esc #"\"" = "&quot;"
        | esc c = String.str c
    in
      String.translate esc s
    end

  fun json_escape s =
    let
      fun esc #"\"" = "\\\""
        | esc #"\\" = "\\\\"
        | esc #"\n" = "\\n"
        | esc #"\r" = "\\r"
        | esc #"\t" = "\\t"
        | esc c = if Char.ord c < 32 then "" else String.str c
    in
      String.translate esc s
    end

  fun render_symbol_plain_text (idx : int, s : SymbolDef) : string =
    let
      val { unicode, latex, ansii } = #notation s
      val href = page_href (#page_target s)
      val cat = essence_category_badge (#essence s)
      val ctor = essence_ast_constructor (#essence s)
    in
      "[" ^ Int.toString idx ^ "] " ^ unicode ^
      "  (ANSII: \"" ^ ansii ^ "\" | LaTeX: " ^ latex ^ ")\n" ^
      "  ID & Variant:    " ^ #sym_id s ^ " [" ^ variant_to_string (#variant s) ^ "]\n" ^
      "  Essence:         " ^ cat ^ " (AST: " ^ ctor ^ ")\n" ^
      "  Signature:       " ^ #signature_str s ^ "\n" ^
      "  Personal Page:   " ^ href ^ " -- " ^ #short_title s ^ "\n" ^
      "  Definition:      " ^ #formal_or_nl_def s ^ "\n\n"
    end

  fun render_symbol_markdown (idx : int, s : SymbolDef) : string =
    let
      val { unicode, latex, ansii } = #notation s
      val href = page_href (#page_target s)
      val cat = essence_category_badge (#essence s)
      val ctor = essence_ast_constructor (#essence s)
    in
      "### " ^ Int.toString idx ^ ". `" ^ unicode ^ "` \226\128\148 " ^ #short_title s ^ "\n" ^
      "- **Symbol ID**: `" ^ #sym_id s ^ "` (" ^ variant_to_string (#variant s) ^ ")\n" ^
      "- **Notations**: Unicode `" ^ unicode ^ "` | LaTeX `$" ^ latex ^ "$` | ANSII `\"" ^ ansii ^ "\"`\n" ^
      "- **Ontological Essence**: " ^ cat ^ " (`" ^ ctor ^ "`)\n" ^
      "- **Signature**: `" ^ #signature_str s ^ "`\n" ^
      "- **Reference Page**: [" ^ href ^ "](" ^ href ^ ")\n" ^
      "- **Definition**: " ^ #formal_or_nl_def s ^ "\n\n"
    end

  fun render_symbol_html_row (idx : int, s : SymbolDef) : string =
    let
      val { unicode, latex, ansii } = #notation s
      val href = page_href (#page_target s)
      val cat = essence_category_badge (#essence s)
      val ctor = essence_ast_constructor (#essence s)
    in
      "      <tr id=\"sym-" ^ html_escape (#sym_id s) ^ "\" class=\"external-row\">\n" ^
      "        <td class=\"external-num\"><a href=\"" ^ html_escape href ^ "\" class=\"num-anchor\">" ^ Int.toString idx ^ "</a></td>\n" ^
      "        <td class=\"external-entity\">\n" ^
      "          <table class=\"internal-entity-table\">\n" ^
      "            <tbody>\n" ^
      "              <tr class=\"row-unicode\"><th class=\"field-name\">Symbol (Unicode)</th><td class=\"field-value formula-cell\"><a href=\"" ^ html_escape href ^ "\" class=\"sym-link\">" ^ html_escape unicode ^ "</a></td></tr>\n" ^
      "              <tr class=\"row-latex\"><th class=\"field-name\">Symbol (LaTeX)</th><td class=\"field-value formula-cell\">\\(\\href{" ^ html_escape href ^ "}{" ^ latex ^ "}\\) <code>" ^ html_escape latex ^ "</code></td></tr>\n" ^
      "              <tr class=\"row-ansii\"><th class=\"field-name\">Symbol (ANSII)</th><td class=\"field-value formula-cell\"><code>" ^ html_escape ansii ^ "</code></td></tr>\n" ^
      "              <tr><th class=\"field-name\">Ontological Essence</th><td class=\"field-value\"><span class=\"badge badge-def\">" ^ html_escape cat ^ "</span> <code>" ^ html_escape ctor ^ "</code></td></tr>\n" ^
      "              <tr><th class=\"field-name\">Signature</th><td class=\"field-value\"><code>" ^ html_escape (#signature_str s) ^ "</code></td></tr>\n" ^
      "              <tr><th class=\"field-name\">Reference Page</th><td class=\"field-value\"><a href=\"" ^ html_escape href ^ "\" class=\"sym-link\">" ^ html_escape (#short_title s) ^ "</a> (<code>" ^ html_escape href ^ "</code>)</td></tr>\n" ^
      "              <tr><th class=\"field-name\">Definition</th><td class=\"field-value\">" ^ html_escape (#formal_or_nl_def s) ^ "</td></tr>\n" ^
      "            </tbody>\n" ^
      "          </table>\n" ^
      "        </td>\n" ^
      "      </tr>\n"
    end

  fun render_symbol_json (idx : int, s : SymbolDef) : string =
    let
      val { unicode, latex, ansii } = #notation s
      val href = page_href (#page_target s)
      val cat = essence_category_badge (#essence s)
      val ctor = essence_ast_constructor (#essence s)
    in
      "    {\n" ^
      "      \"index\": " ^ Int.toString idx ^ ",\n" ^
      "      \"id\": \"" ^ json_escape (#sym_id s) ^ "\",\n" ^
      "      \"unicode\": \"" ^ json_escape unicode ^ "\",\n" ^
      "      \"latex\": \"" ^ json_escape latex ^ "\",\n" ^
      "      \"ansii\": \"" ^ json_escape ansii ^ "\",\n" ^
      "      \"category\": \"" ^ json_escape cat ^ "\",\n" ^
      "      \"ast_constructor\": \"" ^ json_escape ctor ^ "\",\n" ^
      "      \"signature\": \"" ^ json_escape (#signature_str s) ^ "\",\n" ^
      "      \"page_href\": \"" ^ json_escape href ^ "\",\n" ^
      "      \"title\": \"" ^ json_escape (#short_title s) ^ "\",\n" ^
      "      \"definition\": \"" ^ json_escape (#formal_or_nl_def s) ^ "\"\n" ^
      "    }"
    end

  (* ----------------------------------------------------------------------- *)
  (* 9. Canonical Representative Catalog Using the Typed Datatypes           *)
  (* ----------------------------------------------------------------------- *)
  val canonical_symbols : SymbolDef list = [
    {
      sym_id = "in",
      notation = { unicode = "\226\136\136", latex = "\\in", ansii = " in " },
      fixity = Fixity_InfixBinary 50,
      essence = Essence_PredicateSymbol {
        is_primitive = true,
        arity = 2,
        domain_sort = "Class",
        ast_constructor = "HP (TpIn (x, Y))"
      },
      variant = SharedMKTD,
      page_target = DedicatedPersonalPage "symbols/in-pred.html",
      signature_str = "Class * Class -> Bool | Class.Expression * Class.Expression -> Fm",
      short_title = "Primitive Class Membership Predicate",
      formal_or_nl_def = "Primitive binary membership relation of Morse-Kelley class theory (x is a member of class Y). Surrounded by mandatory spaces in ANSII mode (\" in \").",
      canonical_entries = [("RulClassComprehension", "Class Comprehension"), ("DefIsSet", "Sethood Definition")]
    },
    {
      sym_id = "class_type",
      notation = { unicode = "Class", latex = "\\mathsf{Class}", ansii = "Class" },
      fixity = Fixity_Nullary,
      essence = Essence_SortOrType {
        is_semantic_object = true,
        stored_sml_type = "Nonstored.t (expressions stored in Class_Expre)",
        ast_constructor = "OpClass"
      },
      variant = SharedMKTD,
      page_target = DedicatedPersonalPage "symbols/class-type.html",
      signature_str = "Type (= Class -> Bool, constant-true conglomerate predicate)",
      short_title = "Default Object Domain Type Class",
      formal_or_nl_def = "Semantic domain of all classes (both sets and proper classes). By Fact 1, Class is a semantic object and cannot be free or bound; by the Off-by-One rule, SML stores Class_Expre rather than Class.",
      canonical_entries = [("AxmDiscourseNonEmpty", "Non-Emptiness"), ("DefUniversalClass", "Universal Class V")]
    },
    {
      sym_id = "kappa_comprehension",
      notation = { unicode = "{ x | \240\157\155\151 }", latex = "\\{ x \\mid \\varphi \\}", ansii = "{ x | phi }" },
      fixity = Fixity_EnclosingDelimiter { open_delim = "{", middle_delims = ["|"], close_delim = "}" },
      essence = Essence_Binder {
        kind = Binder_ClassComprehension,
        bound_var_sort = VarSort_Class,
        ast_constructor = "HC (CpKappa (x, phi))"
      },
      variant = SharedMKTD,
      page_target = DualSymbolPage { page = "symbols/class-comprehension.html", pair_id = "{|}" },
      signature_str = "(Variable : Class) * Fm -> Class.Expression",
      short_title = "Class Comprehension Binder",
      formal_or_nl_def = "Primitive class-forming binder {x : Class | phi(x)} (kappa-binder). Binds a class variable x : Class (never Set) ranging over all classes.",
      canonical_entries = [("RulClassComprehension", "Rule 3.01"), ("AxmMetaClassComprehension", "Schema 4.03")]
    },
    {
      sym_id = "if_dep",
      notation = { unicode = "if\225\181\136\226\130\145\226\130\153", latex = "\\mathsf{if}_{\\mathsf{dep}}", ansii = "if_dep" },
      fixity = Fixity_FunctionalApp 3,
      essence = Essence_Conditional {
        kind = Cond_DependentIf,
        ast_constructor = "CpIfDep (b, t1, t2)"
      },
      variant = SharedMKTD,
      page_target = DedicatedPersonalPage "symbols/conditionals-if-dep.html",
      signature_str = "Pi(b : Bool). T_e(b) * T_e(T) * T_e(F) -> [[T_e(b)]]",
      short_title = "Dependent Conditional Branching Operator",
      formal_or_nl_def = "Dependent conditional eliminating b : Bool into type family T_e : Bool -> Type (Entry 3.24 DefDependentConditional).",
      canonical_entries = [("DefDependentConditional", "Entry 3.24")]
    },
    {
      sym_id = "fm_ifv",
      notation = { unicode = "Fm.IFV", latex = "\\mathsf{Fm.IFV}", ansii = "Fm.IFV" },
      fixity = Fixity_FunctionalApp 2,
      essence = Essence_HygieneOp {
        kind = Hygiene_IFV Qual_Fm,
        metalevel = Metalevel1_SideCondition,
        ast_constructor = "TpIFV (x, psi)"
      },
      variant = SharedMKTD,
      page_target = DedicatedPersonalPage "symbols/ifv-pred.html",
      signature_str = "Variable * Fm -> Bool (+1 Metatheory)",
      short_title = "Type-Qualified Formula Is-Free-Variable Predicate",
      formal_or_nl_def = "Fact 8 binary syntactic hygiene predicate Fm.IFV(x, psi) at Metalevel 1 asserting that variable x occurs free in formula psi : Fm.",
      canonical_entries = [("DefClassConditional", "Entry 3.22"), ("DefMetaGeneralisation", "Entry 4.02")]
    },
    {
      sym_id = "fm_ffi",
      notation = { unicode = "Fm.FFI", latex = "\\mathsf{Fm.FFI}", ansii = "Fm.FFI" },
      fixity = Fixity_FunctionalApp 3,
      essence = Essence_HygieneOp {
        kind = Hygiene_FFI Qual_Fm,
        metalevel = Metalevel1_SideCondition,
        ast_constructor = "TpFFI (t, x, phi)"
      },
      variant = SharedMKTD,
      page_target = DedicatedPersonalPage "symbols/ffi-pred.html",
      signature_str = "X.Expression * Variable * Fm -> Bool (+1 Metatheory)",
      short_title = "Type-Qualified Formula Free-For-Instantiation Predicate",
      formal_or_nl_def = "Fact 8 ternary hygiene predicate Fm.FFI((t:X.Expression), x, phi) qualified by its 3rd argument (Fm), holding iff no free variable of t becomes bound when substituted for x in phi.",
      canonical_entries = [("RulForallInstantiation", "Entry 2.01"), ("AxmMetaClassComprehension", "Entry 4.03")]
    },
    {
      sym_id = "quotation_brackets",
      notation = { unicode = "\226\128\185 ... \226\128\186", latex = "\\lsaquo \\dots \\rsaquo", ansii = "<| ... |>" },
      fixity = Fixity_EnclosingDelimiter { open_delim = "\226\128\185", middle_delims = [], close_delim = "\226\128\186" },
      essence = Essence_ReflectionOp {
        kind = Refl_Quotation,
        metalevel = Metalevel0_ObjectFormula,
        ast_constructor = "EQuote"
      },
      variant = SharedMKTD,
      page_target = DualSymbolPage { page = "symbols/quotation.html", pair_id = "<||>" },
      signature_str = "A.Expression -> Class",
      short_title = "Explicit Syntactic Quotation Brackets",
      formal_or_nl_def = "Dual quotation delimiters encoding a finite syntactic expression e : A.Expression into its hereditary set code Enc_A(e) in Code_A.",
      canonical_entries = [("ThmLoeb", "Entry 5.01"), ("ThmSecondIncompleteness", "Entry 5.02")]
    },
    {
      sym_id = "var_x_class",
      notation = { unicode = "x", latex = "x", ansii = "x" },
      fixity = Fixity_Nullary,
      essence = Essence_SchematicVariable {
        var_sort = VarSort_Class
      },
      variant = SharedMKTD,
      page_target = AlphabetVariablePage { page = "symbols/variables.html", alphabet_group = "Latin" },
      signature_str = "x : Class",
      short_title = "Object-Language Class Variable x",
      formal_or_nl_def = "Latin class variable ranging over semantic classes (Fact 2 Sort #3). Grouped on symbols/variables.html per Fact 6.",
      canonical_entries = [("DefEmptySet", "Binder x in {x | bot}")]
    },
    {
      sym_id = "var_phi_fm",
      notation = { unicode = "\240\157\155\151", latex = "\\boldsymbol{\\varphi}", ansii = "phi" },
      fixity = Fixity_Nullary,
      essence = Essence_SchematicVariable {
        var_sort = VarSort_Formula
      },
      variant = SharedMKTD,
      page_target = AlphabetVariablePage { page = "symbols/formula-metavariables.html", alphabet_group = "Greek" },
      signature_str = "phi : Fm (= Bool.Expression)",
      short_title = "Greek Formula Metavariable phi",
      formal_or_nl_def = "Greek metavariable ranging over syntactic formula expressions Fm = Bool.Expression (Fact 2 Sort #6). Grouped on symbols/formula-metavariables.html per Fact 6.",
      canonical_entries = [("AxmPropWeakening", "Entry 1.01")]
    }
  ]

end;
