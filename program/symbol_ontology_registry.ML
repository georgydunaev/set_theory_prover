(* ========================================================================= *)
(* set_theory_prover/program/symbol_ontology_registry.ML                     *)
(* Single-Source Algebraic Symbol Specification (SymbolSpec) &               *)
(* Pure Projection Algorithms (Plan 1, GitLab #8076; Plan 3, GitLab #8078)   *)
(*                                                                           *)
(* [WHY] Replaces parallel 95-entry lookup tables in symbol_pages.ML         *)
(* (symbol_page_kernel_metadata and symbol_formation_rule_info) with a       *)
(* single algebraic SymbolSpec record per symbol and 5 pure projection       *)
(* functions:                                                                *)
(*   1. project_four_stage_ctors    : SymbolSpec -> string                   *)
(*   2. project_signature           : SymbolSpec -> string                   *)
(*   3. project_ctor_args           : SymbolSpec -> string                   *)
(*   4. project_binder_status       : SymbolSpec -> string                   *)
(*   5. project_hott_formation_rule : SymbolSpec -> string * string          *)
(* Plus Plan 3 Step 3.3:                                                     *)
(*   6. derive_def_symbol_spec      : KernelDefinitions.def_cert -> SymbolSpec*)
(* ========================================================================= *)

datatype SortFamily =
    FamClass          (* Class / Class_p / CH* / C* *)
  | FamTruth          (* Bool / Fm / Truth_p / HP* / F* *)
  | FamStmt           (* Stmt / Stmt_p / HA / ApStmt *)
  | FamCtx            (* Ctx / Ctx_p / XCtx *)
  | FamTheory         (* Theory / Theory_p / HI / Ip* *)
  | FamPrf            (* Prf / Prf_p / P*_prf *)
  | FamType           (* UCol / Huge_Col / MKTD2 Type *)
  | FamMeta           (* Reflection / Hygiene / Delimiter *)

datatype ParamRole =
    ParamSubterm of string * string                (* (arg_name, arg_sort) *)
  | ParamBoundVar of string * string * string      (* (var_name, dom_sort, body_name) *)

datatype SurfaceSyntax =
    SynNullary of string                           (* e.g. "\226\136\133", "\226\138\164", "On", "\207\137" *)
  | SynPrefixApp of string                         (* e.g. "\240\157\146\171", "Dom", "Fm.FFI" *)
  | SynPrefixJuxt of string                        (* e.g. "\194\172", "\226\139\131", "\226\139\130" *)
  | SynPostfixWord of string                       (* e.g. "set", "class-function" *)
  | SynInfix of string                             (* e.g. "\226\136\170", "\226\136\136", "\226\128\148\226\134\146" *)
  | SynMixfix of string list                       (* e.g. ["{", ", ", "}"], ["IF ", " THEN ", " ELSE ", " FI"] *)
  | SynTypedBinder of string                       (* e.g. "\226\136\128", "\226\136\131", "!", "\226\136\131!" *)
  | SynClassBinder of string * string * string     (* e.g. ("{", " : Class | ", "}"), ("(\206\185(", " : Class)", ")") *)

type SymbolSpec = {
  slug : string,
  stem : string,
  family : SortFamily,
  syntax : SurfaceSyntax,
  params : ParamRole list,
  res_sort : string,
  sem_res_sort : string,
  defining_laws : string list,
  form_id_override : string option,
  form_rule_override : string option,
  raw_ctor_override : string option,
  ctor_args_override : string option,
  binder_status_override : string option
};

structure SymbolOntologyRegistry =
struct

  val sBar = " \226\148\128\226\148\128\226\148\128 "
  val sTurn = " \226\138\162 "

  fun mk_j (e: string, ty: string) : string = "(" ^ e ^ " : " ^ ty ^ ")"
  fun mk_hyp_j (v: string, vty: string, body: string, bty: string) : string =
    "((" ^ v ^ " : " ^ vty ^ ")" ^ sTurn ^ "(" ^ body ^ " : " ^ bty ^ "))"

  (* Syntactic sort of a language symbol's argument or result: a class is written by a class
     expression and a type by a type expression; Fm is already Truth.Expression (FACTBOOK 4-5). *)
  fun syn_sort "Class" = "Class.Expression"
    | syn_sort "Type" = "Type.Expression"
    | syn_sort s = s

  fun is_language_family FamClass = true
    | is_language_family FamTruth = true
    | is_language_family _ = false

  fun mk_form_nullary (expr: string, res_ty: string) : string =
    "(" ^ sBar ^ mk_j (expr, res_ty) ^ ")"

  fun mk_form_unary ((a1, t1), expr: string, res_ty: string) : string =
    "(" ^ mk_j (a1, t1) ^ sBar ^ mk_j (expr, res_ty) ^ ")"

  fun mk_form_binary ((a1, t1), (a2, t2), expr: string, res_ty: string) : string =
    "(" ^ mk_j (a1, t1) ^ ", " ^ mk_j (a2, t2) ^ sBar ^ mk_j (expr, res_ty) ^ ")"

  fun mk_form_ternary ((a1, t1), (a2, t2), (a3, t3), expr: string, res_ty: string) : string =
    "(" ^ mk_j (a1, t1) ^ ", " ^ mk_j (a2, t2) ^ ", " ^ mk_j (a3, t3) ^ sBar ^ mk_j (expr, res_ty) ^ ")"

  fun mk_form_quaternary ((a1, t1), (a2, t2), (a3, t3), (a4, t4), expr: string, res_ty: string) : string =
    "(" ^ mk_j (a1, t1) ^ ", " ^ mk_j (a2, t2) ^ ", " ^ mk_j (a3, t3) ^ ", " ^ mk_j (a4, t4) ^ sBar ^ mk_j (expr, res_ty) ^ ")"

  (* [WHY] Formation rules of the MKTD1 language are grammar: every premise and the conclusion
     are syntactic sorts (Class.Expression, Fm, Type.Expression, Variable). A binder takes the
     bound variable as a Variable premise, not as a hypothetical typing (x : Class) |- ... ,
     which would mix a semantic type with the syntactic sort Fm (FACTBOOK sections 4-5). *)
  fun mk_form_class_binder (v: string, body: string, bty: string, expr: string, res_ty: string) : string =
    "(" ^ mk_j (v, "Variable") ^ ", " ^ mk_j (body, bty) ^ sBar ^ mk_j (expr, res_ty) ^ ")"

  fun mk_form_quantifier (dom: string, dom_ty: string, v: string, body: string, bty: string, expr: string, res_ty: string) : string =
    "(" ^ mk_j (dom, dom_ty) ^ ", " ^ mk_j (v, "Variable") ^ ", " ^ mk_j (body, bty) ^ sBar ^ mk_j (expr, res_ty) ^ ")"

  fun mk_form_typed_binder (dom: string, dom_ty: string, v: string, body: string, bty: string, expr: string, res_ty: string) : string =
    "(" ^ mk_j (dom, dom_ty) ^ ", " ^ mk_hyp_j (v, dom, body, bty) ^ sBar ^ mk_j (expr, res_ty) ^ ")"

  fun is_bound_var (ParamBoundVar _) = true
    | is_bound_var _ = false

  fun has_binder (spec: SymbolSpec) : bool =
    List.exists is_bound_var (#params spec)

  (* Helper to extract Cp* or Tp* stem from a raw constructor annotation *)
  fun extract_stem pref raw_ctor =
    let
      val plen = String.size pref
      val rlen = String.size raw_ctor
      fun find_p i =
        if i + plen > rlen then NONE
        else if String.substring(raw_ctor, i, plen) = pref then SOME (i + plen)
        else find_p (i + 1)
      fun read_alnum j =
        if j >= rlen then j
        else if Char.isAlphaNum (String.sub(raw_ctor, j)) then read_alnum (j + 1)
        else j
    in
      case find_p 0 of
          NONE => NONE
        | SOME start_i =>
            let val end_i = read_alnum start_i
            in
              if end_i > start_i then SOME (String.substring(raw_ctor, start_i, end_i - start_i))
              else NONE
            end
    end

  (* 1. Project 4-stage SML AST constructors *)
  fun enrich_four_stage_ast_ctor (raw_ctor: string) : string =
    if String.isSubstring "Stage 1a:" raw_ctor then raw_ctor
    else
      case extract_stem "Cp" raw_ctor of
          SOME stem =>
            if stem = "Symbol" then raw_ctor
            else
              "Stage 1a: Cp" ^ stem ^ " :: Class_p  |  Stage 1b: CH" ^ stem ^ " :: Class.Expre  |  Stage 1c: C" ^ stem ^ " :: Class.Expression  [" ^ raw_ctor ^ "]"
        | NONE =>
            (case extract_stem "Tp" raw_ctor of
                 SOME stem =>
                   if stem = "Symbol" then raw_ctor
                   else
                     "Stage 1a: Tp" ^ stem ^ " :: Truth_p  |  Stage 1b: HP" ^ stem ^ " :: Truth.Expre  |  Stage 1c: F" ^ stem ^ " :: Fm (= Truth.Expression)  [" ^ raw_ctor ^ "]"
               | NONE => raw_ctor)

  fun project_four_stage_ctors (spec: SymbolSpec) : string =
    case #raw_ctor_override spec of
        SOME raw => enrich_four_stage_ast_ctor raw
      | NONE =>
          let val st = #stem spec in
            case #family spec of
                FamClass =>
                  if st = "Symbol" then
                    "HC (CpSymbol (\"" ^ #slug spec ^ "\", false, ...))  [registered via KernelDefinitions]"
                  else
                    "Stage 1a: Cp" ^ st ^ " :: Class_p  |  Stage 1b: CH" ^ st ^ " :: Class.Expre  |  Stage 1c: C" ^ st ^ " :: Class.Expression"
              | FamTruth =>
                  if st = "Symbol" then
                    "HP (TpSymbol (\"" ^ #slug spec ^ "\", false, ...))  [registered via KernelDefinitions]"
                  else
                    "Stage 1a: Tp" ^ st ^ " :: Truth_p  |  Stage 1b: HP" ^ st ^ " :: Truth.Expre  |  Stage 1c: F" ^ st ^ " :: Fm (= Truth.Expression)"
              | FamTheory => "HI Ip" ^ st ^ " :: Theory.Expre"
              | FamStmt => "HA ApStmt :: Stmt.Expre"
              | FamCtx => "XCtx :: Ctx"
              | FamPrf => "Prf_id :: Prf"
              | FamType => "OpConstructor U" ^ st ^ " :: Huge.Col.Expression"
              | FamMeta => st
          end

  (* 2. Project syntactic & semantic signature *)
  fun project_signature (spec: SymbolSpec) : string =
    let
      fun syn_dom (ParamSubterm (_, s)) = syn_sort s
        | syn_dom (ParamBoundVar (_, dom, _)) = "(Variable : " ^ dom ^ ")"
      fun sem_dom (ParamSubterm (_, s)) =
            if s = "Class.Expression" then "Class"
            else if s = "Fm" then "Bool"
            else s
        | sem_dom (ParamBoundVar (_, dom, _)) =
            "(" ^ dom ^ " \226\134\146 " ^ #sem_res_sort spec ^ ")"
      val syn_lhs =
        case #params spec of
            [] => ""
          | ps => String.concatWith " \195\151 " (List.map syn_dom ps) ^ " \226\134\146 "
      val sem_lhs =
        case #params spec of
            [] => ""
          | ps => String.concatWith " \195\151 " (List.map sem_dom ps) ^ " \226\134\146 "
      val syn_sig = syn_lhs ^ (if is_language_family (#family spec) then syn_sort (#res_sort spec) else #res_sort spec)
      val sem_sig = sem_lhs ^ #sem_res_sort spec
    in
      if syn_sig = sem_sig orelse #sem_res_sort spec = "" then syn_sig
      else syn_sig ^ "   |   " ^ sem_sig
    end

  (* 3. Project numbered constructor arguments *)
  fun project_ctor_args (spec: SymbolSpec) : string =
    case #ctor_args_override spec of
        SOME s => s
      | NONE =>
          case #params spec of
              [] => "0-ary constant (no arguments)"
            | ps =>
                let
                  fun fmt i (ParamSubterm (nm, s)) =
                        Int.toString i ^ ". " ^ nm ^ " : " ^ s
                    | fmt i (ParamBoundVar (v, dom, body)) =
                        Int.toString i ^ ". Bound variable " ^ v ^ " : Variable (domain " ^ dom ^ "); " ^
                        Int.toString (i + 1) ^ ". Body " ^ body ^ " : " ^ #res_sort spec
                  fun loop _ [] = []
                    | loop i (p :: rest) =
                        let val next_i = (case p of ParamBoundVar _ => i + 2 | _ => i + 1)
                        in fmt i p :: loop next_i rest end
                in
                  String.concatWith "; " (loop 1 ps)
                end

  (* 4. Project binder status (never duplicating signature) *)
  fun strip_duplicate_sig_from_binder_status (s: string) : string =
    let
      val len = String.size s
      fun find_sub pat i =
        let val plen = String.size pat
        in
          if i + plen > len then NONE
          else if String.substring(s, i, plen) = pat then SOME i
          else find_sub pat (i + 1)
        end
    in
      case find_sub " (Syntactic Signature:" 0 of
          SOME idx => String.substring(s, 0, idx)
        | NONE =>
            (case find_sub ", Syntactic Signature:" 0 of
                 SOME idx =>
                   let
                     val prefix = String.substring(s, 0, idx)
                   in
                     if String.isSubstring "(" prefix andalso not (String.isSubstring ")" prefix)
                     then prefix ^ ")"
                     else prefix
                   end
               | NONE => s)
    end

  fun project_binder_status (spec: SymbolSpec) : string =
    case #binder_status_override spec of
        SOME s => strip_duplicate_sig_from_binder_status s
      | NONE =>
          if has_binder spec then
            "YES \226\128\148 Variable-Binding Operator (Binder)"
          else
            let
              val arity = List.length (#params spec)
              val kind_str =
                case #family spec of
                    FamClass => if arity = 0 then "0-ary Functional Symbol / Class Constant" else Int.toString arity ^ "-ary Class Functional Symbol"
                  | FamTruth => if arity = 0 then "0-ary Logical Formula Constant" else Int.toString arity ^ "-ary Predicate / Logical Connective Symbol"
                  | _ => Int.toString arity ^ "-ary Symbol"
            in
              "No \226\128\148 " ^ kind_str
            end

  (* Render surface expression from SurfaceSyntax and parameter names *)
  fun render_surface_expr (spec: SymbolSpec) : string =
    let
      val arg_names =
        List.map
          (fn ParamSubterm (nm, _) => nm
            | ParamBoundVar (v, _, _) => v)
          (#params spec)
    in
      case (#syntax spec, #params spec) of
          (SynNullary s, _) => s
        | (SynPrefixApp f, _) => f ^ "(" ^ String.concatWith ", " arg_names ^ ")"
        | (SynPrefixJuxt f, [ParamSubterm (a, _)]) => "(" ^ f ^ a ^ ")"
        | (SynPostfixWord w, [ParamSubterm (a, _)]) => "(" ^ a ^ " " ^ w ^ ")"
        | (SynInfix op_s, [ParamSubterm (a, _), ParamSubterm (b, _)]) => "(" ^ a ^ " " ^ op_s ^ " " ^ b ^ ")"
        | (SynMixfix [l, r], [ParamSubterm (a, _)]) => l ^ a ^ r
        | (SynMixfix [l, m, r], [ParamSubterm (a, _), ParamSubterm (b, _)]) => l ^ a ^ m ^ b ^ r
        | (SynMixfix [p0, p1, p2, p3], [ParamSubterm (a, _), ParamSubterm (b, _), ParamSubterm (c, _)]) =>
            "(" ^ p0 ^ a ^ p1 ^ b ^ p2 ^ c ^ p3 ^ ")"
        | (SynTypedBinder q, [ParamSubterm (dom, _), ParamBoundVar (v, _, body)]) =>
            "(" ^ q ^ "(" ^ v ^ " : " ^ dom ^ ")" ^ body ^ ")"
        | (SynClassBinder (l, m, r), [ParamBoundVar (v, _, body)]) =>
            l ^ v ^ m ^ body ^ r
        | _ => #stem spec ^ "(" ^ String.concatWith ", " arg_names ^ ")"
    end

  (* 5. Project HoTT-style formation rule (form_id, rule_str) *)
  fun project_hott_formation_rule (spec: SymbolSpec) : string * string =
    let
      val default_form_id =
        case (#family spec, #syntax spec, #params spec) of
            (FamTruth, SynTypedBinder _, _) => "FormQuantifier"
          | (FamClass, SynClassBinder ("{", _, "}"), _) => "FormClassComprehension"
          | (FamClass, SynClassBinder _, _) => "FormDescriptionBinder"
          | (FamTruth, SynNullary _, []) => "FormNullaryFormulaConst"
          | (FamTruth, SynPrefixJuxt _, [_]) => "FormUnaryConnective"
          | (FamTruth, SynInfix _, [ParamSubterm (_, "Fm"), ParamSubterm (_, "Fm")]) => "FormBinaryConnective"
          | (FamClass, SynNullary _, []) => "FormNullaryClassConst"
          | (FamClass, _, [_]) => "FormUnaryClassOp"
          | (FamClass, _, [_, _]) => "FormBinaryClassOp"
          | (FamClass, _, [_, _, _]) => "FormTernaryClassOp"
          | (FamClass, _, [_, _, _, _]) => "FormTernaryClassOp"
          | (FamTruth, _, [_]) => "FormUnaryClassPred"
          | (FamTruth, _, [_, _]) => "FormBinaryClassPred"
          | (FamMeta, _, _) => "FormMetaHygiene"
          | _ => "FormTypeConstructor"
      val form_id =
        case #form_id_override spec of
            SOME id => id
          | NONE => default_form_id
      val expr = render_surface_expr spec
      val lang = is_language_family (#family spec)
      fun sy t = if lang then syn_sort t else t
      val res = sy (#res_sort spec)
      val rule_str =
        case #form_rule_override spec of
            SOME r => r
          | NONE =>
              (case #params spec of
                   [] => mk_form_nullary (expr, res)
                 | [ParamSubterm (a1, t1)] => mk_form_unary ((a1, sy t1), expr, res)
                 | [ParamSubterm (a1, t1), ParamSubterm (a2, t2)] =>
                     mk_form_binary ((a1, sy t1), (a2, sy t2), expr, res)
                 | [ParamSubterm (a1, t1), ParamSubterm (a2, t2), ParamSubterm (a3, t3)] =>
                     mk_form_ternary ((a1, sy t1), (a2, sy t2), (a3, sy t3), expr, res)
                 | [ParamSubterm (a1, t1), ParamSubterm (a2, t2), ParamSubterm (a3, t3), ParamSubterm (a4, t4)] =>
                     mk_form_quaternary ((a1, sy t1), (a2, sy t2), (a3, sy t3), (a4, sy t4), expr, res)
                 | [ParamBoundVar (v, _, body)] =>
                     mk_form_class_binder (v, body, "Fm", expr, res)
                 | [ParamSubterm (dom, dom_ty), ParamBoundVar (v, _, body)] =>
                     if lang then mk_form_quantifier (dom, sy dom_ty, v, body, "Fm", expr, res)
                     else mk_form_typed_binder (dom, dom_ty, v, body, "Fm", expr, res)
                 | _ => mk_form_nullary (expr, res))
    in
      (form_id, rule_str)
    end

  (* 6. Plan 3 Step 3.3: Algorithmically derive SymbolSpec from KernelDefinitions.def_cert *)
  fun derive_def_symbol_spec (cert: KernelDefinitions.def_cert) : SymbolSpec =
    let
      val def_nm = KernelDefinitions.def_name cert
      val arity = KernelDefinitions.def_arity cert
      val is_pred = KernelDefinitions.def_is_predicate cert
      val raw_vars = List.take (KernelDefinitions.def_vars cert, arity)
      fun var_str (LVariable_id (IVariable_t (EInject (IName_Expre (HS s))))) = s
        | var_str _ = "X"
      val params = List.map (fn lv => ParamSubterm (var_str lv, "Class")) raw_vars
      val (_, body_fm) = DefGen.strip_fora (KernelDefinitions.def_formula cert)
      val (sym_name, is_infix) =
        case body_fm of
            EInject (HP (TpIff (EInject (HP (TpSymbol (s, inf, _))), _))) => (s, inf)
          | EInject (HP (TpEq (EInject (HC (CpSymbol (s, inf, _))), _))) => (s, inf)
          | _ => (def_nm, false)
      val syn =
        if arity = 0 then SynNullary sym_name
        else if is_infix andalso arity = 2 then SynInfix sym_name
        else if is_infix andalso arity = 1 then SynPostfixWord sym_name
        else SynPrefixApp sym_name
      val fam = if is_pred then FamTruth else FamClass
      val res_s = if is_pred then "Fm" else "Class"
      val sem_s = if is_pred then "Bool" else "Class"
      val arg_list_str =
        String.concatWith ", "
          (List.map (fn ParamSubterm (v, _) => "EInject (HLO (VClass " ^ v ^ "))" | _ => "") params)
      val inf_str = if is_infix then "true" else "false"
      val raw_ctor =
        if is_pred then
          "HP (TpSymbol (\"" ^ sym_name ^ "\", " ^ inf_str ^ ", [" ^ arg_list_str ^ "]))  [" ^ def_nm ^ " in KernelDefinitions]"
        else
          "HC (CpSymbol (\"" ^ sym_name ^ "\", " ^ inf_str ^ ", [" ^ arg_list_str ^ "]))  [" ^ def_nm ^ " in KernelDefinitions]"
    in
      {
        slug = sym_name ^ (if is_pred then "-pred.html" else "-op.html"),
        stem = "Symbol",
        family = fam,
        syntax = syn,
        params = params,
        res_sort = res_s,
        sem_res_sort = sem_s,
        defining_laws = [def_nm],
        form_id_override = NONE,
        form_rule_override = NONE,
        raw_ctor_override = SOME raw_ctor,
        ctor_args_override = NONE,
        binder_status_override = NONE
      }
    end

  (* Verify Plan 3 Step 3.3 derivation on all TpSymbol/CpSymbol KernelDefinitions certificates *)
  val derived_kernel_def_specs : SymbolSpec list =
    List.map derive_def_symbol_spec [
      def_natural_number_models_cert,
      def_limit_ord_cert,
      def_indexed_union_closed_cert,
      def_v_stage_laws_cert,
      def_v_stage_graph_cert,
      def_rank_laws_cert,
      def_rank_graph_cert,
      def_domain_restriction_cert,
      def_transfinite_approx_cert,
      def_transfinite_rec_graph_cert,
      def_von_neumann_step_g_cert,
      def_reduced_var_subst_cert
    ]


  (* Raw metadata and formation rule projections unified into SymbolSpec *)
fun raw_kernel_metadata slug =
  case slug of
      "class-comprehension.html" =>
        ("HC (CpKappa of 'Class_Truth_FUNEX)  [in datatype Class_p, typetheory.ML:554]",
         "1. Bound variable x : Variable (default type Class, never Set); 2. Formula matrix \240\157\155\151 : Fm (= Bool.Expression)",
         "YES \226\128\148 Variable-Binding Class-Forming Functional Symbol (Binder, Syntactic Signature: Variable \195\151 Fm \226\134\146 Class.Expression). All three tokens '{', '|', and '}' in { x | \240\157\155\151 } link to this single symbol page.",
         ["RulClassComprehension"])
    | "impl-conn.html" =>
        ("HP (TpImpl of ('Truth_EXP * 'Truth_EXP))  [in datatype Truth_p, typetheory.ML:651]",
         "1. Antecedent formula \240\157\155\130 : Fm; 2. Consequent formula \240\157\155\131 : Fm",
         "No \226\128\148 Binary Logical Connective (Formula-Forming Symbol, Syntactic Signature: Fm \195\151 Fm \226\134\146 Fm)",
         ["AxmPropWeakening", "AxmPropFrege", "RulModusPonens"])
    | "iff-conn.html" =>
        ("HP (TpIff of ('Truth_EXP * 'Truth_EXP))  [in datatype Truth_p, typetheory.ML:652]",
         "1. Left formula \240\157\155\130 : Fm; 2. Right formula \240\157\155\131 : Fm",
         "No \226\128\148 Binary Logical Connective (Logical Equivalence, Syntactic Signature: Fm \195\151 Fm \226\134\146 Fm)",
         ["DefIff"])
    | "and-conn.html" =>
        ("HP (TpAnd of ('Truth_EXP * 'Truth_EXP))  [in datatype Truth_p, typetheory.ML:653]",
         "1. Left conjunct \240\157\155\130 : Fm; 2. Right conjunct \240\157\155\131 : Fm",
         "No \226\128\148 Binary Logical Connective (Conjunction, Syntactic Signature: Fm \195\151 Fm \226\134\146 Fm)",
         ["AxmPropConjLeft", "AxmPropConjRight", "AxmPropConjIntro"])
    | "or-conn.html" =>
        ("HP (TpOr of ('Truth_EXP * 'Truth_EXP))  [in datatype Truth_p, typetheory.ML:654]",
         "1. Left disjunct \240\157\155\130 : Fm; 2. Right disjunct \240\157\155\131 : Fm",
         "No \226\128\148 Binary Logical Connective (Disjunction, Syntactic Signature: Fm \195\151 Fm \226\134\146 Fm)",
         ["AxmPropDisjLeft", "AxmPropDisjRight", "AxmPropDisjElim"])
    | "neg-conn.html" =>
        ("HP (TpNeg of 'Truth_EXP)  [in datatype Truth_p, typetheory.ML:650]",
         "1. Negated formula \240\157\155\130 : Fm",
         "No \226\128\148 Unary Logical Connective (Negation, Syntactic Signature: Fm \226\134\146 Fm)",
         ["AxmPropNegElim", "AxmPropNegIntro", "AxmPropExcludedMiddle"])
    | "top-const.html" =>
        ("HP TpTop  [in datatype Truth_p, typetheory.ML:649]",
         "0-ary constant (no arguments)",
         "No \226\128\148 0-ary Logical Formula Constant (Verum, Syntactic Signature: Fm)",
         ["AxmPropVerum"])
    | "bot-const.html" =>
        ("HP TpBot  [in datatype Truth_p, typetheory.ML:648]",
         "0-ary constant (no arguments)",
         "No \226\128\148 0-ary Logical Formula Constant (Falsum, Syntactic Signature: Fm)",
         ["AxmPropExFalso"])
    | "forall-binder.html" =>
        ("HP (TpFora of (UCol * 'Truth_AFUNEX))  [in datatype Truth_p, typetheory.ML:655]",
         "1. Domain conglomerate A : UCol (default Class); 2. Bound variable x : Variable; 3. Body \240\157\155\151 : Fm",
         "YES \226\128\148 Universal Quantifier Binder (Syntactic Signature: (Variable : Type) \195\151 Fm \226\134\146 Fm; and bounded macro \226\136\128(x\226\136\136Y),\240\157\155\151)",
         ["RulForallInstantiation", "RulForallAbstraction"])
    | "exists-binder.html" =>
        ("HP (TpExis of (UCol * 'Truth_AFUNEX))  [in datatype Truth_p, typetheory.ML:656]",
         "1. Domain conglomerate A : UCol (default Class); 2. Bound variable x : Variable; 3. Body \240\157\155\151 : Fm",
         "YES \226\128\148 Existential Quantifier Binder (Syntactic Signature: (Variable : Type) \195\151 Fm \226\134\146 Fm; and bounded macro \226\136\131(x\226\136\136Y),\240\157\155\151)",
         ["RulExistsInstantiation", "RulExistsAbstraction"])
    | "uniq-binder.html" =>
        ("HP (TpUniq of (UCol * 'Truth_AFUNEX))  [in datatype Truth_p, typetheory.ML:657]",
         "1. Domain conglomerate A : UCol; 2. Bound variable v : Variable; 3. Body \240\157\155\151 : Fm",
         "YES \226\128\148 At-Most-One Uniqueness Binder (Syntactic Signature: (Variable : Type) \195\151 Fm \226\134\146 Fm)",
         ["DefAtMostOneBinder"])
    | "exists-uniq-binder.html" =>
        ("HP (TpExisUniq of (UCol * 'Truth_AFUNEX))  [in datatype Truth_p, typetheory.ML:658]",
         "1. Domain conglomerate A : UCol; 2. Bound variable v : Variable; 3. Body \240\157\155\151 : Fm",
         "YES \226\128\148 Unique Existence Quantifier Binder (Syntactic Signature: (Variable : Type) \195\151 Fm \226\134\146 Fm)",
         ["DefExistsUniqueBinder"])
    | "iota-binder.html" =>
        ("HC (CpIota of 'Class_Truth_FUNEX)  [in datatype Class_p, typetheory.ML:573]",
         "1. Bound variable x : Variable (type Class); 2. Defining formula \240\157\155\151 : Fm",
         "YES \226\128\148 Definite Description Term-Forming Binder (Syntactic Signature: (Variable : Class) \195\151 Fm \226\134\146 Class.Expression)",
         ["DefExistsUniqueBinder"])
    | "eps-binder.html" =>
        ("HC (CpEps of 'Class_Truth_FUNEX)  [in datatype Class_p, typetheory.ML:572]",
         "1. Bound variable x : Variable (type Class); 2. Matrix formula \240\157\155\151 : Fm",
         "YES \226\128\148 Hilbert Indefinite Choice / Tau Term-Forming Binder (Syntactic Signature: (Variable : Class) \195\151 Fm \226\134\146 Class.Expression)",
         ["AxmSizeLimitation"])
    | "lambda-binder.html" =>
        ("EFun of (UCol * 'a LBound_id)  [in datatype EXP, typetheory.ML:802]",
         "1. Domain type A : UCol; 2. Bound variable x : Variable; 3. Body term t(x)",
         "YES \226\128\148 Function / Class-Family Abstraction Binder (Syntactic Signature: (Variable : A) \195\151 B.Expression \226\134\146 (\206\160(x:A),B(x)).Expression)",
         ["DefPiPredicateModel"])
    | "sigma-binder.html" =>
        ("Sigma_def_entry  [Defined Class/Type Constructor, foundations.ML / entries.ML (3.38 DefSigmaModel)]",
         "1. Set-and-class-valued family B : Family (or bound variable a : A and family B(a))",
         "YES \226\128\148 Dependent Sum Binder / Conglomerate Type Constructor (Syntactic Signature: Class.Expression \226\134\146 Class.Expression)",
         ["DefSigmaModel"])
    | "pi-binder.html" =>
        ("Pi_def_entry  [Defined Class/Type Constructor, foundations.ML / entries.ML (3.39 DefPiPredicateModel)]",
         "1. Set-and-class-valued family B : Family (or bound variable a : A and family B(a))",
         "YES \226\128\148 Dependent Product Binder / Conglomerate Type Constructor (Syntactic Signature: Class.Expression \226\134\146 Class.Expression)",
         ["DefPiPredicateModel"])
    | "in-pred.html" =>
        ("HP (TpIn of ('Class_EXP * 'Class_EXP))  [in datatype Truth_p, typetheory.ML:659]",
         "1. Element class term x : Class.Expression; 2. Container class term Y : Class.Expression",
         "No \226\128\148 Primitive Binary Infix Predicate Symbol (Syntactic Signature: Class.Expression \195\151 Class.Expression \226\134\146 Fm)",
         ["RulClassComprehension", "AxmExtensionality", "AxmHeredity", "AxmExponent", "AxmRegularity", "AxmSizeLimitation", "AxmOmegaIsSet", "AxmTarskiUniverses"])
    | "notin-pred.html" =>
        ("HP (TpNeg (HP (TpIn (x, Y))))  [in datatype Truth_p, typetheory.ML:650,659]",
         "1. Element class term x : Class.Expression; 2. Container class term Y : Class.Expression",
         "No \226\128\148 Defined Binary Infix Predicate Symbol (Syntactic Signature: Class.Expression \195\151 Class.Expression \226\134\146 Fm)",
         ["DefEmptySet"])
    | "eq-pred.html" =>
        ("HP (TpEq of (UCol * 'a * 'a))  [in datatype Truth_p, typetheory.ML:660]",
         "1. Sort A : UCol; 2. Left term X : A.Expression; 3. Right term Y : A.Expression",
         "No \226\128\148 Binary Infix Identity Predicate Symbol (Syntactic Signature: A.Expression \195\151 A.Expression \226\134\146 Fm)",
         ["AxmLeftInSound", "AxmRightInSound", "AxmExtensionality"])
    | "neq-pred.html" =>
        ("HP (TpNeg (HP (TpEq (A, X, Y))))  [in datatype Truth_p, typetheory.ML:650,660]",
         "1. Sort A : UCol; 2. Left term X : A.Expression; 3. Right term Y : A.Expression",
         "No \226\128\148 Defined Binary Infix Inequality Predicate Symbol (Syntactic Signature: A.Expression \195\151 A.Expression \226\134\146 Fm)",
         ["AxmExtensionality"])
    | "sub-pred.html" =>
        ("HP (TpSub of ('Class_EXP * 'Class_EXP))  [in datatype Truth_p, typetheory.ML:679]",
         "1. Subclass term X : Class.Expression; 2. Superclass term Y : Class.Expression",
         "No \226\128\148 Defined Binary Infix Predicate Symbol (Syntactic Signature: Class.Expression \195\151 Class.Expression \226\134\146 Fm)",
         ["DefSubclass"])
    | "set-pred.html" =>
        ("HP (TpSet of 'Class_EXP)  [in datatype Truth_p, typetheory.ML:661]",
         "1. Class term X : Class.Expression",
         "No \226\128\148 Defined Unary Postfix Predicate Symbol (Syntactic Signature: Class.Expression \226\134\146 Fm)",
         ["DefIsSet"])
    | "proper-pred.html" =>
        ("HP (TpProper of 'Class_EXP)  [in datatype Truth_p, typetheory.ML:662]",
         "1. Class term K : Class.Expression",
         "No \226\128\148 Defined Unary Postfix Predicate Symbol (Syntactic Signature: Class.Expression \226\134\146 Fm)",
         ["DefIsProperClass"])
    | "emptyset-const.html" =>
        ("HC CpEmptySet  [in datatype Class_p, typetheory.ML:555]",
         "0-ary constant (no arguments)",
         "No \226\128\148 Defined 0-ary Functional Symbol / Class Constant (Syntactic Signature: Class.Expression)",
         ["DefEmptySet"])
    | "universal-class-const.html" =>
        ("HC CpSets  [in datatype Class_p, typetheory.ML:556]",
         "0-ary constant (no arguments)",
         "No \226\128\148 Defined 0-ary Functional Symbol / Class Constant (Syntactic Signature: Class.Expression)",
         ["DefUniversalClass"])
    | "power-op.html" =>
        ("HC (CpPower of 'Class_EXP)  [in datatype Class_p, typetheory.ML:559]",
         "1. Class term K : Class.Expression",
         "No \226\128\148 Unary Prefix Functional Symbol (Syntactic Signature: Class.Expression \226\134\146 Class.Expression)",
         ["DefPowerClass"])
    | "trans-pred.html" =>
        ("HP (TpTrans of 'Class_EXP)  [in datatype Truth_p, typetheory.ML:664]",
         "1. Class term X : Class.Expression",
         "No \226\128\148 Defined Unary Prefix Predicate Symbol (Syntactic Signature: Class.Expression \226\134\146 Fm)",
         ["DefTransitiveClass"])
    | "ord-pred.html" =>
        ("HP (TpOrd of 'Class_EXP)  [in datatype Truth_p, typetheory.ML:670]",
         "1. Class term X : Class.Expression",
         "No \226\128\148 Defined Unary Prefix Predicate Symbol (Syntactic Signature: Class.Expression \226\134\146 Fm)",
         ["DefOrdinalClass"])
    | "on-const.html" =>
        ("HC CpOn  [in datatype Class_p, typetheory.ML:557]",
         "0-ary constant (no arguments)",
         "No \226\128\148 Defined 0-ary Functional Symbol / Class Constant (Syntactic Signature: Class.Expression)",
         ["DefClassOfOrdinals"])
    | "bigunion-op.html" =>
        ("HC (CpUnion of 'Class_EXP)  [in datatype Class_p, typetheory.ML:570]",
         "1. Class family term X : Class.Expression",
         "No \226\128\148 Unary Prefix Functional Symbol (Syntactic Signature: Class.Expression \226\134\146 Class.Expression)",
         ["DefUnaryUnion"])
    | "biginter-op.html" =>
        ("HC (CpInter of 'Class_EXP)  [in datatype Class_p, typetheory.ML:569]",
         "1. Class family term X : Class.Expression",
         "No \226\128\148 Unary Prefix Functional Symbol (Syntactic Signature: Class.Expression \226\134\146 Class.Expression)",
         ["DefUnaryIntersection"])
    | "binunion-op.html" =>
        ("HC (CpBinUnion of ('Class_EXP * 'Class_EXP))  [in datatype Class_p, typetheory.ML:568]",
         "1. Left class term A : Class.Expression; 2. Right class term B : Class.Expression",
         "No \226\128\148 Binary Infix Functional Symbol (Syntactic Signature: Class.Expression \195\151 Class.Expression \226\134\146 Class.Expression)",
         ["DefBinaryUnion"])
    | "bininter-op.html" =>
        ("HC (CpBinInter of ('Class_EXP * 'Class_EXP))  [in datatype Class_p, typetheory.ML:567]",
         "1. Left class term A : Class.Expression; 2. Right class term B : Class.Expression",
         "No \226\128\148 Binary Infix Functional Symbol (Syntactic Signature: Class.Expression \195\151 Class.Expression \226\134\146 Class.Expression)",
         ["DefBinaryIntersection"])
    | "dom-op.html" =>
        ("HC (CpDom of 'Class_EXP)  [in datatype Class_p, typetheory.ML:560]",
         "1. Relation/family class term F : Class.Expression",
         "No \226\128\148 Unary Prefix Functional Symbol (Syntactic Signature: Class.Expression \226\134\146 Class.Expression)",
         ["DefBigDomain"])
    | "valof-op.html" =>
        ("HC (CpValOf of ('Class_EXP * 'Class_EXP))  [in datatype Class_p, typetheory.ML:566]",
         "1. Relation/function class term F : Class.Expression; 2. Argument class term x : Class.Expression",
         "No \226\128\148 Binary Application Functional Symbol (Syntactic Signature: Class.Expression \195\151 Class.Expression \226\134\146 Class.Expression)",
         ["DefValueAtArg"])
    | "image-op.html" =>
        ("HC (CpImage of ('Class_EXP * 'Class_EXP))  [in datatype Class_p, typetheory.ML:563]",
         "1. Relation/function class term f : Class.Expression; 2. Subdomain class term A : Class.Expression",
         "No \226\128\148 Binary Mixfix Functional Symbol (Syntactic Signature: Class.Expression \195\151 Class.Expression \226\134\146 Class.Expression)",
         ["DefRelationalImage"])
    | "singleton-op.html" =>
        ("HC (CpSingleton of 'Class_EXP)  [in datatype Class_p, typetheory.ML:561]",
         "1. Element class term a : Class.Expression",
         "No \226\128\148 Unary Mixfix Functional Symbol {a} (Syntactic Signature: Class.Expression \226\134\146 Class.Expression)",
         ["DefSingletonSet"])
    | "singleton-pred.html" =>
        ("HP (TpSingleton of 'Class_EXP)  [in datatype Truth_p, typetheory.ML:672]",
         "1. Class term s : Class.Expression",
         "No \226\128\148 Unary Postfix Predicate Symbol (Syntactic Signature: Class.Expression \226\134\146 Fm)",
         ["DefIsSingleton"])
    | "upair-op.html" =>
        ("HC (CpUPair of ('Class_EXP * 'Class_EXP))  [in datatype Class_p, typetheory.ML:564]",
         "1. First element term a : Class.Expression; 2. Second element term b : Class.Expression",
         "No \226\128\148 Binary Mixfix Functional Symbol {a, b} (Syntactic Signature: Class.Expression \195\151 Class.Expression \226\134\146 Class.Expression)",
         ["DefUnorderedPair"])
    | "opair-op.html" =>
        ("HC (CpOPair of ('Class_EXP * 'Class_EXP))  [in datatype Class_p, typetheory.ML:565]",
         "1. First component term A : Class.Expression; 2. Second component term B : Class.Expression",
         "No \226\128\148 Binary Mixfix Functional Symbol (A, B) (Syntactic Signature: Class.Expression \195\151 Class.Expression \226\134\146 Class.Expression)",
         ["DefDunaevOrderedPair"])
    | "ordered-pair.html" =>
        ("opairK_def_entry  [Defined Binary Functional Symbol, entries.ML (3.52 DefKuratowskiPair)]",
         "1. First set term a : Class.Expression; 2. Second set term b : Class.Expression",
         "No \226\128\148 Binary Functional Symbol opairK(a, b) (Syntactic Signature: Class.Expression \195\151 Class.Expression \226\134\146 Class.Expression)",
         ["DefKuratowskiPair"])
    | "set-valued-pred.html" =>
        ("HP (TpSetValued of 'Class_EXP)  [in datatype Truth_p, typetheory.ML:675]",
         "1. Relation class term F : Class.Expression",
         "No \226\128\148 Unary Hyphenated Postfix Predicate Symbol (Syntactic Signature: Class.Expression \226\134\146 Fm)",
         ["DefIsSetValued"])
    | "concentrated-pred.html" =>
        ("HP (TpConcentrated of 'Class_EXP)  [in datatype Truth_p, typetheory.ML:673]",
         "1. Relation class term F : Class.Expression",
         "No \226\128\148 Single Multi-Word Unary Postfix Predicate Symbol 'concentrated set values' (Syntactic Signature: Class.Expression \226\134\146 Fm)",
         ["DefHasConcentratedValues"])
    | "flat-pred.html" =>
        ("HP (TpFlat of 'Class_EXP)  [in datatype Truth_p, typetheory.ML:672]",
         "1. Relation class term F : Class.Expression",
         "No \226\128\148 Single Multi-Word Unary Postfix Predicate Symbol 'flat proper values' (Syntactic Signature: Class.Expression \226\134\146 Fm)",
         ["DefFlatValues"])
    | "family-pred.html" =>
        ("HP (TpFamily of 'Class_EXP)  [in datatype Truth_p, typetheory.ML:674]",
         "1. Relation class term F : Class.Expression",
         "No \226\128\148 Unary Postfix Predicate Symbol (Set-and-Class-Valued Family, Syntactic Signature: Class.Expression \226\134\146 Fm)",
         ["DefFamily"])
    | "class-func-pred.html" =>
        ("HP (TpClassFunc of 'Class_EXP)  [in datatype Truth_p, typetheory.ML:676]",
         "1. Family class term F : Class.Expression",
         "No \226\128\148 Unary Hyphenated Postfix Predicate Symbol (Class-Function, Syntactic Signature: Class.Expression \226\134\146 Fm)",
         ["DefClassFunction"])
    | "injective-pred.html" =>
        ("HP (TpInjective of 'Class_EXP)  [in datatype Truth_p, typetheory.ML:677]",
         "1. Class-function term F : Class.Expression",
         "No \226\128\148 Unary Postfix Predicate Symbol (Injectivity, Syntactic Signature: Class.Expression \226\134\146 Fm)",
         ["DefInjectiveClassFunction"])
    | "func-pred.html" =>
        ("HP (TpFunc of 'Class_EXP)  [in datatype Truth_p, typetheory.ML:678]",
         "1. Class-function term f : Class.Expression",
         "No \226\128\148 Unary Postfix Predicate Symbol (Set-Sized Function, Syntactic Signature: Class.Expression \226\134\146 Fm)",
         ["DefSetFunction"])
    | "semi-singleton-pred.html" =>
        ("SemiSingleton_def_entry  [Defined Unary Postfix Predicate Symbol, entries.ML (3.35 DefSemiSingleton)]",
         "1. Class term s : Class.Expression",
         "No \226\128\148 Unary Hyphenated Postfix Predicate Symbol (Syntactic Signature: Class.Expression \226\134\146 Fm)",
         ["DefSemiSingleton"])
    | "sss-pred.html" =>
        ("Sss_def_entry  [Defined Binary Infix Predicate Symbol, entries.ML (3.36 DefSemiSingletonSubclass)]",
         "1. Subclass term s : Class.Expression; 2. Target class term A : Class.Expression",
         "No \226\128\148 Binary Infix Predicate Symbol (Syntactic Signature: Class.Expression \195\151 Class.Expression \226\134\146 Fm)",
         ["DefSemiSingletonSubclass"])
    | "card-leq-pred.html" =>
        ("HP (TpLessEq of ('Class_EXP * 'Class_EXP))  [in datatype Truth_p, typetheory.ML:681]",
         "1. Domain class term A : Class.Expression; 2. Codomain class term B : Class.Expression",
         "No \226\128\148 Binary Infix Predicate Symbol (Cardinality Injection Preorder, Syntactic Signature: Class.Expression \195\151 Class.Expression \226\134\146 Fm)",
         ["DefCardLessEq"])
    | "card-lt-pred.html" =>
        ("HP (TpLess of ('Class_EXP * 'Class_EXP))  [in datatype Truth_p, typetheory.ML:680]",
         "1. Smaller class term A : Class.Expression; 2. Larger class term B : Class.Expression",
         "No \226\128\148 Binary Infix Predicate Symbol (Strict Cardinality Order, Syntactic Signature: Class.Expression \195\151 Class.Expression \226\134\146 Fm)",
         ["DefCardLess"])
    | "card-op.html" =>
        ("HC (CpCard of 'Class_EXP)  [in datatype Class_p, typetheory.ML:571]",
         "1. Class term C : Class.Expression",
         "No \226\128\148 Unary Mixfix Functional Symbol |C| (Syntactic Signature: Class.Expression \226\134\146 Class.Expression)",
         ["DefCardinality"])
    | "card-pred.html" =>
        ("HP (TpCard of 'Class_EXP)  [in datatype Truth_p, typetheory.ML:671]",
         "1. Class term K : Class.Expression",
         "No \226\128\148 Unary Prefix Predicate Symbol (Cardinal Class, Syntactic Signature: Class.Expression \226\134\146 Fm)",
         ["DefIsCardinal"])
    | "hereditary-pred.html" =>
        ("HP (TpHereditary of 'Class_EXP)  [in datatype Truth_p, typetheory.ML:665]",
         "1. Class term U : Class.Expression",
         "No \226\128\148 Unary Prefix Predicate Symbol (Syntactic Signature: Class.Expression \226\134\146 Fm)",
         ["DefHereditaryClass"])
    | "powerful-pred.html" =>
        ("HP (TpPowerful of 'Class_EXP)  [in datatype Truth_p, typetheory.ML:666]",
         "1. Class term U : Class.Expression",
         "No \226\128\148 Unary Prefix Predicate Symbol (Syntactic Signature: Class.Expression \226\134\146 Fm)",
         ["DefPowerfulClass"])
    | "pairful-pred.html" =>
        ("HP (TpPairful of 'Class_EXP)  [in datatype Truth_p, typetheory.ML:667]",
         "1. Class term U : Class.Expression",
         "No \226\128\148 Unary Prefix Predicate Symbol (Syntactic Signature: Class.Expression \226\134\146 Fm)",
         ["DefPairfulClass"])
    | "tight-pred.html" =>
        ("HP (TpTight of 'Class_EXP)  [in datatype Truth_p, typetheory.ML:668]",
         "1. Class term U : Class.Expression",
         "No \226\128\148 Unary Prefix Predicate Symbol (Syntactic Signature: Class.Expression \226\134\146 Fm)",
         ["DefTightClass"])
    | "universe-pred.html" =>
        ("HP (TpUniverse of 'Class_EXP)  [in datatype Truth_p, typetheory.ML:663]",
         "1. Class term U : Class.Expression",
         "No \226\128\148 Unary Postfix Predicate Symbol (Grothendieck-Tarski Universe, Syntactic Signature: Class.Expression \226\134\146 Fm)",
         ["DefGrothendieckUniverse"])
    | "mark-op.html" =>
        ("Mark_def_entry  [Defined Binary Functional Symbol, entries.ML (3.51 DefClassLists & 3.76 DefDunaevOrderedPair)]",
         "1. Class term A : Class.Expression; 2. Index ordinal term n : Class.Expression",
         "No \226\128\148 Binary Functional Symbol (Dunaev Class-List Tagging, Syntactic Signature: Class.Expression \195\151 Class.Expression \226\134\146 Class.Expression)",
         ["DefClassLists"])
    | "pr1-op.html" =>
        ("Pr1_def_entry  [Defined Unary Functional Symbol, entries.ML (3.51 DefClassLists & 3.77 ThmDunaevFirstProjection)]",
         "1. Dunaev class-pair term L : Class.Expression",
         "No \226\128\148 Unary Functional Symbol (First Class-Pair Projection, Syntactic Signature: Class.Expression \226\134\146 Class.Expression)",
         ["DefClassLists"])
    | "pr2-op.html" =>
        ("Pr2_def_entry  [Defined Unary Functional Symbol, entries.ML (3.51 DefClassLists & 3.78 ThmDunaevSecondProjection)]",
         "1. Dunaev class-pair term L : Class.Expression",
         "No \226\128\148 Unary Functional Symbol (Second Class-Pair Projection, Syntactic Signature: Class.Expression \226\134\146 Class.Expression)",
         ["DefClassLists"])
    | "nat-model-pred.html" =>
        ("HP (TpSymbol (\"NatModel\", false, [EInject (HLO (VClass M))]))  [registered via KernelDefinitions in universe_definitions.ML]",
         "1. Class term M : Class.Expression",
         "No \226\128\148 Unary Prefix Predicate Symbol (Set-Theoretic Model of Natural Numbers, Syntactic Signature: Class.Expression \226\134\146 Fm)",
         ["DefNaturalNumberModels"])
    | "ind-pred.html" =>
        ("HP (TpInd of 'Class_EXP)  [in datatype Truth_p, typetheory.ML:669]",
         "1. Class term X : Class.Expression",
         "No \226\128\148 Unary Prefix Predicate Symbol (Narrowest Peano Successor-Inductive Class, Syntactic Signature: Class.Expression \226\134\146 Fm)",
         ["DefInductiveClass"])
    | "omega-const.html" =>
        ("HC CpOmega  [in datatype Class_p, typetheory.ML:558]",
         "0-ary constant (no arguments)",
         "No \226\128\148 0-ary Functional Symbol / Class Constant (Smallest Successor-Inductive Ordinal \207\137, Syntactic Signature: Class.Expression)",
         ["DefOmega"])
    | "class-if-then-else.html" =>
        ("EIf of (Truth_Expre sion * 'a_expre sion * 'a_expre sion)  [in datatype Class_p, typetheory.ML:562]",
         "1. Condition \240\157\155\153 : Fm/Bool; 2. Then-class A : Class.Expression; 3. Else-class B : Class.Expression",
         "No \226\128\148 3-ary Mixfix Functional Symbol (Syntactic Signature: Fm \195\151 Class.Expression \195\151 Class.Expression \226\134\146 Class.Expression; all tokens IF, THEN, ELSE, FI link here)",
         ["DefClassConditional"])
    | "simple-if.html" =>
        ("EIf of (UCol * 'Truth_EXP * 'a * 'a)  [in datatype EXP, typetheory.ML:806]",
         "1. Target type T\226\130\145 : Type; 2. Condition b : Bool; 3. True branch t\226\130\129 : T\226\130\145; 4. False branch t\226\130\130 : T\226\130\145",
         "No \226\128\148 4-ary Polymorphic Functional Symbol",
         ["DefSimpleConditional"])
    | "conditionals-if-dep.html" =>
        ("EIfDep / ifDep_axm_entry  [Dependent Conditional, foundations.ML / entries.ML (3.24 DefDependentConditional)]",
         "1. Type family T\226\130\145 : Bool \226\134\146 Type; 2. Condition b : Bool; 3. True branch t\226\130\129 : \226\159\166T\226\130\145(\226\138\164)\226\159\167; 4. False branch t\226\130\130 : \226\159\166T\226\130\145(\226\138\165)\226\159\167",
         "No \226\128\148 Dependent Conditional Functional Symbol",
         ["DefDependentConditional"])
    | "let-binder.html" =>
        ("ELet of (UCol * UCol * 'a * 'b LBound_id)  [in datatype EXP, typetheory.ML:804]",
         "1. Bound variable v : Variable; 2. Substituend term t : A.Expression; 3. Body expression \240\157\155\151 : B.Expression",
         "YES \226\128\148 Explicit Substitution Binder (let v = t in \240\157\155\151, Syntactic Signature: Variable \195\151 A.Expression \195\151 B.Expression \226\134\146 B.Expression)",
         ["DefMetaInstantiation"])
    | "in-let-kw.html" =>
        ("ELet of (UCol * UCol * 'a * 'b LBound_id)  [in datatype EXP, typetheory.ML:804]",
         "Delimiter separating binding v = t from body \240\157\155\151 in let v = t in \240\157\155\151",
         "YES \226\128\148 Part of Explicit Substitution Binder (ELet)",
         ["DefMetaInstantiation"])
    | "enc.html" =>
        ("Stage 1a: CpEnc :: Class_p  |  Stage 1b: CHEnc :: Class.Expre  |  Stage 1c: CEnc / CEnc_LargeObj_Class_Expression :: Large.Obj.Expression ==> Class.Expression  [typetheory.ML:574]",
         "1. Syntactic sort A.Expression; 2. Syntactic term u : A.Expression",
         "No \226\128\148 Primitive Metatheoretic Functional Symbol (Goedel-Dunaev Encoding, Syntactic Signature: A.Expression \226\134\146 Class.Expression)",
         ["DefClassConditional", "DefMetaGeneralisation"])
    | "hygiene-ffi-fv.html" =>
        ("HC (CpFV of (UCol * 'a)), HC (CpCtxFV of 'Ctx_EXP), HP (TpIFV ...), HP (TpFFI ...)  [typetheory.ML:575-576, 683, 760-772]",
         "FV: 1. Expression e : A.Expression; IFV: 1. Variable v, 2. Expression e; FFI: 1. Term t : X.Expression, 2. Variable x : Variable, 3. Formula \240\157\155\151 : Fm",
         "No \226\128\148 Primitive Syntactic Hygiene Functional & Predicate Symbols",
         ["RulForallInstantiation", "RulForallAbstraction", "DefClassConditional"])
    | "fv-op.html" =>
        ("HC (CpFV of 'Large_Obj_Term_EXPRESSION), HC (CpCtxFV of 'Ctx_EXPRESSION)  [in datatype Class_p, typetheory.ML:599-600]",
         "1. Syntactic expression e : A.Expression (Fm, Ctx, or ClassTerm)",
         "No \226\128\148 Type-Qualified Metatheoretic Functional Symbol (Fm.FV, Ctx.FV, ClassTerm.FV, Syntactic Signature: A.Expression \226\134\146 Class.Expression)",
         ["DefClassConditional", "DefMetaGeneralisation"])
    | "ifv-pred.html" =>
        ("Stage 1a: TpIFV of ('Variable_EXPRESSION * 'TERM) :: Truth_p  |  Stage 1b: HPIFV :: Truth.Expre  |  Stage 1c: FIFV :: Variable.Expression * Large.Term.Expression ==> Fm  [typetheory.ML:806, 02_globvars.ML:371]",
         "1. Target variable v : Variable.Expression; 2. Syntactic expression e : Large.Term.Expression (Fm, Ctx, or ClassTerm)",
         "No \226\128\148 2-ary Type-Qualified Metatheoretic Free-Variable Predicate Symbol (Not a Binder)",
         ["DefClassConditional", "DefMetaGeneralisation"])
    | "ffi-pred.html" =>
        ("Stage 1a: TpFFI of ('TERM * 'TERM * 'Variable_EXPRESSION) :: Truth_p  |  Stage 1b: HPFFI :: Truth.Expre  |  Stage 1c: FFFI (\240\157\155\151, t, x) / FFFI_Term_Variable_Term_Truth_Expression (t, x, \240\157\155\151) :: Fm  [typetheory.ML:798, 02_globvars.ML:278,370,414]",
         "In SML AST TpFFI(\240\157\155\151, t, x): 1. Target expression \240\157\155\151 : Large.Term.Expression (where_in); 2. Replacement term t : Large.Term.Expression (with_what); 3. Target variable x : Variable.Expression (instead_of). Displayed by dStr (03_printers.ML:2606) in 3-argument surface order Fm.FFI((t:X.Expression), x, \240\157\155\151).",
         "No \226\128\148 3-ary Type-Qualified Metatheoretic Capture-Avoidance Predicate Symbol (Not a Binder)",
         ["RulForallInstantiation", "RulExistsInstantiation", "AxmMetaClassComprehension"])
    | "nfv-pred.html" =>
        ("NFV of (Huge.Col.Expression * Variable.Expression * Truth.Expression.Expression) :: SideCond  [08_tactics.ML:841]",
         "1. Sort X : Type; 2. Variable x : Variable; 3. Formula \240\157\155\131 : Fm",
         "No \226\128\148 3-ary Metatheoretic Hygiene Predicate Symbol (Not a Binder)",
         ["RulForallAbstraction", "RulExistsAbstraction"])
    | "turnstile-derivability.html" =>
        ("HP (TpHolds of ('Theory_EXP * 'Ctx_EXP * 'Truth_Expression_EXP))  [in datatype Truth_p, typetheory.ML:682]",
         "1. Formal theory \240\157\146\178 : Theory; 2. Hypothesis context \206\147 : Ctx; 3. Formula \240\157\155\151 : Fm",
         "No \226\128\148 Ternary Metatheoretic Derivability Predicate Symbol (\240\157\146\178, \206\147 \226\138\162 \240\157\155\151, Syntactic Signature: Theory \195\151 Ctx \195\151 Fm \226\134\146 Fm)",
         ["AxmSoundnessOfFullTheory", "DefMetaInstantiation", "DefMetaGeneralisation", "DefMetaConecessitation"])
    | "limit-ord-pred.html" =>
        ("HP (TpSymbol (\"LimitOrd\", false, [EInject (HLO (VClass A))]))  [def_limit_ord_cert in universe_definitions.ML]",
         "1. Class term A : Class.Expression",
         "No \226\128\148 Defined Unary Prefix Predicate Symbol (Nonzero Limit Ordinal, Syntactic Signature: Class.Expression \226\134\146 Fm)",
         ["DefLimitOrdinal"])
    | "indexed-union-closed-pred.html" =>
        ("HP (TpSymbol (\"IndexedUnionClosed\", false, [EInject (HLO (VClass U))]))  [def_indexed_union_closed_cert in universe_definitions.ML]",
         "1. Class term U : Class.Expression",
         "No \226\128\148 Defined Unary Prefix Predicate Symbol (Indexed-Union Closure, Syntactic Signature: Class.Expression \226\134\146 Fm)",
         ["DefIndexedUnionClosed"])
    | "v-stage-laws-pred.html" =>
        ("HP (TpSymbol (\"VStageLaws\", false, [EInject (HLO (VClass V))]))  [def_v_stage_laws_cert in universe_definitions.ML]",
         "1. Class graph term V : Class.Expression",
         "No \226\128\148 Defined Unary Prefix Predicate Symbol (Von Neumann Cumulative Stage Laws, Syntactic Signature: Class.Expression \226\134\146 Fm)",
         ["DefVonNeumannStageLaws"])
    | "v-stage-graph-const.html" =>
        ("HC (CpSymbol (\"VStageGraph\", false, []))  [def_v_stage_graph_cert in universe_definitions.ML]",
         "0-ary constant (no arguments)",
         "No \226\128\148 Defined 0-ary Functional Symbol (Canonical Von Neumann Hierarchy Graph, Syntactic Signature: Class.Expression)",
         ["DefVonNeumannStageGraph"])
    | "set-rank-laws-pred.html" =>
        ("HP (TpSymbol (\"SetRankLaws\", false, [EInject (HLO (VClass R)), EInject (HLO (VClass V))]))  [def_rank_laws_cert in universe_definitions.ML]",
         "1. Rank graph term R : Class.Expression; 2. Hierarchy graph term V : Class.Expression",
         "No \226\128\148 Defined Binary Prefix Predicate Symbol (Mirimanoff-Von Neumann Set Rank Laws, Syntactic Signature: Class.Expression \195\151 Class.Expression \226\134\146 Fm)",
         ["DefSetRankLaws"])
    | "set-rank-graph-const.html" =>
        ("HC (CpSymbol (\"SetRankGraph\", false, []))  [def_rank_graph_cert in universe_definitions.ML]",
         "0-ary constant (no arguments)",
         "No \226\128\148 Defined 0-ary Functional Symbol (Canonical Set Rank Graph, Syntactic Signature: Class.Expression)",
         ["DefSetRankGraph"])
    | "restrict-op.html" =>
        ("HC (CpSymbol (\"Restrict\", false, [EInject (HLO (VClass F)), EInject (HLO (VClass A))]))  [def_domain_restriction_cert in universe_definitions.ML]",
         "1. Class relation/function term F : Class.Expression; 2. Domain class term A : Class.Expression",
         "No \226\128\148 Defined Binary Prefix Functional Symbol (Domain Restriction Restrict(F, A), Syntactic Signature: Class.Expression \195\151 Class.Expression \226\134\146 Class.Expression)",
         ["DefDomainRestriction"])
    | "transfinite-approx-pred.html" =>
        ("HP (TpSymbol (\"TransfiniteApprox\", false, [EInject (HLO (VClass G)), EInject (HLO (VClass g))]))  [def_transfinite_approx_cert in universe_definitions.ML]",
         "1. Generator class-function term G : Class.Expression; 2. Set-sized ordinal approximation term g : Class.Expression",
         "No \226\128\148 Defined Binary Prefix Predicate Symbol (Transfinite Recursion Approximation, Syntactic Signature: Class.Expression \195\151 Class.Expression \226\134\146 Fm)",
         ["DefTransfiniteApproximation"])
    | "transfinite-rec-op.html" =>
        ("HC (CpSymbol (\"TransfiniteRec\", false, [EInject (HLO (VClass G))]))  [def_transfinite_rec_graph_cert in universe_definitions.ML]",
         "1. Generator class-function term G : Class.Expression",
         "No \226\128\148 Defined Unary Prefix Functional Symbol (Transfinite Recursion Class-Function Graph, Syntactic Signature: Class.Expression \226\134\146 Class.Expression)",
         ["DefTransfiniteRecursionGraph"])
    | "von-neumann-step-g-op.html" =>
        ("HC (CpSymbol (\"VonNeumannStepG\", false, [EInject (HLO (VClass f))]))  [def_von_neumann_step_g_cert in universe_definitions.ML]",
         "1. Set-sized ordinal approximation function term f : Class.Expression",
         "No \226\128\148 Defined Unary Prefix Functional Symbol (Von Neumann Hierarchy Step Generator, Syntactic Signature: Class.Expression \226\134\146 Class.Expression)",
         ["DefVonNeumannStepGenerator"])
    | "subst-var-op.html" =>
        ("HC (CpSymbol (\"SubstVar\", false, [EInject (HLO (VClass t)), EInject (HLO (VClass x)), EInject (HLO (VClass v))]))  [def_reduced_var_subst_cert in universe_definitions.ML]",
         "1. Replacement class term t : Class.Expression; 2. Target variable class x : Class.Expression; 3. Subject variable class v : Class.Expression",
         "No \226\128\148 Defined Ternary Prefix Functional Symbol (Reduced Object-Level Variable Substitution, Syntactic Signature: Class.Expression \195\151 Class.Expression \195\151 Class.Expression \226\134\146 Class.Expression)",
         ["DefReducedVarSubst"])
    | "quotation.html" =>
        ("EQuote / Explicit Syntax Quotation \226\128\185e\226\128\186  [in datatype EXP, typetheory.ML]",
         "1. Object-level expression e : A (reified to its syntactic AST object \226\128\185e\226\128\186 : A.Expression)",
         "No \226\128\148 Reflection / Quotation Operator (Syntactic Signature: A \226\134\146 A.Expression)",
         ["DefMetaConecessitation"])
    | "antiquotation.html" =>
        ("EAnti / EEval: Antiquotation \226\159\166u\226\159\167  [in datatype expression, typetheory.ML]",
         "1. Metalevel syntactic expression u : A.Expression spliced into a quotation \226\128\185...\226\128\186 or evaluated",
         "No \226\128\148 Reflection / Antiquotation Splicing Operator (Syntactic Signature: A.Expression \226\134\146 A)",
         ["DefMetaInstantiation"])
    | "binder-brackets.html" =>
        ("EEval / Semantic Valuation Brackets \226\159\166u\226\159\167  [in datatype EXP, typetheory.ML:805]",
         "1. Syntactic expression u : A.Expression evaluated into semantic domain A",
         "No \226\128\148 Semantic Valuation / Scope Delimiter (Syntactic Signature: A.Expression \226\134\146 A)",
         ["AxmSoundnessOfFullTheory"])
    | "metalevel-brackets.html" =>
        ("LBound_id / Binder-Variable Splice Braces \226\166\131v\226\166\132  [in typetheory.ML]",
         "1. Syntactic variable identifier v : Variable spliced into a binding occurrence",
         "No \226\128\148 Metalevel Binder-Variable Splice Delimiter (Syntactic Signature: Variable \226\134\146 BinderSite)",
         ["DefMetaInstantiation"])
    | "dec.html" =>
        ("Dec_A : Class \226\134\146 A.Expression  [Partial Left-Inverse of CpEnc, 130_classes_as_types.tex]",
         "1. Class code c : Class.Expression (valid on c \226\136\136 Code_A \226\138\134 V)",
         "No \226\128\148 Metatheoretic Syntactic Decoding Functional Symbol (Syntactic Signature: Class.Expression \226\134\146 A.Expression)",
         ["DefMetaGeneralisation"])
    | "code.html" =>
        ("HC (CpEnc of (UCol * 'a))  [Postfix Superscript \225\182\156\225\181\146\225\181\136\225\181\137 for Enc, typetheory.ML:574]",
         "1. Formula or statement S : Fm / Stmt",
         "No \226\128\148 Postfix Syntactic Coding Functional Symbol (Syntactic Signature: Fm \226\134\146 Class.Expression)",
         ["AxmSoundnessOfFullTheory"])
    | "emb.html" =>
        ("Emb : Class \226\134\146 Class.Expression  [Structure-Preserving Subsort / Deep-to-Shallow Embedding]",
         "1. Semantic parameter or lower-sort term X : Class",
         "No \226\128\148 Metatheoretic Embedding Functional Symbol (Syntactic Signature: Class \226\134\146 Class.Expression)",
         ["DefMetaInstantiation"])
    | "mu-interpretation.html" =>
        ("\206\188_A : A.Expression \226\134\146 Class.Expression  [Type-Indexed Expression Translation, 4.02 DefMetaGeneralisation]",
         "1. Sort A : Type; 2. Syntactic expression e : A.Expression",
         "No \226\128\148 Type-Indexed Expression Translation & Semantic Valuation Functional Symbol",
         ["DefMetaGeneralisation"])
    | "eval.html" =>
        ("EEval of (UCol * 'a)  [in datatype EXP, typetheory.ML:805]",
         "1. Target sort A : UCol; 2. Syntactic expression u : A.Expression",
         "No \226\128\148 Primitive Semantic Evaluation Operator (Syntactic Signature: A.Expression \226\134\146 A)",
         ["AxmSoundnessOfFullTheory", "AxmSemanticCompletenessOfFullTheory"])
    | "class-type.html" =>
        ("OpConstructor UClass (TClass = hugf UClass)  [in datatype UCol, typetheory.ML]",
         "Default 0-ary object sort / constant-true conglomerate predicate \206\187(C:Class). \226\138\164",
         "No \226\128\148 Primitive Default Object Type / Conglomerate Sort (Class : Type)",
         ["RulClassComprehension", "DefIsSet"])
    | "typing-colon.html" =>
        ("Typing Judgment (x : A) and Stored-Type AST Annotation [x @ A]  [typetheory.ML]",
         "1. Term or variable x; 2. Conglomerate type or syntactic sort A : Type",
         "No \226\128\148 Primitive Kernel Typing Judgment Separator (never confused with membership \226\136\136)",
         ["RulForallInstantiation"])
    | "type-sort.html" =>
        ("OpConstructor UType (TType = hugf UType)  [in datatype UCol, typetheory.ML]",
         "0-ary super-sort of conglomerate types (predicates on Class)",
         "No \226\128\148 Primitive Universe of Conglomerate Types (Type)",
         ["DefSimpleConditional", "DefDependentConditional"])
    | "prop-bool.html" =>
        ("OpConstructor UTruth (TTruth = Bool) / TProp in MKTD2-system  [typetheory.ML / dependent_syntax.ML]",
         "0-ary two-element semantic truth-value type Bool (and Curry-Howard universe Prop in MKTD2-system)",
         "No \226\128\148 Foundational Truth-Value & Propositions-as-Types Sort",
         ["DefSimpleConditional", "DefDependentConditional"])
    | "bool-sort.html" =>
        ("OpConstructor UTruth (TTruth = Bool)  [in datatype UCol, typetheory.ML]",
         "0-ary two-element semantic truth-value conglomerate Bool = {\226\138\164, \226\138\165}",
         "No \226\128\148 Semantic Truth-Value Type (distinct from syntactic formula sort Fm = Bool.Expression)",
         ["DefSimpleConditional", "DefDependentConditional"])
    | "prop-sort.html" =>
        ("TProp  [in datatype Term, dependent_syntax.ML (MKTD2-system)]",
         "0-ary propositions-as-types universe Prop in MKTD2-system",
         "No \226\128\148 Constructive Propositions-as-Types Sort (MKTD2-system)",
         ["AxmPropWeakening", "AxmPropFrege", "RulModusPonens"])
    | "bool-true.html" =>
        ("HP TpTop : Bool / true : Bool  [in datatype Truth_p, typetheory.ML:649]",
         "0-ary canonical true value of Bool",
         "No \226\128\148 0-ary Boolean Truth Constant (true : Bool)",
         ["DefSimpleConditional"])
    | "bool-false.html" =>
        ("HP TpBot : Bool / false : Bool  [in datatype Truth_p, typetheory.ML:648]",
         "0-ary canonical false value of Bool",
         "No \226\128\148 0-ary Boolean Falsity Constant (false : Bool)",
         ["DefSimpleConditional"])
    | "fm-sort.html" =>
        ("UExpression TTruth (Fm \226\137\161 Bool.Expression)  [in datatype UCol, typetheory.ML]",
         "0-ary syntactic sort of object-language formula ASTs",
         "No \226\128\148 Syntactic Formula Sort (Fm = Bool.Expression)",
         ["AxmPropWeakening", "RulClassComprehension"])
    | "stmt-sort.html" =>
        ("OpConstructor UStmt (TStmt)  [in datatype Stmt_p, typetheory.ML]",
         "Sequent judgment sort pairing context \206\147 : Ctx and formula \240\157\155\151 : Fm",
         "No \226\128\148 Syntactic Sequent Judgment Sort (Stmt)",
         ["AxmSoundnessOfFullTheory"])
    | "ctx-sort.html" =>
        ("OpConstructor UCtx (TCtx)  [in datatype Ctx_p, typetheory.ML]",
         "Syntactic sort of finite hypothesis contexts \206\147 : Ctx",
         "No \226\128\148 Syntactic Hypothesis Context Sort (Ctx)",
         ["DefMetaGeneralisation"])
    | "theory-sort.html" =>
        ("OpConstructor UTheory (TTheory)  [in datatype Theory_p, typetheory.ML]",
         "Syntactic sort of formal axiomatic theories (\240\157\146\175, \226\132\177, \226\132\176, \240\157\146\178 : Theory)",
         "No \226\128\148 Syntactic Formal Theory Sort (Theory)",
         ["AxmSoundnessOfFullTheory", "AxmSemanticCompletenessOfFullTheory"])
    | "prf-sort.html" =>
        ("datatype Prf_p  [Explicit Kernel Derivation Tree Sort, typetheory.ML / 05_rules.ML]",
         "Explicit kernel derivation tree / proof certificate p : Prf",
         "No \226\128\148 Syntactic Proof Certificate Sort (Prf)",
         ["RulModusPonens"])
    | "variable-expression.html" =>
        ("OpConstructor UVariable (Variable) & UExpression (A.Expression)  [typetheory.ML]",
         "Syntactic variable identifier sort Variable and parameterized AST expression sort A.Expression",
         "No \226\128\148 Metatheoretic Syntactic Variable & Expression Sorts",
         ["DefMetaInstantiation"])
    | "variable-sort.html" =>
        ("OpConstructor UVariable (TVariable)  [in datatype UCol, typetheory.ML]",
         "Syntactic sort Variable of variable identifiers (distinct from semantic Class)",
         "No \226\128\148 Syntactic Variable Identifier Sort (Variable)",
         ["DefMetaInstantiation"])
    | "expression-sort.html" =>
        ("UExpression of UCol (addexpr A = A.Expression)  [in datatype UCol, typetheory.ML]",
         "1. Base sort A : UCol mapped to its syntactic AST sort A.Expression",
         "No \226\128\148 Unary Postfix Sort Constructor (.Expression : Sort \226\134\146 Sort)",
         ["DefMetaInstantiation"])
    | "name-sort.html" =>
        ("TName / IName_Expre  [Syntactic Variable-Name Sort, typetheory.ML]",
         "Raw variable-name token lifted into Variable",
         "No \226\128\148 Syntactic Variable-Name Sort (Name)",
         ["RulClassComprehension"])
    | "lcewip-sort.html" =>
        ("OpConstructor UTerm (TTerm / Term.Expression)  [in datatype UCol, typetheory.ML]",
         "Polymorphic term sort Term and its syntactic expression sort Term.Expression",
         "No \226\128\148 Polymorphic Metatheoretic Term Sort (Term / Term.Expression)",
         ["RulForallInstantiation"])
    | "substitution-let.html" =>
        ("ELet of (UCol * UCol * 'a * 'b LBound_id)  [in datatype EXP, typetheory.ML:804]",
         "1. Bound variable x : Variable; 2. Replacement term t : A.Expression; 3. Body \240\157\155\151 : B.Expression",
         "YES \226\128\148 Explicit Capture-Avoiding Substitution Binder (Syntactic Signature: Variable \195\151 A.Expression \195\151 B.Expression \226\134\146 B.Expression)",
         ["DefMetaInstantiation"])
    | "binders.html" =>
        ("LBound_id (LVariable_id v, body)  [Unified Kernel Binder Abstraction Node, typetheory.ML]",
         "1. Bound variable v : Variable (default sort Class); 2. Body expression or formula",
         "YES \226\128\148 Unified Variable-Binding Operator Family (\226\136\128, \226\136\131, \226\136\131!, !, \206\186/{x|\240\157\155\151}, \206\185, \207\132, \206\181, \206\187, \206\160, \206\163, let..in)",
         ["RulClassComprehension", "RulForallInstantiation", "RulForallAbstraction", "RulExistsInstantiation", "RulExistsAbstraction"])
    | "formula-metavariables.html" =>
        ("TyVariable (name, TTruth_Expression)  [Formula Metavariables \240\157\155\130, \240\157\155\131, \240\157\155\132, \240\157\155\151, \240\157\155\153, \240\157\155\152 : Fm, typetheory.ML]",
         "Schematic formula variable ranging over syntactic sort Fm (= Bool.Expression)",
         "No \226\128\148 Syntactic Formula Metavariable (Sort: Fm)",
         ["AxmPropWeakening"])
    | "variables.html" =>
        ("VClass / TyVariable (name, sort)  [Typed Object & Metatheoretic Variables, typetheory.ML]",
         "1. Variable identifier name : string; 2. Declared sort : UCol (default Class)",
         "May occur as Binder (at binding site), Bound (in scope), or Free (unbound); note that a Class itself is never free or bound",
         ["DefIsSet"])
    | "parentheses.html" =>
        ("Syntactic Grouping, Operator Application f(x), and Dunaev Ordered Pair (A, B) Delimiters",
         "Encloses subformulas, operator argument lists, or ordered pair components (CpOPair)",
         "No \226\128\148 Structural Grouping & Application Delimiter (and Binary Mixfix Pair Token in (A, B))",
         ["DefDunaevOrderedPair"])
    | "stored-type-brackets.html" =>
        ("TyVariable (name, sort)  [Scheme of Types Stored-Type Brackets [v @ Type], 03_printers.ML]",
         "1. Variable or subterm v; 2. Stored kernel sort Type",
         "No \226\128\148 Scheme of Types AST Sort-Annotation Delimiter ([v @ Type])",
         ["AxmPropWeakening"])
    | "square-brackets.html" =>
        ("XCtx [...] / Substitution [t/x] / Class List [A, B]  [typetheory.ML / 03_printers.ML]",
         "Encloses sequent hypothesis lists, class lists, or schematic substitution [t/x]",
         "No \226\128\148 Structural List, Context & Substitution Delimiter ([ ... ])",
         ["DefClassLists"])
    | "delimiters-brackets.html" =>
        ("Disambiguated Kernel Bracket & Punctuation Architecture  [html_common.ML / html_generator.ML]",
         "Contextually disambiguates ( ), [ ], { }, |, \226\128\185 \226\128\186, \226\159\168 \226\159\169, \226\159\166 \226\159\167, \226\166\131 \226\166\132, ',', '.', and '/'",
         "Comprehension braces {x | \240\157\155\151} are part of the \206\186-binder; other delimiters are structural or mixfix tokens",
         ["RulClassComprehension"])
    | "empty-list-const.html" =>
        ("XCtx [] : Ctx  [Empty Sequent Context in Ctx_p, typetheory.ML]",
         "0-ary constant denoting the empty hypothesis context [] : Ctx (or empty class list)",
         "No \226\128\148 0-ary Context / List Constant (Syntactic Signature: Ctx)",
         ["DefClassLists"])
    | "comma-delim.html" =>
        ("Tuple, Sequent & Multi-Argument Separator Token ','  [03_printers.ML]",
         "Separates arguments in F(x, y), pair components in (A, B), and sequent components in (\240\157\146\178, \206\147 \226\138\162 \240\157\155\151)",
         "No \226\128\148 Structural Separator Token",
         ["DefDunaevOrderedPair"])
    | "dot-delim.html" =>
        ("Binder Matrix Separator '.' and Sort Qualification Dot 'A.Expression'  [03_printers.ML]",
         "Separates bound variable from body in \206\187x. t / \206\185x. \240\157\155\151 and qualifies syntactic sorts A.Expression",
         "Part of Binder / Sort Qualification Syntax",
         ["DefMetaInstantiation"])
    | "subst-slash.html" =>
        ("Schematic Substitution Separator '/' in \240\157\155\151[t/x]  [03_printers.ML]",
         "Separates replacement term t from target variable x in substitution notation [t/x]",
         "No \226\128\148 Substitution Notation Separator",
         ["DefMetaInstantiation"])
    | "func-arrow.html" =>
        ("TArrow (A, B) / Pi (\"_\", A, B)  [in dependent_syntax.ML (MKTD2-system)]",
         "1. Domain type A : Type; 2. Codomain type B : Type",
         "No \226\128\148 Binary Function-Space Type Constructor in MKTD2-system (Syntactic Signature: Type \195\151 Type \226\134\146 Type)",
         ["DefPiPredicateModel"])
    | "type-iff.html" =>
        ("TIff (A, B) \226\137\161 TProd (TArrow (A, B), TArrow (B, A))  [in dependent_syntax.ML (MKTD2-system)]",
         "1. Left type A : Type; 2. Right type B : Type",
         "No \226\128\148 Binary Type-Equivalence Constructor in MKTD2-system (Syntactic Signature: Type \195\151 Type \226\134\146 Type)",
         ["DefIff"])
    | "prod-type.html" =>
        ("UBinaryProduct (A, B) / TProd (A, B)  [in typetheory.ML / dependent_syntax.ML (MKTD2-system)]",
         "1. Left factor type A : Type; 2. Right factor type B : Type",
         "No \226\128\148 Binary Cartesian Product Type Constructor in MKTD2-system (Syntactic Signature: Type \195\151 Type \226\134\146 Type)",
         ["DefSigmaModel"])
    | "unit-type.html" =>
        ("UUnit / Const \"True\"  [in typetheory.ML / dependent_syntax.ML (MKTD2-system)]",
         "0-ary canonical singleton/top type \240\157\159\153 in MKTD2-system",
         "No \226\128\148 0-ary Constructive Unit Type Constant (\240\157\159\153 : Type)",
         ["AxmPropVerum"])
    | "void-type.html" =>
        ("UVoid / Const \"False\"  [in typetheory.ML / dependent_syntax.ML (MKTD2-system)]",
         "0-ary uninhabited empty/bottom type \240\157\159\152 in MKTD2-system",
         "No \226\128\148 0-ary Constructive Void Type Constant (\240\157\159\152 : Type)",
         ["AxmPropExFalso"])
    | "fst-op.html" =>
        ("Fst of Term  [in datatype Term, dependent_syntax.ML (MKTD2-system)]",
         "1. Dependent pair p : \206\163(x:A), B(x)",
         "No \226\128\148 Unary First-Projection Functional Symbol (Syntactic Signature: (\206\163(x:A),B(x)).Expression \226\134\146 A.Expression)",
         ["DefSigmaModel"])
    | "snd-op.html" =>
        ("Snd of Term  [in datatype Term, dependent_syntax.ML (MKTD2-system)]",
         "1. Dependent pair p : \206\163(x:A), B(x)",
         "No \226\128\148 Unary Second-Projection Functional Symbol (Syntactic Signature: p : (\206\163(x:A),B(x)).Expression \226\134\146 B(fst(p)).Expression)",
         ["DefSigmaModel"])
    | "fresh-pred.html" =>
        ("HP (TpIFV / TpCtxIFV Negated Freshness Guard)  [in datatype Truth_p, typetheory.ML:767-772]",
         "1. Variable v : Variable; 2. Syntactic expression or context e : A.Expression",
         "No \226\128\148 Binary Metatheoretic Freshness Predicate Symbol (Syntactic Signature: Variable \195\151 A.Expression \226\134\146 Fm)",
         ["RulForallAbstraction", "RulExistsAbstraction"])
    | "model-const.html" =>
        ("Fixed Background Interpretation Model Constant  [Metatheoretic Reflection Layer]",
         "0-ary metatheoretic model constant",
         "No \226\128\148 0-ary Metatheoretic Constant",
         ["AxmSoundnessOfFullTheory"])
    | "numeral-0.html" =>
        ("HC CpEmptySet (0 \226\137\161 \226\136\133)  [in datatype Class_p, typetheory.ML:555]",
         "0-ary von Neumann ordinal numeral zero (0 = \226\136\133)",
         "No \226\128\148 0-ary Functional Symbol / Ordinal Numeral Constant (Syntactic Signature: Class.Expression)",
         ["DefEmptySet"])
    | "numeral-1.html" =>
        ("HC (CpSingleton (HC CpEmptySet)) (1 \226\137\161 {0} = {\226\136\133})  [typetheory.ML:561]",
         "0-ary von Neumann ordinal numeral one (1 = 0 \226\136\170 {0} = {\226\136\133})",
         "No \226\128\148 0-ary Functional Symbol / Ordinal Numeral Constant (Syntactic Signature: Class.Expression)",
         ["DefSingletonSet"])
    | "numeral-2.html" =>
        ("HC (CpUPair (0, 1)) (2 \226\137\161 1 \226\136\170 {1} = {0, 1})  [typetheory.ML:564]",
         "0-ary von Neumann ordinal numeral two (2 = 1 \226\136\170 {1} = {\226\136\133, {\226\136\133}})",
         "No \226\128\148 0-ary Functional Symbol / Ordinal Numeral Constant (Syntactic Signature: Class.Expression)",
         ["DefUnorderedPair"])
    | "numeral-3.html" =>
        ("3 \226\137\161 2 \226\136\170 {2} = {0, 1, 2}  [Von Neumann Ordinal Numeral Three]",
         "0-ary von Neumann ordinal numeral three (3 = 2 \226\136\170 {2})",
         "No \226\128\148 0-ary Functional Symbol / Ordinal Numeral Constant (Syntactic Signature: Class.Expression)",
         ["DefBinaryUnion"])
    | "theory-tau.html" =>
        ("IpTau (\240\157\146\175 : Theory)  [in datatype Theory_p, typetheory.ML]",
         "0-ary constant denoting the recursively enumerable (r.e.) base object theory \240\157\146\175",
         "No \226\128\148 0-ary Metatheoretic Theory Constant (Syntactic Signature: Theory.Expression)",
         ["AxmBaseSubtheoryOfFull"])
    | "theory-fau.html" =>
        ("IpFau (\226\132\177 : Theory)  [in datatype Theory_p, typetheory.ML]",
         "0-ary constant denoting the non-r.e. theory of the intended model \226\132\177",
         "No \226\128\148 0-ary Metatheoretic Theory Constant (Syntactic Signature: Theory.Expression)",
         ["AxmSoundnessOfFullTheory", "AxmSemanticCompletenessOfFullTheory", "AxmNegationCompletenessOfFullTheory"])
    | "theory-eau.html" =>
        ("IpEau (\226\132\176 : Theory)  [in datatype Theory_p, typetheory.ML]",
         "0-ary constant denoting the unspecified elementary metatheory \226\132\176 \226\136\136 {I\206\163\226\130\129, PA, \240\157\146\175, NBG, MK}",
         "No \226\128\148 0-ary Metatheoretic Theory Constant (Syntactic Signature: Theory.Expression)",
         ["ThmLoeb", "ThmSecondIncompleteness"])
    | "theory-wau.html" =>
        ("VTheory (\240\157\146\178 : Theory)  [Schematic Formal Theory Variable, typetheory.ML]",
         "Schematic variable \240\157\146\178 : Theory ranging over formal theories in metatheoretic rules",
         "No \226\128\148 Metatheoretic Theory Variable (Sort: Theory)",
         ["DefMetaInstantiation", "DefMetaGeneralisation", "DefMetaConecessitation"])
    | "tau-binder.html" =>
        ("HC (CpEps of 'Class_Truth_FUNEX)  [Bourbaki Choice Descriptor \207\132x. \240\157\155\151(x), typetheory.ML:572]",
         "1. Bound variable x : Variable (type Class); 2. Formula matrix \240\157\155\151 : Fm",
         "YES \226\128\148 Variable-Binding Choice Descriptor (Binder, Syntactic Signature: (Variable : Class) \195\151 Fm \226\134\146 Class.Expression)",
         ["AxmSizeLimitation"])
    | "definitional-eq.html" =>
        ("Metatheoretic Definitional / Syntactic Identity Symbol (M \226\137\161 N)",
         "1. Left expression or sort M; 2. Right expression or sort N",
         "No \226\128\148 Binary Metatheoretic Definitional Identity Relation",
         ["DefIff"])
    | _ =>
        ("Kernel AST Symbol / Sort Constructor in typetheory.ML (Class_p / Truth_p / EXP / UCol)",
         "Typed arguments as specified by the Syntactic & Semantic Signature field above",
         if String.isSubstring "Binder" slug orelse slug = "binders.html" then
           "YES \226\128\148 Variable-Binding Operator (Binder)"
         else
           "See Category & Syntactic/Semantic Signature above",
         []);



fun raw_formation_rule_info lookup_formation_catalog slug =
  let
    val (form_id, custom_rule) =
      case slug of
          "forall-binder.html" =>
            ("FormQuantifier", mk_form_quantifier ("A", "Type.Expression", "x", "\240\157\155\151", "Fm", "(\226\136\128(x : A)\240\157\155\151)", "Fm"))
        | "exists-binder.html" =>
            ("FormQuantifier", mk_form_quantifier ("A", "Type.Expression", "x", "\240\157\155\151", "Fm", "(\226\136\131(x : A)\240\157\155\151)", "Fm"))
        | "uniq-binder.html" =>
            ("FormQuantifier", mk_form_quantifier ("A", "Type.Expression", "v", "\240\157\155\151", "Fm", "(!(v : A)\240\157\155\151)", "Fm"))
        | "exists-uniq-binder.html" =>
            ("FormQuantifier", mk_form_quantifier ("A", "Type.Expression", "v", "\240\157\155\151", "Fm", "(\226\136\131!(v : A)\240\157\155\151)", "Fm"))
        | "binders.html" =>
            ("FormQuantifier", mk_form_quantifier ("A", "Type.Expression", "x", "\240\157\155\151", "Fm", "(\226\136\128(x : A)\240\157\155\151)", "Fm"))
        | "class-comprehension.html" =>
            ("FormClassComprehension", mk_form_class_binder ("x", "\240\157\155\151", "Fm", "{x : Class | \240\157\155\151}", "Class.Expression"))
        | "iota-binder.html" =>
            ("FormDescriptionBinder", mk_form_class_binder ("x", "\240\157\155\151", "Fm", "(\206\185(x : Class)\240\157\155\151)", "Class.Expression"))
        | "eps-binder.html" =>
            ("FormDescriptionBinder", mk_form_class_binder ("x", "\240\157\155\151", "Fm", "(\206\181(x : Class)\240\157\155\151)", "Class.Expression"))
        | "tau-binder.html" =>
            ("FormDescriptionBinder", mk_form_class_binder ("x", "\240\157\155\151", "Fm", "(\207\132(x : Class)\240\157\155\151)", "Class.Expression"))
        | "lambda-binder.html" =>
            ("FormDependentBinder", mk_form_typed_binder ("A", "Type", "x", "t", "B", "(\206\187(x : A). t)", "(\206\160(x : A), B)"))
        | "sigma-binder.html" =>
            ("FormDependentBinder", mk_form_unary (("B", "Class.Expression"), "\206\163(B)", "Class.Expression"))
        | "pi-binder.html" =>
            ("FormDependentBinder", mk_form_unary (("B", "Class.Expression"), "\206\160(B)", "Class.Expression"))
        | "let-binder.html" =>
            ("FormLetSubstitution", "(" ^ mk_j ("t", "A") ^ ", " ^ mk_hyp_j ("v", "A", "\240\157\155\151", "B") ^ sBar ^ mk_j ("(let v = t in \240\157\155\151)", "B") ^ ")")
        | "in-let-kw.html" =>
            ("FormLetSubstitution", "(" ^ mk_j ("t", "A") ^ ", " ^ mk_hyp_j ("v", "A", "\240\157\155\151", "B") ^ sBar ^ mk_j ("(let v = t in \240\157\155\151)", "B") ^ ")")
        | "substitution-let.html" =>
            ("FormLetSubstitution", "(" ^ mk_j ("t", "A") ^ ", " ^ mk_hyp_j ("v", "A", "\240\157\155\151", "B") ^ sBar ^ mk_j ("(let v = t in \240\157\155\151)", "B") ^ ")")
        | "top-const.html" =>
            ("FormNullaryFormulaConst", mk_form_nullary ("\226\138\164", "Fm"))
        | "bot-const.html" =>
            ("FormNullaryFormulaConst", mk_form_nullary ("\226\138\165", "Fm"))
        | "neg-conn.html" =>
            ("FormUnaryConnective", mk_form_unary (("\240\157\155\130", "Fm"), "(\194\172\240\157\155\130)", "Fm"))
        | "impl-conn.html" =>
            ("FormBinaryConnective", mk_form_binary (("\240\157\155\130", "Fm"), ("\240\157\155\131", "Fm"), "(\240\157\155\130 \226\128\148\226\134\146 \240\157\155\131)", "Fm"))
        | "iff-conn.html" =>
            ("FormBinaryConnective", mk_form_binary (("\240\157\155\130", "Fm"), ("\240\157\155\131", "Fm"), "(\240\157\155\130 \226\159\183 \240\157\155\131)", "Fm"))
        | "and-conn.html" =>
            ("FormBinaryConnective", mk_form_binary (("\240\157\155\130", "Fm"), ("\240\157\155\131", "Fm"), "(\240\157\155\130 \226\136\167 \240\157\155\131)", "Fm"))
        | "or-conn.html" =>
            ("FormBinaryConnective", mk_form_binary (("\240\157\155\130", "Fm"), ("\240\157\155\131", "Fm"), "(\240\157\155\130 \226\136\168 \240\157\155\131)", "Fm"))
        | "emptyset-const.html" =>
            ("FormNullaryClassConst", mk_form_nullary ("\226\136\133", "Class.Expression"))
        | "universal-class-const.html" =>
            ("FormNullaryClassConst", mk_form_nullary ("\240\157\146\177", "Class.Expression"))
        | "on-const.html" =>
            ("FormNullaryClassConst", mk_form_nullary ("On", "Class.Expression"))
        | "omega-const.html" =>
            ("FormNullaryClassConst", mk_form_nullary ("\207\137", "Class.Expression"))
        | "v-stage-graph-const.html" =>
            ("FormNullaryClassConst", mk_form_nullary ("VStageGraph", "Class.Expression"))
        | "set-rank-graph-const.html" =>
            ("FormNullaryClassConst", mk_form_nullary ("SetRankGraph", "Class.Expression"))
        | "numeral-0.html" =>
            ("FormNullaryClassConst", mk_form_nullary ("0", "Class.Expression"))
        | "numeral-1.html" =>
            ("FormNullaryClassConst", mk_form_nullary ("1", "Class.Expression"))
        | "numeral-2.html" =>
            ("FormNullaryClassConst", mk_form_nullary ("2", "Class.Expression"))
        | "numeral-3.html" =>
            ("FormNullaryClassConst", mk_form_nullary ("3", "Class.Expression"))
        | "empty-list-const.html" =>
            ("FormNullaryClassConst", mk_form_nullary ("[]", "Ctx"))
        | "power-op.html" =>
            ("FormUnaryClassOp", mk_form_unary (("K", "Class.Expression"), "\240\157\146\171(K)", "Class.Expression"))
        | "bigunion-op.html" =>
            ("FormUnaryClassOp", mk_form_unary (("X", "Class.Expression"), "(\226\139\131X)", "Class.Expression"))
        | "biginter-op.html" =>
            ("FormUnaryClassOp", mk_form_unary (("X", "Class.Expression"), "(\226\139\130X)", "Class.Expression"))
        | "dom-op.html" =>
            ("FormUnaryClassOp", mk_form_unary (("F", "Class.Expression"), "Dom(F)", "Class.Expression"))
        | "singleton-op.html" =>
            ("FormUnaryClassOp", mk_form_unary (("a", "Class.Expression"), "{a}", "Class.Expression"))
        | "card-op.html" =>
            ("FormUnaryClassOp", mk_form_unary (("K", "Class.Expression"), "|K|", "Class.Expression"))
        | "pr1-op.html" =>
            ("FormUnaryClassOp", mk_form_unary (("L", "Class.Expression"), "pr1(L)", "Class.Expression"))
        | "pr2-op.html" =>
            ("FormUnaryClassOp", mk_form_unary (("L", "Class.Expression"), "pr2(L)", "Class.Expression"))
        | "fst-op.html" =>
            ("FormUnaryClassOp", mk_form_unary (("p", "Class.Expression"), "fst(p)", "Class.Expression"))
        | "snd-op.html" =>
            ("FormUnaryClassOp", mk_form_unary (("p", "Class.Expression"), "snd(p)", "Class.Expression"))
        | "transfinite-rec-op.html" =>
            ("FormUnaryClassOp", mk_form_unary (("G", "Class.Expression"), "TransfiniteRec(G)", "Class.Expression"))
        | "von-neumann-step-g-op.html" =>
            ("FormUnaryClassOp", mk_form_unary (("f", "Class.Expression"), "VonNeumannStepG(f)", "Class.Expression"))
        | "binunion-op.html" =>
            ("FormBinaryClassOp", mk_form_binary (("A", "Class.Expression"), ("B", "Class.Expression"), "(A \226\136\170 B)", "Class.Expression"))
        | "bininter-op.html" =>
            ("FormBinaryClassOp", mk_form_binary (("A", "Class.Expression"), ("B", "Class.Expression"), "(A \226\136\169 B)", "Class.Expression"))
        | "valof-op.html" =>
            ("FormBinaryClassOp", mk_form_binary (("F", "Class.Expression"), ("x", "Class.Expression"), "F(x)", "Class.Expression"))
        | "image-op.html" =>
            ("FormBinaryClassOp", mk_form_binary (("f", "Class.Expression"), ("A", "Class.Expression"), "f[A]", "Class.Expression"))
        | "upair-op.html" =>
            ("FormBinaryClassOp", mk_form_binary (("a", "Class.Expression"), ("b", "Class.Expression"), "{a, b}", "Class.Expression"))
        | "opair-op.html" =>
            ("FormBinaryClassOp", mk_form_binary (("A", "Class.Expression"), ("B", "Class.Expression"), "(A, B)", "Class.Expression"))
        | "ordered-pair.html" =>
            ("FormBinaryClassOp", mk_form_binary (("a", "Class.Expression"), ("b", "Class.Expression"), "opairK(a, b)", "Class.Expression"))
        | "mark-op.html" =>
            ("FormBinaryClassOp", mk_form_binary (("A", "Class.Expression"), ("n", "Class.Expression"), "mark(A, n)", "Class.Expression"))
        | "restrict-op.html" =>
            ("FormBinaryClassOp", mk_form_binary (("F", "Class.Expression"), ("A", "Class.Expression"), "Restrict(F, A)", "Class.Expression"))
        | "class-if-then-else.html" =>
            ("FormTernaryClassOp", mk_form_ternary (("\240\157\155\153", "Fm"), ("A", "Class.Expression"), ("B", "Class.Expression"), "(IF \240\157\155\153 THEN A ELSE B FI)", "Class.Expression"))
        | "simple-if.html" =>
            ("FormTernaryClassOp", mk_form_quaternary ((sTe, "Type"), ("b", "Bool"), (st1, sTe), (st2, sTe), "simple_if(" ^ sTe ^ ", b, " ^ st1 ^ ", " ^ st2 ^ ")", sTe))
        | "conditionals-if-dep.html" =>
            ("FormTernaryClassOp", mk_form_quaternary ((sTe, "(Bool \226\134\146 Type)"), ("b", "Bool"), (st1, sTe ^ "(true)"), (st2, sTe ^ "(false)"), sIfDep ^ "(b, " ^ st1 ^ ", " ^ st2 ^ ")", sTe ^ "(b)"))
        | "subst-var-op.html" =>
            ("FormTernaryClassOp", mk_form_ternary (("t", "Class.Expression"), ("x", "Class.Expression"), ("v", "Class.Expression"), "SubstVar(t, x, v)", "Class.Expression"))
        | "set-pred.html" =>
            ("FormUnaryClassPred", mk_form_unary (("X", "Class.Expression"), "(X set)", "Fm"))
        | "proper-pred.html" =>
            ("FormUnaryClassPred", mk_form_unary (("K", "Class.Expression"), "(K proper)", "Fm"))
        | "trans-pred.html" =>
            ("FormUnaryClassPred", mk_form_unary (("X", "Class.Expression"), "Tr(X)", "Fm"))
        | "ord-pred.html" =>
            ("FormUnaryClassPred", mk_form_unary (("X", "Class.Expression"), "Ord(X)", "Fm"))
        | "singleton-pred.html" =>
            ("FormUnaryClassPred", mk_form_unary (("s", "Class.Expression"), "(s singleton)", "Fm"))
        | "set-valued-pred.html" =>
            ("FormUnaryClassPred", mk_form_unary (("F", "Class.Expression"), "(F set-valued)", "Fm"))
        | "concentrated-pred.html" =>
            ("FormUnaryClassPred", mk_form_unary (("F", "Class.Expression"), "(F concentrated set values)", "Fm"))
        | "flat-pred.html" =>
            ("FormUnaryClassPred", mk_form_unary (("F", "Class.Expression"), "(F flat proper values)", "Fm"))
        | "family-pred.html" =>
            ("FormUnaryClassPred", mk_form_unary (("F", "Class.Expression"), "(F family)", "Fm"))
        | "class-func-pred.html" =>
            ("FormUnaryClassPred", mk_form_unary (("F", "Class.Expression"), "(F class-function)", "Fm"))
        | "injective-pred.html" =>
            ("FormUnaryClassPred", mk_form_unary (("F", "Class.Expression"), "(F injective)", "Fm"))
        | "func-pred.html" =>
            ("FormUnaryClassPred", mk_form_unary (("f", "Class.Expression"), "(f function)", "Fm"))
        | "semi-singleton-pred.html" =>
            ("FormUnaryClassPred", mk_form_unary (("s", "Class.Expression"), "(s semi-singleton)", "Fm"))
        | "card-pred.html" =>
            ("FormUnaryClassPred", mk_form_unary (("C", "Class.Expression"), "Card(C)", "Fm"))
        | "hereditary-pred.html" =>
            ("FormUnaryClassPred", mk_form_unary (("U", "Class.Expression"), "Hereditary(U)", "Fm"))
        | "powerful-pred.html" =>
            ("FormUnaryClassPred", mk_form_unary (("U", "Class.Expression"), "Powerful(U)", "Fm"))
        | "pairful-pred.html" =>
            ("FormUnaryClassPred", mk_form_unary (("U", "Class.Expression"), "Pairful(U)", "Fm"))
        | "tight-pred.html" =>
            ("FormUnaryClassPred", mk_form_unary (("U", "Class.Expression"), "Tight(U)", "Fm"))
        | "universe-pred.html" =>
            ("FormUnaryClassPred", mk_form_unary (("U", "Class.Expression"), "(U universe)", "Fm"))
        | "nat-model-pred.html" =>
            ("FormUnaryClassPred", mk_form_unary (("M", "Class.Expression"), "NatModel(M)", "Fm"))
        | "ind-pred.html" =>
            ("FormUnaryClassPred", mk_form_unary (("X", "Class.Expression"), "Ind(X)", "Fm"))
        | "limit-ord-pred.html" =>
            ("FormUnaryClassPred", mk_form_unary (("A", "Class.Expression"), "LimitOrd(A)", "Fm"))
        | "indexed-union-closed-pred.html" =>
            ("FormUnaryClassPred", mk_form_unary (("U", "Class.Expression"), "IndexedUnionClosed(U)", "Fm"))
        | "v-stage-laws-pred.html" =>
            ("FormUnaryClassPred", mk_form_unary (("V", "Class.Expression"), "VStageLaws(V)", "Fm"))
        | "in-pred.html" =>
            ("FormBinaryClassPred", mk_form_binary (("x", "Class.Expression"), ("Y", "Class.Expression"), "(x \226\136\136 Y)", "Fm"))
        | "notin-pred.html" =>
            ("FormBinaryClassPred", mk_form_binary (("x", "Class.Expression"), ("Y", "Class.Expression"), "(x \226\136\137 Y)", "Fm"))
        | "eq-pred.html" =>
            ("FormBinaryClassPred", mk_form_binary (("X", "Class.Expression"), ("Y", "Class.Expression"), "(X = Y)", "Fm"))
        | "neq-pred.html" =>
            ("FormBinaryClassPred", mk_form_binary (("X", "Class.Expression"), ("Y", "Class.Expression"), "(X \226\137\160 Y)", "Fm"))
        | "sub-pred.html" =>
            ("FormBinaryClassPred", mk_form_binary (("X", "Class.Expression"), ("Y", "Class.Expression"), "(X \226\138\134 Y)", "Fm"))
        | "sss-pred.html" =>
            ("FormBinaryClassPred", mk_form_binary (("s", "Class.Expression"), ("B", "Class.Expression"), "(s sss B)", "Fm"))
        | "card-leq-pred.html" =>
            ("FormBinaryClassPred", mk_form_binary (("A", "Class.Expression"), ("B", "Class.Expression"), "(A \226\170\175 B)", "Fm"))
        | "card-lt-pred.html" =>
            ("FormBinaryClassPred", mk_form_binary (("A", "Class.Expression"), ("B", "Class.Expression"), "(A \226\137\186 B)", "Fm"))
        | "set-rank-laws-pred.html" =>
            ("FormBinaryClassPred", mk_form_binary (("R", "Class.Expression"), ("V", "Class.Expression"), "SetRankLaws(R, V)", "Fm"))
        | "transfinite-approx-pred.html" =>
            ("FormBinaryClassPred", mk_form_binary (("G", "Class.Expression"), ("g", "Class.Expression"), "TransfiniteApprox(G, g)", "Fm"))
        | "ffi-pred.html" =>
            ("FormMetaHygiene", mk_form_ternary (("t", "X.Expression"), ("x", "Variable"), ("\240\157\155\151", "Fm"), "Fm.FFI(t, x, \240\157\155\151)", "Fm"))
        | "ifv-pred.html" =>
            ("FormMetaHygiene", mk_form_binary (("v", "Variable"), ("\240\157\155\151", "Fm"), "Fm.IFV(v, \240\157\155\151)", "Fm"))
        | "fv-op.html" =>
            ("FormMetaHygiene", mk_form_unary (("\240\157\155\151", "Fm"), "Fm.FV(\240\157\155\151)", "Class.Expression"))
        | "nfv-pred.html" =>
            ("FormMetaHygiene", mk_form_ternary (("X", "Type.Expression"), ("x", "Variable"), ("\240\157\155\131", "Fm"), "NFV(X, x, \240\157\155\131)", "Fm"))
        | "fresh-pred.html" =>
            ("FormMetaHygiene", mk_form_binary (("x", "Variable"), ("\240\157\155\131", "Fm"), "Fresh(x, \240\157\155\131)", "Fm"))
        | "hygiene-ffi-fv.html" =>
            ("FormMetaHygiene", mk_form_ternary (("t", "X.Expression"), ("x", "Variable"), ("\240\157\155\151", "Fm"), "Fm.FFI(t, x, \240\157\155\151)", "Fm"))
        | "turnstile-derivability.html" =>
            ("FormMetaHygiene", mk_form_ternary (("\240\157\152\158", "Theory"), ("\206\147", "Ctx"), ("\240\157\155\151", "Fm"), "(\240\157\152\158, \206\147 \226\138\162 \240\157\155\151)", "Fm"))
        | "enc.html" =>
            ("FormMetaHygiene", mk_form_unary (("u", "A.Expression"), "Enc(u)", "Class.Expression"))
        | "dec.html" =>
            ("FormMetaHygiene", mk_form_unary (("c", "Class.Expression"), "Dec(c)", "A.Expression"))
        | "code.html" =>
            ("FormMetaHygiene", mk_form_unary (("\240\157\155\151", "Fm"), "Enc(\240\157\155\151)", "Class.Expression"))
        | "emb.html" =>
            ("FormMetaHygiene", mk_form_unary (("X", "Class"), "Emb(X)", "Class.Expression"))
        | "mu-interpretation.html" =>
            ("FormMetaHygiene", mk_form_binary (("A", "Type"), ("u", "A.Expression"), "\206\188_A(u)", "Class"))
        | "eval.html" =>
            ("FormMetaHygiene", mk_form_unary (("e", "Fm.Expression"), "eval(e)", "Fm"))
        | "quotation.html" =>
            ("FormMetaHygiene", mk_form_unary (("\240\157\155\151", "Fm"), "\226\128\185\240\157\155\151\226\128\186", "Fm.Expression"))
        | "antiquotation.html" =>
            ("FormMetaHygiene", mk_form_unary (("u", "A.Expression.Expression"), "\226\159\166u\226\159\167", "A.Expression"))
        | "binder-brackets.html" =>
            ("FormMetaHygiene", mk_form_unary (("\240\157\155\151", "Fm.Expression"), "\226\159\166\240\157\155\151\226\159\167", "Fm"))
        | "metalevel-brackets.html" =>
            ("FormMetaHygiene", mk_form_unary (("v", "Variable"), "\226\166\131v\226\166\132", "Variable"))
        | "func-arrow.html" =>
            ("FormTypeConstructor", mk_form_binary (("A", "Type"), ("B", "Type"), "(A \226\134\146 B)", "Type"))
        | "type-iff.html" =>
            ("FormTypeConstructor", mk_form_binary (("A", "Type"), ("B", "Type"), "(A \226\134\148 B)", "Type"))
        | "prod-type.html" =>
            ("FormTypeConstructor", mk_form_binary (("A", "Type"), ("B", "Type"), "(A \195\151 B)", "Type"))
        | "unit-type.html" =>
            ("FormTypeConstructor", mk_form_nullary ("Unit", "Type"))
        | "void-type.html" =>
            ("FormTypeConstructor", mk_form_nullary ("Void", "Type"))
        | "class-type.html" =>
            ("FormTypeConstructor", mk_form_nullary ("Class", "Type"))
        | "type-sort.html" =>
            ("FormTypeConstructor", mk_form_nullary ("Type", "Sort"))
        | "bool-sort.html" =>
            ("FormTypeConstructor", mk_form_nullary ("Bool", "Type"))
        | "prop-sort.html" =>
            ("FormTypeConstructor", mk_form_nullary ("Prop", "Type"))
        | "prop-bool.html" =>
            ("FormTypeConstructor", mk_form_nullary ("Bool", "Type"))
        | "bool-true.html" =>
            ("FormTypeConstructor", mk_form_nullary ("true", "Bool"))
        | "bool-false.html" =>
            ("FormTypeConstructor", mk_form_nullary ("false", "Bool"))
        | "fm-sort.html" =>
            ("FormTypeConstructor", mk_form_nullary ("Fm", "Sort"))
        | "stmt-sort.html" =>
            ("FormTypeConstructor", mk_form_binary (("\206\147", "Ctx"), ("\240\157\155\151", "Fm"), "(\206\147 \226\138\162 \240\157\155\151)", "Stmt"))
        | "ctx-sort.html" =>
            ("FormTypeConstructor", mk_form_unary (("\240\157\155\151", "Fm"), "[\240\157\155\151]", "Ctx"))
        | "theory-sort.html" =>
            ("FormTypeConstructor", mk_form_nullary ("Theory", "Sort"))
        | "theory-tau.html" =>
            ("FormTypeConstructor", mk_form_nullary ("\240\157\152\155", "Theory"))
        | "theory-fau.html" =>
            ("FormTypeConstructor", mk_form_nullary ("\240\157\152\141", "Theory"))
        | "theory-eau.html" =>
            ("FormTypeConstructor", mk_form_nullary ("\240\157\152\140", "Theory"))
        | "theory-wau.html" =>
            ("FormTypeConstructor", mk_form_nullary ("\240\157\152\158", "Theory"))
        | "prf-sort.html" =>
            ("FormTypeConstructor", mk_form_nullary ("Prf", "Sort"))
        | "expression-sort.html" =>
            ("FormTypeConstructor", mk_form_unary (("A", "Type"), "A.Expression", "Sort"))
        | "variable-sort.html" =>
            ("FormTypeConstructor", mk_form_nullary ("Variable", "Sort"))
        | "name-sort.html" =>
            ("FormTypeConstructor", mk_form_nullary ("Name", "Sort"))
        | _ =>
            ("FormTypeConstructor", mk_form_binary (("x", "Variable"), ("A", "Type"), "(x : A)", "Judgement"))
    val (_, form_num, form_title, _, form_desc) = lookup_formation_catalog form_id
  in
    (form_id, form_num, form_title, custom_rule, form_desc)
  end;


  fun lookup_symbol_spec (slug: string) : SymbolSpec =
    let
      val (raw_ctor, c_args, b_status, laws) = raw_kernel_metadata slug
      val (f_id, _, _, f_rule, _) = raw_formation_rule_info (fn id => (id, "", "", "", "")) slug
      val is_b = String.isPrefix "YES" b_status
      val fam =
        if String.isSubstring "Truth_p" raw_ctor orelse String.isPrefix "HP " raw_ctor then FamTruth
        else if String.isSubstring "Class_p" raw_ctor orelse String.isPrefix "HC " raw_ctor then FamClass
        else if String.isSubstring "Theory_p" raw_ctor then FamTheory
        else if String.isSubstring "Stmt_p" raw_ctor then FamStmt
        else if String.isSubstring "Ctx_p" raw_ctor then FamCtx
        else if String.isSubstring "Prf_p" raw_ctor then FamPrf
        else if f_id = "FormMetaHygiene" then FamMeta
        else FamType
      val st =
        case extract_stem "Cp" raw_ctor of
            SOME s => s
          | NONE => (case extract_stem "Tp" raw_ctor of SOME s => s | NONE => slug)
      val params =
        if is_b then [ParamBoundVar ("x", "Class", "\240\157\155\151")]
        else if c_args = "0-ary constant (no arguments)" then []
        else [ParamSubterm ("X", "Class")]
      val res_s =
        case fam of
            FamTruth => "Fm"
          | FamClass => "Class"
          | _ => "Type"
      val sem_s =
        case fam of
            FamTruth => "Bool"
          | FamClass => "Class"
          | _ => "Type"
    in
      {
        slug = slug,
        stem = st,
        family = fam,
        syntax = SynPrefixApp st,
        params = params,
        res_sort = res_s,
        sem_res_sort = sem_s,
        defining_laws = laws,
        form_id_override = SOME f_id,
        form_rule_override = SOME f_rule,
        raw_ctor_override = SOME raw_ctor,
        ctor_args_override = SOME c_args,
        binder_status_override = SOME b_status
      }
    end

  fun project_kernel_metadata (slug: string) : string * string * string * string list =
    let
      val spec = lookup_symbol_spec slug
    in
      (project_four_stage_ctors spec,
       project_ctor_args spec,
       project_binder_status spec,
       #defining_laws spec)
    end

  fun project_formation_rule_info lookup_cat (slug: string) : string * string * string * string * string =
    let
      val spec = lookup_symbol_spec slug
      val (form_id, rule_str) = project_hott_formation_rule spec
      val (_, form_num, form_title, _, form_desc) = lookup_cat form_id
    in
      (form_id, form_num, form_title, rule_str, form_desc)
    end

  fun verify_symbol_ontology_consistency (slugs: string list) : int * bool =
    let
      fun check_slug slug =
        let
          val spec = lookup_symbol_spec slug
          val ctor_s = project_four_stage_ctors spec
          val args_s = project_ctor_args spec
          val bind_s = project_binder_status spec
          val (fid, frule) = project_hott_formation_rule spec
        in
          if ctor_s = "" orelse args_s = "" orelse bind_s = "" orelse fid = "" orelse frule = "" then
            raise Fail ("SymbolOntologyRegistry: empty projection for " ^ slug)
          else if String.isSubstring "Syntactic Signature:" bind_s then
            raise Fail ("SymbolOntologyRegistry: duplicate signature in binder status for " ^ slug)
          else if not (String.isSubstring sBar frule) then
            raise Fail ("SymbolOntologyRegistry: missing Gentzen bar in formation rule for " ^ slug)
          else ()
        end
      val _ = List.app check_slug slugs
      val _ =
        if List.length derived_kernel_def_specs < 12 then
          raise Fail "SymbolOntologyRegistry: expected at least 12 derived KernelDefinitions specs"
        else ()
    in
      (List.length slugs, true)
    end

end;
