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

  val sBar = (" " ^ gBoxDrawingsLightHorizontal ^ gBoxDrawingsLightHorizontal ^ gBoxDrawingsLightHorizontal ^ " ")
  val sTurn = (" " ^ gRightTack ^ " ")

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
            "(" ^ dom ^ (" " ^ gRightwardsArrow ^ " ") ^ #sem_res_sort spec ^ ")"
      val syn_lhs =
        case #params spec of
            [] => ""
          | ps => String.concatWith (" " ^ gMultiplicationSign ^ " ") (List.map syn_dom ps) ^ (" " ^ gRightwardsArrow ^ " ")
      val sem_lhs =
        case #params spec of
            [] => ""
          | ps => String.concatWith (" " ^ gMultiplicationSign ^ " ") (List.map sem_dom ps) ^ (" " ^ gRightwardsArrow ^ " ")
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
            ("YES " ^ gEmDash ^ " Variable-Binding Operator (Binder)")
          else
            let
              val arity = List.length (#params spec)
              val kind_str =
                case #family spec of
                    FamClass => if arity = 0 then "0-ary Functional Symbol / Class Constant" else Int.toString arity ^ "-ary Class Functional Symbol"
                  | FamTruth => if arity = 0 then "0-ary Logical Formula Constant" else Int.toString arity ^ "-ary Predicate / Logical Connective Symbol"
                  | _ => Int.toString arity ^ "-ary Symbol"
            in
              ("No " ^ gEmDash ^ " ") ^ kind_str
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
          | _ =>
              (case eqParts body_fm of
                   SOME (EInject (HC (CpSymbol (s, inf, _))), _) => (s, inf)
                 | _ => (def_nm, false))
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
        ("HC (CpKappa of 'Class_Truth_FUNEX)  [in datatype Class_p, typetheory.ML]",
         ("1. Bound variable x : Variable (default type Class, never Set); 2. Formula matrix " ^ gMathBoldSmallPhi ^ " : Fm (= Bool.Expression)"),
         ("YES " ^ gEmDash ^ " Variable-Binding Class-Forming Functional Symbol (Binder, Syntactic Signature: Variable " ^ gMultiplicationSign ^ " Fm " ^ gRightwardsArrow ^ " Class.Expression). All three tokens '{', '|', and '}' in { x | " ^ gMathBoldSmallPhi ^ " } link to this single symbol page."),
         ["rul_class_comprehension"])
    | "impl-conn.html" =>
        ("HP (TpImpl of ('Truth_EXP * 'Truth_EXP))  [in datatype Truth_p, typetheory.ML]",
         ("1. Antecedent formula " ^ gMathBoldSmallAlpha ^ " : Fm; 2. Consequent formula " ^ gMathBoldSmallBeta ^ " : Fm"),
         ("No " ^ gEmDash ^ " Binary Logical Connective (Formula-Forming Symbol, Syntactic Signature: Fm " ^ gMultiplicationSign ^ " Fm " ^ gRightwardsArrow ^ " Fm)"),
         ["axm_prop_weakening", "axm_prop_frege", "rul_modus_ponens"])
    | "iff-conn.html" =>
        ("HP (TpIff of ('Truth_EXP * 'Truth_EXP))  [in datatype Truth_p, typetheory.ML]",
         ("1. Left formula " ^ gMathBoldSmallAlpha ^ " : Fm; 2. Right formula " ^ gMathBoldSmallBeta ^ " : Fm"),
         ("No " ^ gEmDash ^ " Binary Logical Connective (Logical Equivalence, Syntactic Signature: Fm " ^ gMultiplicationSign ^ " Fm " ^ gRightwardsArrow ^ " Fm)"),
         ["def_iff"])
    | "and-conn.html" =>
        ("HP (TpAnd of ('Truth_EXP * 'Truth_EXP))  [in datatype Truth_p, typetheory.ML]",
         ("1. Left conjunct " ^ gMathBoldSmallAlpha ^ " : Fm; 2. Right conjunct " ^ gMathBoldSmallBeta ^ " : Fm"),
         ("No " ^ gEmDash ^ " Binary Logical Connective (Conjunction, Syntactic Signature: Fm " ^ gMultiplicationSign ^ " Fm " ^ gRightwardsArrow ^ " Fm)"),
         ["axm_prop_conj_left", "axm_prop_conj_right", "axm_prop_conj_intro"])
    | "or-conn.html" =>
        ("HP (TpOr of ('Truth_EXP * 'Truth_EXP))  [in datatype Truth_p, typetheory.ML]",
         ("1. Left disjunct " ^ gMathBoldSmallAlpha ^ " : Fm; 2. Right disjunct " ^ gMathBoldSmallBeta ^ " : Fm"),
         ("No " ^ gEmDash ^ " Binary Logical Connective (Disjunction, Syntactic Signature: Fm " ^ gMultiplicationSign ^ " Fm " ^ gRightwardsArrow ^ " Fm)"),
         ["axm_prop_disj_left", "axm_prop_disj_right", "axm_prop_disj_elim"])
    | "neg-conn.html" =>
        ("HP (TpNeg of 'Truth_EXP)  [in datatype Truth_p, typetheory.ML]",
         ("1. Negated formula " ^ gMathBoldSmallAlpha ^ " : Fm"),
         ("No " ^ gEmDash ^ " Unary Logical Connective (Negation, Syntactic Signature: Fm " ^ gRightwardsArrow ^ " Fm)"),
         ["axm_prop_neg_elim", "axm_prop_neg_intro", "axm_prop_excluded_middle"])
    | "top-const.html" =>
        ("HP TpTop  [in datatype Truth_p, typetheory.ML]",
         "0-ary constant (no arguments)",
         ("No " ^ gEmDash ^ " 0-ary Logical Formula Constant (Verum, Syntactic Signature: Fm)"),
         ["axm_prop_verum"])
    | "bot-const.html" =>
        ("HP TpBot  [in datatype Truth_p, typetheory.ML]",
         "0-ary constant (no arguments)",
         ("No " ^ gEmDash ^ " 0-ary Logical Formula Constant (Falsum, Syntactic Signature: Fm)"),
         ["axm_prop_ex_falso"])
    | "forall-binder.html" =>
        ("HP (TpFora of (UCol * 'Truth_AFUNEX))  [in datatype Truth_p, typetheory.ML]",
         ("1. Domain conglomerate A : UCol (default Class); 2. Bound variable x : Variable; 3. Body " ^ gMathBoldSmallPhi ^ " : Fm"),
         ("YES " ^ gEmDash ^ " Universal Quantifier Binder (Syntactic Signature: (Variable : Type) " ^ gMultiplicationSign ^ " Fm " ^ gRightwardsArrow ^ " Fm; and bounded macro " ^ gForAll ^ "(x" ^ gElementOf ^ "Y)," ^ gMathBoldSmallPhi ^ ")"),
         ["rul_forall_instantiation", "rul_forall_abstraction"])
    | "exists-binder.html" =>
        ("HP (TpExis of (UCol * 'Truth_AFUNEX))  [in datatype Truth_p, typetheory.ML]",
         ("1. Domain conglomerate A : UCol (default Class); 2. Bound variable x : Variable; 3. Body " ^ gMathBoldSmallPhi ^ " : Fm"),
         ("YES " ^ gEmDash ^ " Existential Quantifier Binder (Syntactic Signature: (Variable : Type) " ^ gMultiplicationSign ^ " Fm " ^ gRightwardsArrow ^ " Fm; and bounded macro " ^ gThereExists ^ "(x" ^ gElementOf ^ "Y)," ^ gMathBoldSmallPhi ^ ")"),
         ["rul_exists_instantiation", "rul_exists_abstraction"])
    | "uniq-binder.html" =>
        ("HP (TpBinder (\"AtMostOne\", _)), binder symbol defined by def_at_most_one  [TpBinder in datatype Truth_p, typetheory.ML; 06_definitions.ML]",
         ("1. Domain conglomerate A : UCol; 2. Bound variable v : Variable; 3. Body " ^ gMathBoldSmallPhi ^ " : Fm"),
         ("YES " ^ gEmDash ^ " At-Most-One Uniqueness Binder (Syntactic Signature: (Variable : Type) " ^ gMultiplicationSign ^ " Fm " ^ gRightwardsArrow ^ " Fm)"),
         ["def_at_most_one_binder"])
    | "exists-uniq-binder.html" =>
        ("HP (TpBinder (\"ExistsUnique\", _)), binder symbol defined by def_exists_unique  [TpBinder in datatype Truth_p, typetheory.ML; 06_definitions.ML]",
         ("1. Domain conglomerate A : UCol; 2. Bound variable v : Variable; 3. Body " ^ gMathBoldSmallPhi ^ " : Fm"),
         ("YES " ^ gEmDash ^ " Unique Existence Quantifier Binder (Syntactic Signature: (Variable : Type) " ^ gMultiplicationSign ^ " Fm " ^ gRightwardsArrow ^ " Fm)"),
         ["def_exists_unique_binder"])
    | "iota-binder.html" =>
        ("HC (CpBinder (\"Description\", _)), binder symbol defined by def_description  [CpBinder in datatype Class_p, typetheory.ML; 06_definitions.ML]",
         ("1. Bound variable x : Variable (type Class); 2. Defining formula " ^ gMathBoldSmallPhi ^ " : Fm"),
         ("YES " ^ gEmDash ^ " Definite Description Term-Forming Binder (Syntactic Signature: (Variable : Class) " ^ gMultiplicationSign ^ " Fm " ^ gRightwardsArrow ^ " Class.Expression)"),
         ["rul_description_binder"])
    | "eps-binder.html" =>
        ("HC (CpEps of 'Class_Truth_FUNEX)  [in datatype Class_p, typetheory.ML]",
         ("1. Bound variable x : Variable (type Class); 2. Matrix formula " ^ gMathBoldSmallPhi ^ " : Fm"),
         ("YES " ^ gEmDash ^ " Hilbert Indefinite Choice / Tau Term-Forming Binder (Syntactic Signature: (Variable : Class) " ^ gMultiplicationSign ^ " Fm " ^ gRightwardsArrow ^ " Class.Expression)"),
         ["axm_size_limitation"])
    | "lambda-binder.html" =>
        ("MKTD2: Lam of string * Term * Term  [DependentSyntax.Term, dependent_syntax.ML]; MKTD1 has no lambda",
         "1. Domain type A : UCol; 2. Bound variable x : Variable; 3. Body term t(x)",
         ("YES " ^ gEmDash ^ " Function / Class-Family Abstraction Binder (Syntactic Signature: (Variable : A) " ^ gMultiplicationSign ^ " B.Expression " ^ gRightwardsArrow ^ " (" ^ gGreekCapPi ^ "(x:A),B(x)).Expression)"),
         ["thm_pi_predicate_model"])
    | "sigma-binder.html" =>
        ("Sigma_def_entry  [Defined Class/Type Constructor, foundations.ML / entries.ML (3.38 thm_sigma_model)]",
         "1. Set-and-class-valued family B : Family (or bound variable a : A and family B(a))",
         ("YES " ^ gEmDash ^ " Dependent Sum Binder / Conglomerate Type Constructor (Syntactic Signature: Class.Expression " ^ gRightwardsArrow ^ " Class.Expression)"),
         ["thm_sigma_model"])
    | "pi-binder.html" =>
        ("Pi_def_entry  [Defined Class/Type Constructor, foundations.ML / entries.ML (3.39 thm_pi_predicate_model)]",
         "1. Set-and-class-valued family B : Family (or bound variable a : A and family B(a))",
         ("YES " ^ gEmDash ^ " Dependent Product Binder / Conglomerate Type Constructor (Syntactic Signature: Class.Expression " ^ gRightwardsArrow ^ " Class.Expression)"),
         ["thm_pi_predicate_model"])
    | "in-pred.html" =>
        ("HP (TpIn of ('Class_EXP * 'Class_EXP))  [in datatype Truth_p, typetheory.ML]",
         "1. Element class term x : Class.Expression; 2. Container class term Y : Class.Expression",
         ("No " ^ gEmDash ^ " Primitive Binary Infix Predicate Symbol (Syntactic Signature: Class.Expression " ^ gMultiplicationSign ^ " Class.Expression " ^ gRightwardsArrow ^ " Fm)"),
         ["rul_class_comprehension", "thm_extensionality", "axm_heredity", "axm_exponent", "axm_regularity", "axm_size_limitation", "axm_omega_is_set", "axm_tarski_universes"])
    | "notin-pred.html" =>
        ("HP (TpNeg (HP (TpIn (x, Y))))  [in datatype Truth_p, typetheory.ML,659]",
         "1. Element class term x : Class.Expression; 2. Container class term Y : Class.Expression",
         ("No " ^ gEmDash ^ " Defined Binary Infix Predicate Symbol (Syntactic Signature: Class.Expression " ^ gMultiplicationSign ^ " Class.Expression " ^ gRightwardsArrow ^ " Fm)"),
         ["def_empty_set"])
    | "eq-pred.html" =>
        ("HPEq of (UCol * 'a * 'a)  [in datatype Truth_p, typetheory.ML]",
         "1. Sort A : UCol; 2. Left term X : A.Expression; 3. Right term Y : A.Expression",
         ("No " ^ gEmDash ^ " Binary Infix Identity Predicate Symbol (Syntactic Signature: A.Expression " ^ gMultiplicationSign ^ " A.Expression " ^ gRightwardsArrow ^ " Fm)"),
         ["axm_left_in_sound", "axm_right_in_sound", "thm_extensionality"])
    | "neq-pred.html" =>
        ("HP (TpNeg (HPEq (A, X, Y)))  [in datatype Truth_p, typetheory.ML,660]",
         "1. Sort A : UCol; 2. Left term X : A.Expression; 3. Right term Y : A.Expression",
         ("No " ^ gEmDash ^ " Defined Binary Infix Inequality Predicate Symbol (Syntactic Signature: A.Expression " ^ gMultiplicationSign ^ " A.Expression " ^ gRightwardsArrow ^ " Fm)"),
         ["thm_extensionality"])
    | "sub-pred.html" =>
        ("HPSub of ('Class_EXP * 'Class_EXP)  [in datatype Truth_p, typetheory.ML]",
         "1. Subclass term X : Class.Expression; 2. Superclass term Y : Class.Expression",
         ("No " ^ gEmDash ^ " Defined Binary Infix Predicate Symbol (Syntactic Signature: Class.Expression " ^ gMultiplicationSign ^ " Class.Expression " ^ gRightwardsArrow ^ " Fm)"),
         ["def_subclass"])
    | "set-pred.html" =>
        ("HP (TpSymbol (\"set\", true, [EInject (HLO (VClass U))]))  [KernelDefinitions, via GlobVar HPSet]",
         "1. Class term X : Class.Expression",
         ("No " ^ gEmDash ^ " Defined Unary Postfix Predicate Symbol (Syntactic Signature: Class.Expression " ^ gRightwardsArrow ^ " Fm)"),
         ["def_is_set"])
    | "proper-pred.html" =>
        ("HP (TpSymbol (\"proper\", true, [EInject (HLO (VClass U))]))  [KernelDefinitions, via GlobVar HPProper]",
         "1. Class term K : Class.Expression",
         ("No " ^ gEmDash ^ " Defined Unary Postfix Predicate Symbol (Syntactic Signature: Class.Expression " ^ gRightwardsArrow ^ " Fm)"),
         ["def_is_proper_class"])
    | "emptyset-const.html" =>
        ("CHEmptySet  [in datatype Class_p, typetheory.ML]",
         "0-ary constant (no arguments)",
         ("No " ^ gEmDash ^ " Defined 0-ary Functional Symbol / Class Constant (Syntactic Signature: Class.Expression)"),
         ["def_empty_set"])
    | "universal-class-const.html" =>
        ("CHSets  [in datatype Class_p, typetheory.ML]",
         "0-ary constant (no arguments)",
         ("No " ^ gEmDash ^ " Defined 0-ary Functional Symbol / Class Constant (Syntactic Signature: Class.Expression)"),
         ["def_universal_class"])
    | "power-op.html" =>
        ("CHPower of 'Class_EXP  [in datatype Class_p, typetheory.ML]",
         "1. Class term K : Class.Expression",
         ("No " ^ gEmDash ^ " Unary Prefix Functional Symbol (Syntactic Signature: Class.Expression " ^ gRightwardsArrow ^ " Class.Expression)"),
         ["def_power_class"])
    | "trans-pred.html" =>
        ("HP (TpSymbol (\"Tr\", false, [EInject (HLO (VClass U))]))  [KernelDefinitions, via GlobVar HPTrans]",
         "1. Class term X : Class.Expression",
         ("No " ^ gEmDash ^ " Defined Unary Prefix Predicate Symbol (Syntactic Signature: Class.Expression " ^ gRightwardsArrow ^ " Fm)"),
         ["def_transitive_class"])
    | "ord-pred.html" =>
        ("HP (TpSymbol (\"Ord\", false, [EInject (HLO (VClass U))]))  [KernelDefinitions, via GlobVar HPOrd]",
         "1. Class term X : Class.Expression",
         ("No " ^ gEmDash ^ " Defined Unary Prefix Predicate Symbol (Syntactic Signature: Class.Expression " ^ gRightwardsArrow ^ " Fm)"),
         ["def_ordinal_class"])
    | "on-const.html" =>
        ("CHOn  [in datatype Class_p, typetheory.ML]",
         "0-ary constant (no arguments)",
         ("No " ^ gEmDash ^ " Defined 0-ary Functional Symbol / Class Constant (Syntactic Signature: Class.Expression)"),
         ["def_class_of_ordinals"])
    | "bigunion-op.html" =>
        ("CHUnion of 'Class_EXP  [in datatype Class_p, typetheory.ML]",
         "1. Class family term X : Class.Expression",
         ("No " ^ gEmDash ^ " Unary Prefix Functional Symbol (Syntactic Signature: Class.Expression " ^ gRightwardsArrow ^ " Class.Expression)"),
         ["def_unary_union"])
    | "biginter-op.html" =>
        ("CHInter of 'Class_EXP  [in datatype Class_p, typetheory.ML]",
         "1. Class family term X : Class.Expression",
         ("No " ^ gEmDash ^ " Unary Prefix Functional Symbol (Syntactic Signature: Class.Expression " ^ gRightwardsArrow ^ " Class.Expression)"),
         ["def_unary_intersection"])
    | "binunion-op.html" =>
        ("CHBinUnion of ('Class_EXP * 'Class_EXP)  [in datatype Class_p, typetheory.ML]",
         "1. Left class term A : Class.Expression; 2. Right class term B : Class.Expression",
         ("No " ^ gEmDash ^ " Binary Infix Functional Symbol (Syntactic Signature: Class.Expression " ^ gMultiplicationSign ^ " Class.Expression " ^ gRightwardsArrow ^ " Class.Expression)"),
         ["def_binary_union"])
    | "bininter-op.html" =>
        ("CHBinInter of ('Class_EXP * 'Class_EXP)  [in datatype Class_p, typetheory.ML]",
         "1. Left class term A : Class.Expression; 2. Right class term B : Class.Expression",
         ("No " ^ gEmDash ^ " Binary Infix Functional Symbol (Syntactic Signature: Class.Expression " ^ gMultiplicationSign ^ " Class.Expression " ^ gRightwardsArrow ^ " Class.Expression)"),
         ["def_binary_intersection"])
    | "dom-op.html" =>
        ("CHDom of 'Class_EXP  [in datatype Class_p, typetheory.ML]",
         "1. Relation/family class term F : Class.Expression",
         ("No " ^ gEmDash ^ " Unary Prefix Functional Symbol (Syntactic Signature: Class.Expression " ^ gRightwardsArrow ^ " Class.Expression)"),
         ["def_big_domain"])
    | "valof-op.html" =>
        ("CHValOf of ('Class_EXP * 'Class_EXP)  [in datatype Class_p, typetheory.ML]",
         "1. Relation/function class term F : Class.Expression; 2. Argument class term x : Class.Expression",
         ("No " ^ gEmDash ^ " Binary Application Functional Symbol (Syntactic Signature: Class.Expression " ^ gMultiplicationSign ^ " Class.Expression " ^ gRightwardsArrow ^ " Class.Expression)"),
         ["def_value_at_arg"])
    | "image-op.html" =>
        ("CHImage of ('Class_EXP * 'Class_EXP)  [in datatype Class_p, typetheory.ML]",
         "1. Relation/function class term f : Class.Expression; 2. Subdomain class term A : Class.Expression",
         ("No " ^ gEmDash ^ " Binary Mixfix Functional Symbol (Syntactic Signature: Class.Expression " ^ gMultiplicationSign ^ " Class.Expression " ^ gRightwardsArrow ^ " Class.Expression)"),
         ["def_relational_image"])
    | "singleton-op.html" =>
        ("CHSingleton of 'Class_EXP  [in datatype Class_p, typetheory.ML]",
         "1. Element class term a : Class.Expression",
         ("No " ^ gEmDash ^ " Unary Mixfix Functional Symbol {a} (Syntactic Signature: Class.Expression " ^ gRightwardsArrow ^ " Class.Expression)"),
         ["def_singleton_set"])
    | "singleton-pred.html" =>
        ("HP (TpSymbol (\"singleton\", true, [EInject (HLO (VClass U))]))  [KernelDefinitions, via GlobVar HPSingleton]",
         "1. Class term s : Class.Expression",
         ("No " ^ gEmDash ^ " Unary Postfix Predicate Symbol (Syntactic Signature: Class.Expression " ^ gRightwardsArrow ^ " Fm)"),
         ["def_is_singleton"])
    | "upair-op.html" =>
        ("CHUPair of ('Class_EXP * 'Class_EXP)  [in datatype Class_p, typetheory.ML]",
         "1. First element term a : Class.Expression; 2. Second element term b : Class.Expression",
         ("No " ^ gEmDash ^ " Binary Mixfix Functional Symbol {a, b} (Syntactic Signature: Class.Expression " ^ gMultiplicationSign ^ " Class.Expression " ^ gRightwardsArrow ^ " Class.Expression)"),
         ["def_unordered_pair"])
    | "opair-op.html" =>
        ("CHOPair of ('Class_EXP * 'Class_EXP)  [in datatype Class_p, typetheory.ML]",
         "1. First component term A : Class.Expression; 2. Second component term B : Class.Expression",
         ("No " ^ gEmDash ^ " Binary Mixfix Functional Symbol (A, B) (Syntactic Signature: Class.Expression " ^ gMultiplicationSign ^ " Class.Expression " ^ gRightwardsArrow ^ " Class.Expression)"),
         ["def_dunaev_ordered_pair"])
    | "ordered-pair.html" =>
        ("opairK_def_entry  [Defined Binary Functional Symbol, entries.ML (3.52 def_kuratowski_pair)]",
         "1. First set term a : Class.Expression; 2. Second set term b : Class.Expression",
         ("No " ^ gEmDash ^ " Binary Functional Symbol opairK(a, b) (Syntactic Signature: Class.Expression " ^ gMultiplicationSign ^ " Class.Expression " ^ gRightwardsArrow ^ " Class.Expression)"),
         ["def_kuratowski_pair"])
    | "set-valued-pred.html" =>
        ("HP (TpSymbol (\"set-valued\", true, [EInject (HLO (VClass U))]))  [KernelDefinitions, via GlobVar HPSetValued]",
         "1. Relation class term F : Class.Expression",
         ("No " ^ gEmDash ^ " Unary Hyphenated Postfix Predicate Symbol (Syntactic Signature: Class.Expression " ^ gRightwardsArrow ^ " Fm)"),
         ["def_is_set_valued"])
    | "concentrated-pred.html" =>
        ("HP (TpSymbol (\"concentrated set values\", true, [EInject (HLO (VClass U))]))  [KernelDefinitions, via GlobVar HPConcentrated]",
         "1. Relation class term F : Class.Expression",
         ("No " ^ gEmDash ^ " Single Multi-Word Unary Postfix Predicate Symbol 'concentrated set values' (Syntactic Signature: Class.Expression " ^ gRightwardsArrow ^ " Fm)"),
         ["def_has_concentrated_values"])
    | "flat-pred.html" =>
        ("HP (TpSymbol (\"flat proper values\", true, [EInject (HLO (VClass U))]))  [KernelDefinitions, via GlobVar HPFlat]",
         "1. Relation class term F : Class.Expression",
         ("No " ^ gEmDash ^ " Single Multi-Word Unary Postfix Predicate Symbol 'flat proper values' (Syntactic Signature: Class.Expression " ^ gRightwardsArrow ^ " Fm)"),
         ["def_flat_values"])
    | "family-pred.html" =>
        ("HP (TpSymbol (\"family\", true, [EInject (HLO (VClass U))]))  [KernelDefinitions, via GlobVar HPFamily]",
         "1. Relation class term F : Class.Expression",
         ("No " ^ gEmDash ^ " Unary Postfix Predicate Symbol (Set-and-Class-Valued Family, Syntactic Signature: Class.Expression " ^ gRightwardsArrow ^ " Fm)"),
         ["def_family"])
    | "class-func-pred.html" =>
        ("HP (TpSymbol (\"class-function\", true, [EInject (HLO (VClass U))]))  [KernelDefinitions, via GlobVar HPClassFunc]",
         "1. Family class term F : Class.Expression",
         ("No " ^ gEmDash ^ " Unary Hyphenated Postfix Predicate Symbol (Class-Function, Syntactic Signature: Class.Expression " ^ gRightwardsArrow ^ " Fm)"),
         ["def_class_function"])
    | "injective-pred.html" =>
        ("HP (TpSymbol (\"injective\", true, [EInject (HLO (VClass U))]))  [KernelDefinitions, via GlobVar HPInjective]",
         "1. Class-function term F : Class.Expression",
         ("No " ^ gEmDash ^ " Unary Postfix Predicate Symbol (Injectivity, Syntactic Signature: Class.Expression " ^ gRightwardsArrow ^ " Fm)"),
         ["def_injective_class_function"])
    | "func-pred.html" =>
        ("HP (TpSymbol (\"function\", true, [EInject (HLO (VClass U))]))  [KernelDefinitions, via GlobVar HPFunc]",
         "1. Class-function term f : Class.Expression",
         ("No " ^ gEmDash ^ " Unary Postfix Predicate Symbol (Set-Sized Function, Syntactic Signature: Class.Expression " ^ gRightwardsArrow ^ " Fm)"),
         ["def_set_function"])
    | "semi-singleton-pred.html" =>
        ("SemiSingleton_def_entry  [Defined Unary Postfix Predicate Symbol, entries.ML (3.35 def_semi_singleton)]",
         "1. Class term s : Class.Expression",
         ("No " ^ gEmDash ^ " Unary Hyphenated Postfix Predicate Symbol (Syntactic Signature: Class.Expression " ^ gRightwardsArrow ^ " Fm)"),
         ["def_semi_singleton"])
    | "sss-pred.html" =>
        ("Sss_def_entry  [Defined Binary Infix Predicate Symbol, entries.ML (3.36 def_semi_singleton_subclass)]",
         "1. Subclass term s : Class.Expression; 2. Target class term A : Class.Expression",
         ("No " ^ gEmDash ^ " Binary Infix Predicate Symbol (Syntactic Signature: Class.Expression " ^ gMultiplicationSign ^ " Class.Expression " ^ gRightwardsArrow ^ " Fm)"),
         ["def_semi_singleton_subclass"])
    | "card-leq-pred.html" =>
        ("HPLessEq of ('Class_EXP * 'Class_EXP)  [in datatype Truth_p, typetheory.ML]",
         "1. Domain class term A : Class.Expression; 2. Codomain class term B : Class.Expression",
         ("No " ^ gEmDash ^ " Binary Infix Predicate Symbol (Cardinality Injection Preorder, Syntactic Signature: Class.Expression " ^ gMultiplicationSign ^ " Class.Expression " ^ gRightwardsArrow ^ " Fm)"),
         ["def_card_less_eq"])
    | "card-lt-pred.html" =>
        ("HPLess of ('Class_EXP * 'Class_EXP)  [in datatype Truth_p, typetheory.ML]",
         "1. Smaller class term A : Class.Expression; 2. Larger class term B : Class.Expression",
         ("No " ^ gEmDash ^ " Binary Infix Predicate Symbol (Strict Cardinality Order, Syntactic Signature: Class.Expression " ^ gMultiplicationSign ^ " Class.Expression " ^ gRightwardsArrow ^ " Fm)"),
         ["def_card_less"])
    | "card-op.html" =>
        ("CHCard of 'Class_EXP  [in datatype Class_p, typetheory.ML]",
         "1. Class term C : Class.Expression",
         ("No " ^ gEmDash ^ " Unary Mixfix Functional Symbol |C| (Syntactic Signature: Class.Expression " ^ gRightwardsArrow ^ " Class.Expression)"),
         ["def_cardinality"])
    | "card-pred.html" =>
        ("HP (TpSymbol (\"Card\", false, [EInject (HLO (VClass U))]))  [KernelDefinitions, via GlobVar HPCard]",
         "1. Class term K : Class.Expression",
         ("No " ^ gEmDash ^ " Unary Prefix Predicate Symbol (Cardinal Class, Syntactic Signature: Class.Expression " ^ gRightwardsArrow ^ " Fm)"),
         ["def_is_cardinal"])
    | "hereditary-pred.html" =>
        ("HP (TpSymbol (\"Hereditary\", false, [EInject (HLO (VClass U))]))  [KernelDefinitions, via GlobVar HPHereditary]",
         "1. Class term U : Class.Expression",
         ("No " ^ gEmDash ^ " Unary Prefix Predicate Symbol (Syntactic Signature: Class.Expression " ^ gRightwardsArrow ^ " Fm)"),
         ["def_hereditary_class"])
    | "powerful-pred.html" =>
        ("HP (TpSymbol (\"Powerful\", false, [EInject (HLO (VClass U))]))  [KernelDefinitions, via GlobVar HPPowerful]",
         "1. Class term U : Class.Expression",
         ("No " ^ gEmDash ^ " Unary Prefix Predicate Symbol (Syntactic Signature: Class.Expression " ^ gRightwardsArrow ^ " Fm)"),
         ["def_powerful_class"])
    | "pairful-pred.html" =>
        ("HP (TpSymbol (\"Pairful\", false, [EInject (HLO (VClass U))]))  [KernelDefinitions, via GlobVar HPPairful]",
         "1. Class term U : Class.Expression",
         ("No " ^ gEmDash ^ " Unary Prefix Predicate Symbol (Syntactic Signature: Class.Expression " ^ gRightwardsArrow ^ " Fm)"),
         ["def_pairful_class"])
    | "tight-pred.html" =>
        ("HP (TpSymbol (\"Tight\", false, [EInject (HLO (VClass U))]))  [def_tight_class_cert in 06_definitions.ML]",
         "1. Class term U : Class.Expression",
         ("No " ^ gEmDash ^ " Unary Prefix Predicate Symbol (Syntactic Signature: Class.Expression " ^ gRightwardsArrow ^ " Fm)"),
         ["def_tight_class"])
    | "universe-pred.html" =>
        ("HP (TpSymbol (\"universe\", true, [EInject (HLO (VClass U))]))  [KernelDefinitions, via GlobVar HPUniverse]",
         "1. Class term U : Class.Expression",
         ("No " ^ gEmDash ^ " Unary Postfix Predicate Symbol (Grothendieck-Tarski Universe, Syntactic Signature: Class.Expression " ^ gRightwardsArrow ^ " Fm)"),
         ["def_grothendieck_universe"])
    | "mark-op.html" =>
        ("Mark_def_entry  [Defined Binary Functional Symbol, entries.ML (3.51 def_class_lists & 3.76 def_dunaev_ordered_pair)]",
         "1. Class term A : Class.Expression; 2. Index ordinal term n : Class.Expression",
         ("No " ^ gEmDash ^ " Binary Functional Symbol (Dunaev Class-List Tagging, Syntactic Signature: Class.Expression " ^ gMultiplicationSign ^ " Class.Expression " ^ gRightwardsArrow ^ " Class.Expression)"),
         ["def_class_lists"])
    | "pr1-op.html" =>
        ("Pr1_def_entry  [Defined Unary Functional Symbol, entries.ML (3.51 def_class_lists & 3.77 thm_dunaev_first_projection)]",
         "1. Dunaev class-pair term L : Class.Expression",
         ("No " ^ gEmDash ^ " Unary Functional Symbol (First Class-Pair Projection, Syntactic Signature: Class.Expression " ^ gRightwardsArrow ^ " Class.Expression)"),
         ["def_class_lists"])
    | "pr2-op.html" =>
        ("Pr2_def_entry  [Defined Unary Functional Symbol, entries.ML (3.51 def_class_lists & 3.78 thm_dunaev_second_projection)]",
         "1. Dunaev class-pair term L : Class.Expression",
         ("No " ^ gEmDash ^ " Unary Functional Symbol (Second Class-Pair Projection, Syntactic Signature: Class.Expression " ^ gRightwardsArrow ^ " Class.Expression)"),
         ["def_class_lists"])
    | "nat-model-pred.html" =>
        ("HP (TpSymbol (\"NatModel\", false, [EInject (HLO (VClass M))]))  [registered via KernelDefinitions in universe_definitions.ML]",
         "1. Class term M : Class.Expression",
         ("No " ^ gEmDash ^ " Unary Prefix Predicate Symbol (Set-Theoretic Model of Natural Numbers, Syntactic Signature: Class.Expression " ^ gRightwardsArrow ^ " Fm)"),
         ["def_natural_number_models"])
    | "ind-pred.html" =>
        ("HP (TpSymbol (\"Ind\", false, [EInject (HLO (VClass U))]))  [KernelDefinitions, via GlobVar HPInd]",
         "1. Class term X : Class.Expression",
         ("No " ^ gEmDash ^ " Unary Prefix Predicate Symbol (Narrowest Peano Successor-Inductive Class, Syntactic Signature: Class.Expression " ^ gRightwardsArrow ^ " Fm)"),
         ["def_inductive_class"])
    | "omega-const.html" =>
        ("CHOmega  [in datatype Class_p, typetheory.ML]",
         "0-ary constant (no arguments)",
         ("No " ^ gEmDash ^ " 0-ary Functional Symbol / Class Constant (Smallest Successor-Inductive Ordinal " ^ gGreekSmallOmega ^ ", Syntactic Signature: Class.Expression)"),
         ["def_omega"])
    | "class-if-then-else.html" =>
        ("EIf of (Truth_Expre sion * 'a_expre sion * 'a_expre sion)  [in datatype Class_p, typetheory.ML]",
         ("1. Condition " ^ gMathBoldSmallPsi ^ " : Fm/Bool; 2. Then-class A : Class.Expression; 3. Else-class B : Class.Expression"),
         ("No " ^ gEmDash ^ " 3-ary Mixfix Functional Symbol (Syntactic Signature: Fm " ^ gMultiplicationSign ^ " Class.Expression " ^ gMultiplicationSign ^ " Class.Expression " ^ gRightwardsArrow ^ " Class.Expression; all tokens IF, THEN, ELSE, FI link here)"),
         ["def_class_conditional"])
    | "simple-if.html" =>
        ("EIf of (UCol * 'Truth_EXP * 'a * 'a)  [in datatype EXP, typetheory.ML]",
         ("1. Target type T" ^ gLatinSubscriptSmallE ^ " : Type; 2. Condition b : Bool; 3. True branch t" ^ gSubscriptOne ^ " : T" ^ gLatinSubscriptSmallE ^ "; 4. False branch t" ^ gSubscriptTwo ^ " : T" ^ gLatinSubscriptSmallE),
         ("No " ^ gEmDash ^ " 4-ary Polymorphic Functional Symbol"),
         ["thm_simple_conditional"])
    | "conditionals-if-dep.html" =>
        ("No constructor: symbol of 3.24 thm_dependent_conditional (a theorem derived from rule IfDef, #8183)",
         ("1. Type family T" ^ gLatinSubscriptSmallE ^ " : Bool " ^ gRightwardsArrow ^ " Type; 2. Condition b : Bool; 3. True branch t" ^ gSubscriptOne ^ " : " ^ gMathLeftWhiteSquareBracket ^ "T" ^ gLatinSubscriptSmallE ^ "(" ^ gDownTack ^ ")" ^ gMathRightWhiteSquareBracket ^ "; 4. False branch t" ^ gSubscriptTwo ^ " : " ^ gMathLeftWhiteSquareBracket ^ "T" ^ gLatinSubscriptSmallE ^ "(" ^ gUpTack ^ ")" ^ gMathRightWhiteSquareBracket),
         ("No " ^ gEmDash ^ " Dependent Conditional Functional Symbol"),
         ["thm_dependent_conditional"])
    | "let-binder.html" =>
        ("MKTD1: ELet of 'a_expre sion * Large_Obj_Expre sion * Variable_t  [expression layer, typetheory.ML]; MKTD2: Let of string * Term * Term * Term  [dependent_syntax.ML]",
         "1. Body e : B.Expression (x bound); 2. Value t : Class.Expression; 3. Bound variable x : Variable",
         ("YES " ^ gEmDash ^ " Explicit Let-Binder (let x = t in e; rule ZetaAx)"),
         [])
    | "enc.html" =>
        ("Stage 1a: CpEnc :: Class_p  |  Stage 1b: CHEnc :: Class.Expre  |  Stage 1c: CEnc / CEnc_LargeObj_Class_Expression :: Large.Obj.Expression ==> Class.Expression  [typetheory.ML]",
         "1. Syntactic sort A.Expression; 2. Syntactic term u : A.Expression",
         ("No " ^ gEmDash ^ " Primitive Metatheoretic Functional Symbol (Goedel-Dunaev Encoding, Syntactic Signature: A.Expression " ^ gRightwardsArrow ^ " Class.Expression)"),
         ["def_class_conditional", "axm_meta_generalisation"])
    | "fv-op.html" =>
        ("HC (CpFV of 'Large_Obj_Term_EXPRESSION), HC (CpCtxFV of 'Ctx_EXPRESSION)  [in datatype Class_p, typetheory.ML-600]",
         "1. Syntactic expression e : A.Expression (Fm, Ctx, or ClassTerm)",
         ("No " ^ gEmDash ^ " Type-Qualified Metatheoretic Functional Symbol (Fm.FV, Ctx.FV, ClassTerm.FV, Syntactic Signature: A.Expression " ^ gRightwardsArrow ^ " Class.Expression)"),
         ["def_class_conditional", "axm_meta_generalisation"])
    | "ifv-pred.html" =>
        ("Stage 1a: TpIFV of ('Variable_EXPRESSION * 'TERM) :: Truth_p  |  Stage 1b: HPIFV :: Truth.Expre  |  Stage 1c: FIFV :: Variable.Expression * Large.Term.Expression ==> Fm  [typetheory.ML, 02_globvars.ML:371]",
         "1. Target variable v : Variable.Expression; 2. Syntactic expression e : Large.Term.Expression (Fm, Ctx, or ClassTerm)",
         ("No " ^ gEmDash ^ " 2-ary Type-Qualified Metatheoretic Free-Variable Predicate Symbol (Not a Binder)"),
         ["def_class_conditional", "axm_meta_generalisation"])
    | "ffi-pred.html" =>
        (("Stage 1a: TpFFI of ('TERM * 'TERM * 'Variable_EXPRESSION) :: Truth_p  |  Stage 1b: HPFFI :: Truth.Expre  |  Stage 1c: FFFI (" ^ gMathBoldSmallPhi ^ ", t, x) / FFFI_Term_Variable_Term_Truth_Expression (t, x, " ^ gMathBoldSmallPhi ^ ") :: Fm  [typetheory.ML, 02_globvars.ML:278,370,414]"),
         ("In SML AST TpFFI(" ^ gMathBoldSmallPhi ^ ", t, x): 1. Target expression " ^ gMathBoldSmallPhi ^ " : Large.Term.Expression (where_in); 2. Replacement term t : Large.Term.Expression (with_what); 3. Target variable x : Variable.Expression (instead_of). Displayed by dStr (03_printers.ML:2606) in 3-argument surface order Fm.FFI((t:X.Expression), x, " ^ gMathBoldSmallPhi ^ ")."),
         ("No " ^ gEmDash ^ " 3-ary Type-Qualified Metatheoretic Capture-Avoidance Predicate Symbol (Not a Binder)"),
         ["rul_forall_instantiation", "rul_exists_instantiation", "axm_meta_class_comprehension"])
    | "nfv-pred.html" =>
        ("NFV of (Huge.Col.Expression * Variable.Expression * Truth.Expression.Expression) :: SideCond  [08_tactics.ML:841]",
         ("1. Sort X : Type; 2. Variable x : Variable; 3. Formula " ^ gMathBoldSmallBeta ^ " : Fm"),
         ("No " ^ gEmDash ^ " 3-ary Metatheoretic Hygiene Predicate Symbol (Not a Binder)"),
         ["rul_forall_abstraction", "rul_exists_abstraction"])
    | "turnstile-derivability.html" =>
        ("HP (TpHolds of ('Theory_EXP * 'Ctx_EXP * 'Truth_Expression_EXP))  [in datatype Truth_p, typetheory.ML]",
         ("1. Formal theory " ^ gMathScriptCapW ^ " : Theory; 2. Hypothesis context " ^ gGreekCapGamma ^ " : Ctx; 3. Formula " ^ gMathBoldSmallPhi ^ " : Fm"),
         ("No " ^ gEmDash ^ " Ternary Metatheoretic Derivability Predicate Symbol (" ^ gMathScriptCapW ^ ", " ^ gGreekCapGamma ^ " " ^ gRightTack ^ " " ^ gMathBoldSmallPhi ^ ", Syntactic Signature: Theory " ^ gMultiplicationSign ^ " Ctx " ^ gMultiplicationSign ^ " Fm " ^ gRightwardsArrow ^ " Fm)"),
         ["rul_soundness_of_full_theory", "axm_meta_instantiation", "axm_meta_generalisation", "axm_meta_conecessitation"])
    | "limit-ord-pred.html" =>
        ("HP (TpSymbol (\"LimitOrd\", false, [EInject (HLO (VClass A))]))  [def_limit_ord_cert in universe_definitions.ML]",
         "1. Class term A : Class.Expression",
         ("No " ^ gEmDash ^ " Defined Unary Prefix Predicate Symbol (Nonzero Limit Ordinal, Syntactic Signature: Class.Expression " ^ gRightwardsArrow ^ " Fm)"),
         ["def_limit_ordinal"])
    | "indexed-union-closed-pred.html" =>
        ("HP (TpSymbol (\"IndexedUnionClosed\", false, [EInject (HLO (VClass U))]))  [def_indexed_union_closed_cert in universe_definitions.ML]",
         "1. Class term U : Class.Expression",
         ("No " ^ gEmDash ^ " Defined Unary Prefix Predicate Symbol (Indexed-Union Closure, Syntactic Signature: Class.Expression " ^ gRightwardsArrow ^ " Fm)"),
         ["def_indexed_union_closed"])
    | "v-stage-laws-pred.html" =>
        ("HP (TpSymbol (\"VStageLaws\", false, [EInject (HLO (VClass V))]))  [def_v_stage_laws_cert in universe_definitions.ML]",
         "1. Class graph term V : Class.Expression",
         ("No " ^ gEmDash ^ " Defined Unary Prefix Predicate Symbol (Von Neumann Cumulative Stage Laws, Syntactic Signature: Class.Expression " ^ gRightwardsArrow ^ " Fm)"),
         ["def_von_neumann_stage_laws"])
    | "v-stage-graph-const.html" =>
        ("HC (CpSymbol (\"VStageGraph\", false, []))  [def_v_stage_graph_cert in universe_definitions.ML]",
         "0-ary constant (no arguments)",
         ("No " ^ gEmDash ^ " Defined 0-ary Functional Symbol (Canonical Von Neumann Hierarchy Graph, Syntactic Signature: Class.Expression)"),
         ["def_von_neumann_stage_graph"])
    | "set-rank-laws-pred.html" =>
        ("HP (TpSymbol (\"SetRankLaws\", false, [EInject (HLO (VClass R)), EInject (HLO (VClass V))]))  [def_rank_laws_cert in universe_definitions.ML]",
         "1. Rank graph term R : Class.Expression; 2. Hierarchy graph term V : Class.Expression",
         ("No " ^ gEmDash ^ " Defined Binary Prefix Predicate Symbol (Mirimanoff-Von Neumann Set Rank Laws, Syntactic Signature: Class.Expression " ^ gMultiplicationSign ^ " Class.Expression " ^ gRightwardsArrow ^ " Fm)"),
         ["def_set_rank_laws"])
    | "set-rank-graph-const.html" =>
        ("HC (CpSymbol (\"SetRankGraph\", false, []))  [def_rank_graph_cert in universe_definitions.ML]",
         "0-ary constant (no arguments)",
         ("No " ^ gEmDash ^ " Defined 0-ary Functional Symbol (Canonical Set Rank Graph, Syntactic Signature: Class.Expression)"),
         ["def_set_rank_graph"])
    | "restrict-op.html" =>
        ("HC (CpSymbol (\"Restrict\", false, [EInject (HLO (VClass F)), EInject (HLO (VClass A))]))  [def_domain_restriction_cert in universe_definitions.ML]",
         "1. Class relation/function term F : Class.Expression; 2. Domain class term A : Class.Expression",
         ("No " ^ gEmDash ^ " Defined Binary Prefix Functional Symbol (Domain Restriction Restrict(F, A), Syntactic Signature: Class.Expression " ^ gMultiplicationSign ^ " Class.Expression " ^ gRightwardsArrow ^ " Class.Expression)"),
         ["def_domain_restriction"])
    | "transfinite-approx-pred.html" =>
        ("HP (TpSymbol (\"TransfiniteApprox\", false, [EInject (HLO (VClass G)), EInject (HLO (VClass g))]))  [def_transfinite_approx_cert in universe_definitions.ML]",
         "1. Generator class-function term G : Class.Expression; 2. Set-sized ordinal approximation term g : Class.Expression",
         ("No " ^ gEmDash ^ " Defined Binary Prefix Predicate Symbol (Transfinite Recursion Approximation, Syntactic Signature: Class.Expression " ^ gMultiplicationSign ^ " Class.Expression " ^ gRightwardsArrow ^ " Fm)"),
         ["def_transfinite_approximation"])
    | "transfinite-rec-op.html" =>
        ("HC (CpSymbol (\"TransfiniteRec\", false, [EInject (HLO (VClass G))]))  [def_transfinite_rec_graph_cert in universe_definitions.ML]",
         "1. Generator class-function term G : Class.Expression",
         ("No " ^ gEmDash ^ " Defined Unary Prefix Functional Symbol (Transfinite Recursion Class-Function Graph, Syntactic Signature: Class.Expression " ^ gRightwardsArrow ^ " Class.Expression)"),
         ["def_transfinite_recursion_graph"])
    | "von-neumann-step-g-op.html" =>
        ("HC (CpSymbol (\"VonNeumannStepG\", false, [EInject (HLO (VClass f))]))  [def_von_neumann_step_g_cert in universe_definitions.ML]",
         "1. Set-sized ordinal approximation function term f : Class.Expression",
         ("No " ^ gEmDash ^ " Defined Unary Prefix Functional Symbol (Von Neumann Hierarchy Step Generator, Syntactic Signature: Class.Expression " ^ gRightwardsArrow ^ " Class.Expression)"),
         ["def_von_neumann_step_generator"])
    | "subst-var-op.html" =>
        ("HC (CpSymbol (\"SubstVar\", false, [EInject (HLO (VClass t)), EInject (HLO (VClass x)), EInject (HLO (VClass v))]))  [def_reduced_var_subst_cert in universe_definitions.ML]",
         "1. Replacement class term t : Class.Expression; 2. Target variable class x : Class.Expression; 3. Subject variable class v : Class.Expression",
         ("No " ^ gEmDash ^ " Defined Ternary Prefix Functional Symbol (Reduced Object-Level Variable Substitution, Syntactic Signature: Class.Expression " ^ gMultiplicationSign ^ " Class.Expression " ^ gMultiplicationSign ^ " Class.Expression " ^ gRightwardsArrow ^ " Class.Expression)"),
         ["def_reduced_var_subst"])
    | "quotation.html" =>
        (("HQuote of 'w_expression: quotation " ^ gSingleLeftPointingAngleQuotationMark ^ "e" ^ gSingleRightPointingAngleQuotationMark ^ "  [expression layer, typetheory.ML]"),
         ("1. Object-level expression e : A (reified to its syntactic AST object " ^ gSingleLeftPointingAngleQuotationMark ^ "e" ^ gSingleRightPointingAngleQuotationMark ^ " : A.Expression)"),
         ("No " ^ gEmDash ^ " Reflection / Quotation Operator (Syntactic Signature: A " ^ gRightwardsArrow ^ " A.Expression)"),
         ["axm_meta_conecessitation"])
    | "antiquotation.html" =>
        (("EAnti: Antiquotation " ^ gMathLeftWhiteSquareBracket ^ "u" ^ gMathRightWhiteSquareBracket ^ "  [in datatype expression, typetheory.ML]"),
         ("1. Metalevel syntactic expression u : A.Expression spliced into a quotation " ^ gSingleLeftPointingAngleQuotationMark ^ "..." ^ gSingleRightPointingAngleQuotationMark ^ " or evaluated"),
         ("No " ^ gEmDash ^ " Reflection / Antiquotation Splicing Operator (Syntactic Signature: A.Expression " ^ gRightwardsArrow ^ " A)"),
         ["axm_meta_instantiation"])
    | "metalevel-brackets.html" =>
        (("IVariable_t: a variable as a syntactic object " ^ gLeftWhiteCurlyBracket ^ "v" ^ gRightWhiteCurlyBracket ^ "  [in typetheory.ML]"),
         "1. Variable v : Variable",
         ("No " ^ gEmDash ^ " Variable-name brackets (Syntactic Signature: Variable " ^ gRightwardsArrow ^ " Variable)"),
         ["axm_meta_instantiation"])
    | "dec.html" =>
        (("Dec_A : Class " ^ gRightwardsArrow ^ " A.Expression  [Partial Left-Inverse of CpEnc, 130_classes_as_types.tex]"),
         ("1. Class code c : Class.Expression (valid on c " ^ gElementOf ^ " Code_A " ^ gSubsetOfOrEqualTo ^ " V)"),
         ("No " ^ gEmDash ^ " Metatheoretic Syntactic Decoding Functional Symbol (Syntactic Signature: Class.Expression " ^ gRightwardsArrow ^ " A.Expression)"),
         ["axm_meta_generalisation"])
    | "emb.html" =>
        ("LTpEmb of 'Huge_Col_EXPRESSION  [datatype LPredicate_p, typetheory.ML]",
         "1. Type expression A : Type.Expression",
         ("No " ^ gEmDash ^ " Type-to-predicate embedding (Syntactic Signature: Type.Expression " ^ gRightwardsArrow ^ " Predicate)"),
         ["axm_meta_instantiation"])
    | "mu-interpretation.html" =>
        ((gGreekSmallMu ^ "_A : A.Expression " ^ gRightwardsArrow ^ " Class.Expression  [Type-Indexed Expression Translation, 4.02 axm_meta_generalisation]"),
         "1. Sort A : Type; 2. Syntactic expression e : A.Expression",
         ("No " ^ gEmDash ^ " Type-Indexed Expression Translation & Semantic Valuation Functional Symbol"),
         ["axm_meta_generalisation"])
    | "eval.html" =>
        ("EEval of 'a_expre sion expre sion  [expression layer, typetheory.ML]",
         "1. Expression u : A.Expression.Expression",
         ("No " ^ gEmDash ^ " Evaluation (Syntactic Signature: A.Expression.Expression " ^ gRightwardsArrow ^ " A.Expression)"),
         ["rul_soundness_of_full_theory", "stm_semantic_completeness_of_full_theory"])
    | "class-type.html" =>
        ("OpConstructor UClass (TClass = hugf UClass)  [in datatype UCol, typetheory.ML]",
         ("Default 0-ary object sort / constant-true conglomerate predicate " ^ gGreekSmallLamda ^ "(C:Class). " ^ gDownTack),
         ("No " ^ gEmDash ^ " Primitive Default Object Type / Conglomerate Sort (Class : Type)"),
         ["rul_class_comprehension", "def_is_set"])
    | "typing-colon.html" =>
        ("No constructor of its own: part of the typed variable TyVariable_id (x, A) of a binder  [typetheory.ML]",
         "1. Variable name x : Variable; 2. Type expression A : Type.Expression",
         ("No " ^ gEmDash ^ " part of a binder (" ^ gForAll ^ "(x : A) " ^ gMathBoldSmallPhi ^ "), not a binder itself"),
         [])
    | "type-sort.html" =>
        ("OpConstructor UType (TType = hugf UType)  [in datatype UCol, typetheory.ML]",
         "0-ary super-sort of conglomerate types (predicates on Class)",
         ("No " ^ gEmDash ^ " Primitive Universe of Conglomerate Types (Type)"),
         ["thm_simple_conditional", "thm_dependent_conditional"])
    | "bool-sort.html" =>
        ("OpConstructor UTruth (TTruth = Bool)  [in datatype UCol, typetheory.ML]",
         ("0-ary two-element semantic truth-value conglomerate Bool = {" ^ gDownTack ^ ", " ^ gUpTack ^ "}"),
         ("No " ^ gEmDash ^ " Semantic Truth-Value Type (distinct from syntactic formula sort Fm = Bool.Expression)"),
         ["thm_simple_conditional", "thm_dependent_conditional"])
    | "prop-sort.html" =>
        ("TProp  [in datatype Term, dependent_syntax.ML (MKTD2-system)]",
         "0-ary propositions-as-types universe Prop in MKTD2-system",
         ("No " ^ gEmDash ^ " Constructive Propositions-as-Types Sort (MKTD2-system)"),
         ["axm_prop_weakening", "axm_prop_frege", "rul_modus_ponens"])
    | "bool-true.html" =>
        ("HP TpTop : Bool / true : Bool  [in datatype Truth_p, typetheory.ML]",
         "0-ary canonical true value of Bool",
         ("No " ^ gEmDash ^ " 0-ary Boolean Truth Constant (true : Bool)"),
         ["thm_simple_conditional"])
    | "bool-false.html" =>
        ("HP TpBot : Bool / false : Bool  [in datatype Truth_p, typetheory.ML]",
         "0-ary canonical false value of Bool",
         ("No " ^ gEmDash ^ " 0-ary Boolean Falsity Constant (false : Bool)"),
         ["thm_simple_conditional"])
    | "fm-sort.html" =>
        (("UExpression TTruth (Fm " ^ gIdenticalTo ^ " Bool.Expression)  [in datatype UCol, typetheory.ML]"),
         "0-ary syntactic sort of object-language formula ASTs",
         ("No " ^ gEmDash ^ " Syntactic Formula Sort (Fm = Bool.Expression)"),
         ["axm_prop_weakening", "rul_class_comprehension"])
    | "stmt-sort.html" =>
        ("OpConstructor UStmt (TStmt)  [in datatype Stmt_p, typetheory.ML]",
         ("Sequent judgment sort pairing context " ^ gGreekCapGamma ^ " : Ctx and formula " ^ gMathBoldSmallPhi ^ " : Fm"),
         ("No " ^ gEmDash ^ " Syntactic Sequent Judgment Sort (Stmt)"),
         ["rul_soundness_of_full_theory"])
    | "ctx-sort.html" =>
        ("OpConstructor UCtx (TCtx)  [in datatype Ctx_p, typetheory.ML]",
         ("Syntactic sort of finite hypothesis contexts " ^ gGreekCapGamma ^ " : Ctx"),
         ("No " ^ gEmDash ^ " Syntactic Hypothesis Context Sort (Ctx)"),
         ["axm_meta_generalisation"])
    | "theory-sort.html" =>
        ("OpConstructor UTheory (TTheory)  [in datatype Theory_p, typetheory.ML]",
         ("Syntactic sort of formal axiomatic theories (" ^ gMathScriptCapT ^ ", " ^ gScriptCapF ^ ", " ^ gScriptCapE ^ ", " ^ gMathScriptCapW ^ " : Theory)"),
         ("No " ^ gEmDash ^ " Syntactic Formal Theory Sort (Theory)"),
         ["rul_soundness_of_full_theory", "stm_semantic_completeness_of_full_theory"])
    | "prf-sort.html" =>
        ("datatype Prf_p  [Explicit Kernel Derivation Tree Sort, typetheory.ML / 05_rules.ML]",
         "Explicit kernel derivation tree / proof certificate p : Prf",
         ("No " ^ gEmDash ^ " Syntactic Proof Certificate Sort (Prf)"),
         ["rul_modus_ponens"])
    | "variable-sort.html" =>
        ("OpConstructor UVariable (TVariable)  [in datatype UCol, typetheory.ML]",
         "Syntactic sort Variable of variable identifiers (distinct from semantic Class)",
         ("No " ^ gEmDash ^ " Syntactic Variable Identifier Sort (Variable)"),
         ["axm_meta_instantiation"])
    | "expression-sort.html" =>
        ("UExpression of UCol (addexpr A = A.Expression)  [in datatype UCol, typetheory.ML]",
         "1. Base sort A : UCol mapped to its syntactic AST sort A.Expression",
         ("No " ^ gEmDash ^ " Unary Postfix Sort Constructor (.Expression : Sort " ^ gRightwardsArrow ^ " Sort)"),
         ["axm_meta_instantiation"])
    | "name-sort.html" =>
        ("TName / IName_Expre  [Syntactic Variable-Name Sort, typetheory.ML]",
         "Raw variable-name token lifted into Variable",
         ("No " ^ gEmDash ^ " Syntactic Variable-Name Sort (Name)"),
         ["rul_class_comprehension"])
    | "lcewip-sort.html" =>
        ("OpConstructor UTerm (TTerm / Term.Expression)  [in datatype UCol, typetheory.ML]",
         "Polymorphic term sort Term and its syntactic expression sort Term.Expression",
         ("No " ^ gEmDash ^ " Polymorphic Metatheoretic Term Sort (Term / Term.Expression)"),
         ["rul_forall_instantiation"])
    | "explicit-substitution.html" =>
        ("ESubst of 'a_expre sion * Large_Obj_Expre sion * Variable_t  [expression layer, typetheory.ML]",
         "1. Body e : A.Expression (x bound); 2. Replacement t : Class.Expression; 3. Variable x : Variable",
         ("YES " ^ gEmDash ^ " Explicit Substitution (e" ^ gZNotationLeftImageBracket ^ "t/x" ^ gZNotationRightImageBracket ^ "; rule SigmaAx)"),
         ["axm_meta_class_comprehension"])
    | "implicit-substitution.html" =>
        ("Not a constructor: simSubst / Truth_Expression_subst  [04_subst.ML]; LetSubst.subst_fm, LetSubst.subst_class  [types/let_subst.ML]",
         "1. Body e : A.Expression; 2. Replacement t : Class.Expression; 3. Variable x : Variable",
         ("No " ^ gEmDash ^ " Computed at once (implicit substitution e[t/x])"),
         [])
    | "where-let.html" =>
        ("Not a constructor: LetSubst.where_fm, LetSubst.where_class  [types/let_subst.ML]",
         ("1. Body " ^ gMathBoldSmallPhi ^ " : Fm; 2. Variable x : Variable; 3. Value t : Class.Expression"),
         ("No " ^ gEmDash ^ " Computed at once (implicit let, " ^ gThereExists ^ "(x:Class)((x = t) " ^ gLogicalAnd ^ " " ^ gMathBoldSmallPhi ^ "))"),
         [])
    | "binders.html" =>
        ("LBound_id (LVariable_id v, body)  [Unified Kernel Binder Abstraction Node, typetheory.ML]",
         "1. Bound variable v : Variable (default sort Class); 2. Body expression or formula",
         ("YES " ^ gEmDash ^ " Unified Variable-Binding Operator Family (" ^ gForAll ^ ", " ^ gThereExists ^ ", " ^ gThereExists ^ "!, !, " ^ gGreekSmallKappa ^ "/{x|" ^ gMathBoldSmallPhi ^ "}, " ^ gGreekSmallIota ^ ", " ^ gGreekSmallEpsilon ^ ", " ^ gGreekSmallLamda ^ ", " ^ gGreekCapPi ^ ", " ^ gGreekCapSigma ^ ", let..in)"),
         ["rul_class_comprehension", "rul_forall_instantiation", "rul_forall_abstraction", "rul_exists_instantiation", "rul_exists_abstraction"])
    | "formula-metavariables.html" =>
        (("TyVariable (name, TTruth_Expression)  [Formula Metavariables " ^ gMathBoldSmallAlpha ^ ", " ^ gMathBoldSmallBeta ^ ", " ^ gMathBoldSmallGamma ^ ", " ^ gMathBoldSmallPhi ^ ", " ^ gMathBoldSmallPsi ^ ", " ^ gMathBoldSmallChi ^ " : Fm, typetheory.ML]"),
         "Schematic formula variable ranging over syntactic sort Fm (= Bool.Expression)",
         ("No " ^ gEmDash ^ " Syntactic Formula Metavariable (Sort: Fm)"),
         ["axm_prop_weakening"])
    | "variables.html" =>
        ("VClass / TyVariable (name, sort)  [Typed Object & Metatheoretic Variables, typetheory.ML]",
         "1. Variable identifier name : string; 2. Declared sort : UCol (default Class)",
         "May occur as Binder (at binding site), Bound (in scope), or Free (unbound); note that a Class itself is never free or bound",
         ["def_is_set"])
    | "parentheses.html" =>
        ("Syntactic Grouping, Operator Application f(x), and Dunaev Ordered Pair (A, B) Delimiters",
         "Encloses subformulas, operator argument lists, or ordered pair components",
         ("No " ^ gEmDash ^ " Structural Grouping & Application Delimiter (and Binary Mixfix Pair Token in (A, B))"),
         ["def_dunaev_ordered_pair"])
    | "stored-type-brackets.html" =>
        ("TyVariable (name, sort)  [Scheme of Types Stored-Type Brackets [v @ Type], 03_printers.ML]",
         "1. Variable or subterm v; 2. Stored kernel sort Type",
         ("No " ^ gEmDash ^ " Scheme of Types AST Sort-Annotation Delimiter ([v @ Type])"),
         ["axm_prop_weakening"])
    | "square-brackets.html" =>
        ("XCtx [...] / Substitution [t/x] / Class List [A, B]  [typetheory.ML / 03_printers.ML]",
         "Encloses sequent hypothesis lists, class lists, or schematic substitution [t/x]",
         ("No " ^ gEmDash ^ " Structural List, Context & Substitution Delimiter ([ ... ])"),
         ["def_class_lists"])
    | "delimiters-brackets.html" =>
        ("Disambiguated Kernel Bracket & Punctuation Architecture  [html_common.ML / html_generator.ML]",
         ("Contextually disambiguates ( ), [ ], { }, |, " ^ gSingleLeftPointingAngleQuotationMark ^ " " ^ gSingleRightPointingAngleQuotationMark ^ ", " ^ gMathLeftAngleBracket ^ " " ^ gMathRightAngleBracket ^ ", " ^ gMathLeftWhiteSquareBracket ^ " " ^ gMathRightWhiteSquareBracket ^ ", " ^ gLeftWhiteCurlyBracket ^ " " ^ gRightWhiteCurlyBracket ^ ", ',', '.', and '/'"),
         ("Comprehension braces {x | " ^ gMathBoldSmallPhi ^ "} are part of the " ^ gGreekSmallKappa ^ "-binder; other delimiters are structural or mixfix tokens"),
         ["rul_class_comprehension"])
    | "empty-list-const.html" =>
        ("XCtx [] : Ctx  [Empty Sequent Context in Ctx_p, typetheory.ML]",
         "0-ary constant denoting the empty hypothesis context [] : Ctx (or empty class list)",
         ("No " ^ gEmDash ^ " 0-ary Context / List Constant (Syntactic Signature: Ctx)"),
         ["def_class_lists"])
    | "comma-delim.html" =>
        ("Tuple, Sequent & Multi-Argument Separator Token ','  [03_printers.ML]",
         ("Separates arguments in F(x, y), pair components in (A, B), and sequent components in (" ^ gMathScriptCapW ^ ", " ^ gGreekCapGamma ^ " " ^ gRightTack ^ " " ^ gMathBoldSmallPhi ^ ")"),
         ("No " ^ gEmDash ^ " Structural Separator Token"),
         ["def_dunaev_ordered_pair"])
    | "dot-delim.html" =>
        ("Binder Matrix Separator '.' and Sort Qualification Dot 'A.Expression'  [03_printers.ML]",
         ("Separates bound variable from body in " ^ gGreekSmallLamda ^ "x. t / " ^ gGreekSmallIota ^ "x. " ^ gMathBoldSmallPhi ^ " and qualifies syntactic sorts A.Expression"),
         "Part of Binder / Sort Qualification Syntax",
         ["axm_meta_instantiation"])
    | "subst-slash.html" =>
        (("Schematic Substitution Separator '/' in " ^ gMathBoldSmallPhi ^ "[t/x]  [03_printers.ML]"),
         "Separates replacement term t from target variable x in substitution notation [t/x]",
         ("No " ^ gEmDash ^ " Substitution Notation Separator"),
         ["axm_meta_instantiation"])
    | "func-arrow.html" =>
        ("TArrow (A, B) / Pi (\"_\", A, B)  [in dependent_syntax.ML (MKTD2-system)]",
         "1. Domain type A : Type; 2. Codomain type B : Type",
         ("No " ^ gEmDash ^ " Binary Function-Space Type Constructor in MKTD2-system (Syntactic Signature: Type " ^ gMultiplicationSign ^ " Type " ^ gRightwardsArrow ^ " Type)"),
         ["thm_pi_predicate_model"])
    | "type-iff.html" =>
        (("TIff (A, B) " ^ gIdenticalTo ^ " TProd (TArrow (A, B), TArrow (B, A))  [in dependent_syntax.ML (MKTD2-system)]"),
         "1. Left type A : Type; 2. Right type B : Type",
         ("No " ^ gEmDash ^ " Binary Type-Equivalence Constructor in MKTD2-system (Syntactic Signature: Type " ^ gMultiplicationSign ^ " Type " ^ gRightwardsArrow ^ " Type)"),
         ["def_iff"])
    | "prod-type.html" =>
        ("UBinaryProduct (A, B) / TProd (A, B)  [in typetheory.ML / dependent_syntax.ML (MKTD2-system)]",
         "1. Left factor type A : Type; 2. Right factor type B : Type",
         ("No " ^ gEmDash ^ " Binary Cartesian Product Type Constructor in MKTD2-system (Syntactic Signature: Type " ^ gMultiplicationSign ^ " Type " ^ gRightwardsArrow ^ " Type)"),
         ["thm_sigma_model"])
    | "unit-type.html" =>
        ("UUnit / Const \"True\"  [in typetheory.ML / dependent_syntax.ML (MKTD2-system)]",
         ("0-ary canonical singleton/top type " ^ gMathDoubleStruckDigitOne ^ " in MKTD2-system"),
         ("No " ^ gEmDash ^ " 0-ary Constructive Unit Type Constant (" ^ gMathDoubleStruckDigitOne ^ " : Type)"),
         ["axm_prop_verum"])
    | "void-type.html" =>
        ("UVoid / Const \"False\"  [in typetheory.ML / dependent_syntax.ML (MKTD2-system)]",
         ("0-ary uninhabited empty/bottom type " ^ gMathDoubleStruckDigitZero ^ " in MKTD2-system"),
         ("No " ^ gEmDash ^ " 0-ary Constructive Void Type Constant (" ^ gMathDoubleStruckDigitZero ^ " : Type)"),
         ["axm_prop_ex_falso"])
    | "fst-op.html" =>
        ("Fst of Term  [in datatype Term, dependent_syntax.ML (MKTD2-system)]",
         ("1. Dependent pair p : " ^ gGreekCapSigma ^ "(x:A), B(x)"),
         ("No " ^ gEmDash ^ " Unary First-Projection Functional Symbol (Syntactic Signature: (" ^ gGreekCapSigma ^ "(x:A),B(x)).Expression " ^ gRightwardsArrow ^ " A.Expression)"),
         ["thm_sigma_model"])
    | "snd-op.html" =>
        ("Snd of Term  [in datatype Term, dependent_syntax.ML (MKTD2-system)]",
         ("1. Dependent pair p : " ^ gGreekCapSigma ^ "(x:A), B(x)"),
         ("No " ^ gEmDash ^ " Unary Second-Projection Functional Symbol (Syntactic Signature: p : (" ^ gGreekCapSigma ^ "(x:A),B(x)).Expression " ^ gRightwardsArrow ^ " B(fst(p)).Expression)"),
         ["thm_sigma_model"])
    | "fresh-pred.html" =>
        ("HP (TpIFV / TpCtxIFV Negated Freshness Guard)  [in datatype Truth_p, typetheory.ML-772]",
         "1. Variable v : Variable; 2. Syntactic expression or context e : A.Expression",
         ("No " ^ gEmDash ^ " Binary Metatheoretic Freshness Predicate Symbol (Syntactic Signature: Variable " ^ gMultiplicationSign ^ " A.Expression " ^ gRightwardsArrow ^ " Fm)"),
         ["rul_forall_abstraction", "rul_exists_abstraction"])
    | "model-const.html" =>
        ("Fixed Background Interpretation Model Constant  [Metatheoretic Reflection Layer]",
         "0-ary metatheoretic model constant",
         ("No " ^ gEmDash ^ " 0-ary Metatheoretic Constant"),
         ["rul_soundness_of_full_theory"])
    | "numeral-0.html" =>
        (("CHEmptySet (0 " ^ gIdenticalTo ^ " " ^ gEmptySet ^ ")  [in datatype Class_p, typetheory.ML]"),
         ("0-ary von Neumann ordinal numeral zero (0 = " ^ gEmptySet ^ ")"),
         ("No " ^ gEmDash ^ " 0-ary Functional Symbol / Ordinal Numeral Constant (Syntactic Signature: Class.Expression)"),
         ["def_empty_set"])
    | "numeral-1.html" =>
        (("CHSingleton (CHEmptySet) (1 " ^ gIdenticalTo ^ " {0} = {" ^ gEmptySet ^ "})  [typetheory.ML]"),
         ("0-ary von Neumann ordinal numeral one (1 = 0 " ^ gUnion ^ " {0} = {" ^ gEmptySet ^ "})"),
         ("No " ^ gEmDash ^ " 0-ary Functional Symbol / Ordinal Numeral Constant (Syntactic Signature: Class.Expression)"),
         ["def_singleton_set"])
    | "numeral-2.html" =>
        (("CHUPair (0, 1) (2 " ^ gIdenticalTo ^ " 1 " ^ gUnion ^ " {1} = {0, 1})  [typetheory.ML]"),
         ("0-ary von Neumann ordinal numeral two (2 = 1 " ^ gUnion ^ " {1} = {" ^ gEmptySet ^ ", {" ^ gEmptySet ^ "}})"),
         ("No " ^ gEmDash ^ " 0-ary Functional Symbol / Ordinal Numeral Constant (Syntactic Signature: Class.Expression)"),
         ["def_unordered_pair"])
    | "numeral-3.html" =>
        (("3 " ^ gIdenticalTo ^ " 2 " ^ gUnion ^ " {2} = {0, 1, 2}  [Von Neumann Ordinal Numeral Three]"),
         ("0-ary von Neumann ordinal numeral three (3 = 2 " ^ gUnion ^ " {2})"),
         ("No " ^ gEmDash ^ " 0-ary Functional Symbol / Ordinal Numeral Constant (Syntactic Signature: Class.Expression)"),
         ["def_binary_union"])
    | "theory-tau.html" =>
        (("IpTau (" ^ gMathScriptCapT ^ " : Theory)  [in datatype Theory_p, typetheory.ML]"),
         ("0-ary constant denoting the recursively enumerable (r.e.) base object theory " ^ gMathScriptCapT),
         ("No " ^ gEmDash ^ " 0-ary Metatheoretic Theory Constant (Syntactic Signature: Theory.Expression)"),
         ["stm_base_subtheory_of_full"])
    | "theory-fau.html" =>
        (("IpFau (" ^ gScriptCapF ^ " : Theory)  [in datatype Theory_p, typetheory.ML]"),
         ("0-ary constant denoting the non-r.e. theory of the intended model " ^ gScriptCapF),
         ("No " ^ gEmDash ^ " 0-ary Metatheoretic Theory Constant (Syntactic Signature: Theory.Expression)"),
         ["rul_soundness_of_full_theory", "stm_semantic_completeness_of_full_theory", "stm_negation_completeness_of_full_theory"])
    | "theory-eau.html" =>
        (("IpEau (" ^ gScriptCapE ^ " : Theory)  [in datatype Theory_p, typetheory.ML]"),
         ("0-ary constant denoting the unspecified elementary metatheory " ^ gScriptCapE ^ " " ^ gElementOf ^ " {I" ^ gGreekCapSigma ^ gSubscriptOne ^ ", PA, " ^ gMathScriptCapT ^ ", NBG, MK}"),
         ("No " ^ gEmDash ^ " 0-ary Metatheoretic Theory Constant (Syntactic Signature: Theory.Expression)"),
         ["thm_loeb", "thm_second_incompleteness"])
    | "theory-wau.html" =>
        (("VTheory (" ^ gMathScriptCapW ^ " : Theory)  [Schematic Formal Theory Variable, typetheory.ML]"),
         ("Schematic variable " ^ gMathScriptCapW ^ " : Theory ranging over formal theories in metatheoretic rules"),
         ("No " ^ gEmDash ^ " Metatheoretic Theory Variable (Sort: Theory)"),
         ["axm_meta_instantiation", "axm_meta_generalisation", "axm_meta_conecessitation"])
    | "definitional-eq.html" =>
        (("Metatheoretic Definitional / Syntactic Identity Symbol (M " ^ gIdenticalTo ^ " N)"),
         "1. Left expression or sort M; 2. Right expression or sort N",
         ("No " ^ gEmDash ^ " Binary Metatheoretic Definitional Identity Relation"),
         ["def_iff"])
    | _ =>
        ("Kernel AST Symbol / Sort Constructor in typetheory.ML (Class_p / Truth_p / EXP / UCol)",
         "Typed arguments as specified by the Syntactic & Semantic Signature field above",
         if String.isSubstring "Binder" slug orelse slug = "binders.html" then
           ("YES " ^ gEmDash ^ " Variable-Binding Operator (Binder)")
         else
           "See Category & Syntactic/Semantic Signature above",
         []);



fun raw_formation_rule_info lookup_formation_catalog slug =
  let
    val (form_id, custom_rule) =
      case slug of
          "forall-binder.html" =>
            ("FormQuantifier", mk_form_quantifier ("A", "Type.Expression", "x", gMathBoldSmallPhi, "Fm", ("(" ^ gForAll ^ "(x : A)" ^ gMathBoldSmallPhi ^ ")"), "Fm"))
        | "exists-binder.html" =>
            ("FormQuantifier", mk_form_quantifier ("A", "Type.Expression", "x", gMathBoldSmallPhi, "Fm", ("(" ^ gThereExists ^ "(x : A)" ^ gMathBoldSmallPhi ^ ")"), "Fm"))
        | "uniq-binder.html" =>
            ("FormQuantifier", mk_form_quantifier ("A", "Type.Expression", "v", gMathBoldSmallPhi, "Fm", ("(!(v : A)" ^ gMathBoldSmallPhi ^ ")"), "Fm"))
        | "exists-uniq-binder.html" =>
            ("FormQuantifier", mk_form_quantifier ("A", "Type.Expression", "v", gMathBoldSmallPhi, "Fm", ("(" ^ gThereExists ^ "!(v : A)" ^ gMathBoldSmallPhi ^ ")"), "Fm"))
        | "binders.html" =>
            ("FormQuantifier", mk_form_quantifier ("A", "Type.Expression", "x", gMathBoldSmallPhi, "Fm", ("(" ^ gForAll ^ "(x : A)" ^ gMathBoldSmallPhi ^ ")"), "Fm"))
        | "class-comprehension.html" =>
            ("FormClassComprehension", mk_form_class_binder ("x", gMathBoldSmallPhi, "Fm", ("{x : Class | " ^ gMathBoldSmallPhi ^ "}"), "Class.Expression"))
        | "iota-binder.html" =>
            ("FormDescriptionBinder", mk_form_class_binder ("x", gMathBoldSmallPhi, "Fm", ("(" ^ gGreekSmallIota ^ "(x : Class)" ^ gMathBoldSmallPhi ^ ")"), "Class.Expression"))
        | "eps-binder.html" =>
            ("FormDescriptionBinder", mk_form_class_binder ("x", gMathBoldSmallPhi, "Fm", ("(" ^ gGreekSmallEpsilon ^ "(x : Class)" ^ gMathBoldSmallPhi ^ ")"), "Class.Expression"))
        | "lambda-binder.html" =>
            ("FormDependentBinder", mk_form_typed_binder ("A", "Type", "x", "t", "B", ("(" ^ gGreekSmallLamda ^ "(x : A). t)"), ("(" ^ gGreekCapPi ^ "(x : A), B)")))
        | "sigma-binder.html" =>
            ("FormDependentBinder", mk_form_unary (("B", "Class.Expression"), (gGreekCapSigma ^ "(B)"), "Class.Expression"))
        | "pi-binder.html" =>
            ("FormDependentBinder", mk_form_unary (("B", "Class.Expression"), (gGreekCapPi ^ "(B)"), "Class.Expression"))
        | "let-binder.html" =>
            ("FormLet", mk_form_ternary (("x", "Variable"), ("t", "Class.Expression"), ("e", "B.Expression"), "(let x = t in e)", "B.Expression"))
        | "explicit-substitution.html" =>
            ("FormExplicitSubstitution", mk_form_ternary (("e", "B.Expression"), ("t", "Class.Expression"), ("x", "Variable"), ("e" ^ gZNotationLeftImageBracket ^ "t/x" ^ gZNotationRightImageBracket), "B.Expression"))
        | "top-const.html" =>
            ("FormNullaryFormulaConst", mk_form_nullary (gDownTack, "Fm"))
        | "bot-const.html" =>
            ("FormNullaryFormulaConst", mk_form_nullary (gUpTack, "Fm"))
        | "neg-conn.html" =>
            ("FormUnaryConnective", mk_form_unary ((gMathBoldSmallAlpha, "Fm"), ("(" ^ gNotSign ^ gMathBoldSmallAlpha ^ ")"), "Fm"))
        | "impl-conn.html" =>
            ("FormBinaryConnective", mk_form_binary ((gMathBoldSmallAlpha, "Fm"), (gMathBoldSmallBeta, "Fm"), ("(" ^ gMathBoldSmallAlpha ^ " " ^ gEmDash ^ gRightwardsArrow ^ " " ^ gMathBoldSmallBeta ^ ")"), "Fm"))
        | "iff-conn.html" =>
            ("FormBinaryConnective", mk_form_binary ((gMathBoldSmallAlpha, "Fm"), (gMathBoldSmallBeta, "Fm"), ("(" ^ gMathBoldSmallAlpha ^ " " ^ gLongLeftRightArrow ^ " " ^ gMathBoldSmallBeta ^ ")"), "Fm"))
        | "and-conn.html" =>
            ("FormBinaryConnective", mk_form_binary ((gMathBoldSmallAlpha, "Fm"), (gMathBoldSmallBeta, "Fm"), ("(" ^ gMathBoldSmallAlpha ^ " " ^ gLogicalAnd ^ " " ^ gMathBoldSmallBeta ^ ")"), "Fm"))
        | "or-conn.html" =>
            ("FormBinaryConnective", mk_form_binary ((gMathBoldSmallAlpha, "Fm"), (gMathBoldSmallBeta, "Fm"), ("(" ^ gMathBoldSmallAlpha ^ " " ^ gLogicalOr ^ " " ^ gMathBoldSmallBeta ^ ")"), "Fm"))
        | "emptyset-const.html" =>
            ("FormNullaryClassConst", mk_form_nullary (gEmptySet, "Class.Expression"))
        | "universal-class-const.html" =>
            ("FormNullaryClassConst", mk_form_nullary (gMathScriptCapV, "Class.Expression"))
        | "on-const.html" =>
            ("FormNullaryClassConst", mk_form_nullary ("On", "Class.Expression"))
        | "omega-const.html" =>
            ("FormNullaryClassConst", mk_form_nullary (gGreekSmallOmega, "Class.Expression"))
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
            ("FormUnaryClassOp", mk_form_unary (("K", "Class.Expression"), (gMathScriptCapP ^ "(K)"), "Class.Expression"))
        | "bigunion-op.html" =>
            ("FormUnaryClassOp", mk_form_unary (("X", "Class.Expression"), ("(" ^ gNAryUnion ^ "X)"), "Class.Expression"))
        | "biginter-op.html" =>
            ("FormUnaryClassOp", mk_form_unary (("X", "Class.Expression"), ("(" ^ gNAryIntersection ^ "X)"), "Class.Expression"))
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
            ("FormBinaryClassOp", mk_form_binary (("A", "Class.Expression"), ("B", "Class.Expression"), ("(A " ^ gUnion ^ " B)"), "Class.Expression"))
        | "bininter-op.html" =>
            ("FormBinaryClassOp", mk_form_binary (("A", "Class.Expression"), ("B", "Class.Expression"), ("(A " ^ gIntersection ^ " B)"), "Class.Expression"))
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
            ("FormTernaryClassOp", mk_form_ternary ((gMathBoldSmallPsi, "Fm"), ("A", "Class.Expression"), ("B", "Class.Expression"), ("(IF " ^ gMathBoldSmallPsi ^ " THEN A ELSE B FI)"), "Class.Expression"))
        | "simple-if.html" =>
            ("FormTernaryClassOp", mk_form_quaternary ((sTe, "Type"), ("b", "Bool"), (st1, sTe), (st2, sTe), "simple_if(" ^ sTe ^ ", b, " ^ st1 ^ ", " ^ st2 ^ ")", sTe))
        | "conditionals-if-dep.html" =>
            ("FormTernaryClassOp", mk_form_quaternary ((sTe, ("(Bool " ^ gRightwardsArrow ^ " Type)")), ("b", "Bool"), (st1, sTe ^ "(true)"), (st2, sTe ^ "(false)"), sIfDep ^ "(b, " ^ st1 ^ ", " ^ st2 ^ ")", sTe ^ "(b)"))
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
            ("FormBinaryClassPred", mk_form_binary (("x", "Class.Expression"), ("Y", "Class.Expression"), ("(x " ^ gElementOf ^ " Y)"), "Fm"))
        | "notin-pred.html" =>
            ("FormBinaryClassPred", mk_form_binary (("x", "Class.Expression"), ("Y", "Class.Expression"), ("(x " ^ gNotAnElementOf ^ " Y)"), "Fm"))
        | "eq-pred.html" =>
            ("FormBinaryClassPred", mk_form_binary (("X", "Class.Expression"), ("Y", "Class.Expression"), "(X = Y)", "Fm"))
        | "neq-pred.html" =>
            ("FormBinaryClassPred", mk_form_binary (("X", "Class.Expression"), ("Y", "Class.Expression"), ("(X " ^ gNotEqualTo ^ " Y)"), "Fm"))
        | "sub-pred.html" =>
            ("FormBinaryClassPred", mk_form_binary (("X", "Class.Expression"), ("Y", "Class.Expression"), ("(X " ^ gSubsetOfOrEqualTo ^ " Y)"), "Fm"))
        | "sss-pred.html" =>
            ("FormBinaryClassPred", mk_form_binary (("s", "Class.Expression"), ("B", "Class.Expression"), "(s sss B)", "Fm"))
        | "card-leq-pred.html" =>
            ("FormBinaryClassPred", mk_form_binary (("A", "Class.Expression"), ("B", "Class.Expression"), ("(A " ^ gPrecedesOrEqualTo ^ " B)"), "Fm"))
        | "card-lt-pred.html" =>
            ("FormBinaryClassPred", mk_form_binary (("A", "Class.Expression"), ("B", "Class.Expression"), ("(A " ^ gPrecedes ^ " B)"), "Fm"))
        | "set-rank-laws-pred.html" =>
            ("FormBinaryClassPred", mk_form_binary (("R", "Class.Expression"), ("V", "Class.Expression"), "SetRankLaws(R, V)", "Fm"))
        | "transfinite-approx-pred.html" =>
            ("FormBinaryClassPred", mk_form_binary (("G", "Class.Expression"), ("g", "Class.Expression"), "TransfiniteApprox(G, g)", "Fm"))
        | "ffi-pred.html" =>
            ("FormMetaHygiene", mk_form_ternary (("t", "X.Expression"), ("x", "Variable"), (gMathBoldSmallPhi, "Fm"), ("Fm.FFI(t, x, " ^ gMathBoldSmallPhi ^ ")"), "Fm"))
        | "ifv-pred.html" =>
            ("FormMetaHygiene", mk_form_binary (("v", "Variable"), (gMathBoldSmallPhi, "Fm"), ("Fm.IFV(v, " ^ gMathBoldSmallPhi ^ ")"), "Fm"))
        | "fv-op.html" =>
            ("FormMetaHygiene", mk_form_unary ((gMathBoldSmallPhi, "Fm"), ("Fm.FV(" ^ gMathBoldSmallPhi ^ ")"), "Class.Expression"))
        | "nfv-pred.html" =>
            ("FormMetaHygiene", mk_form_ternary (("X", "Type.Expression"), ("x", "Variable"), (gMathBoldSmallBeta, "Fm"), ("NFV(X, x, " ^ gMathBoldSmallBeta ^ ")"), "Fm"))
        | "fresh-pred.html" =>
            ("FormMetaHygiene", mk_form_binary (("x", "Variable"), (gMathBoldSmallBeta, "Fm"), ("Fresh(x, " ^ gMathBoldSmallBeta ^ ")"), "Fm"))
        | "turnstile-derivability.html" =>
            ("FormMetaHygiene", mk_form_ternary ((gMathSansSerifItalicCapW, "Theory"), (gGreekCapGamma, "Ctx"), (gMathBoldSmallPhi, "Fm"), ("(" ^ gMathSansSerifItalicCapW ^ ", " ^ gGreekCapGamma ^ " " ^ gRightTack ^ " " ^ gMathBoldSmallPhi ^ ")"), "Fm"))
        | "enc.html" =>
            ("FormMetaHygiene", mk_form_unary (("u", "A.Expression"), "Enc(u)", "Class.Expression"))
        | "dec.html" =>
            ("FormMetaHygiene", mk_form_unary (("c", "Class.Expression"), "Dec(c)", "A.Expression"))
        | "emb.html" =>
            ("FormMetaHygiene", mk_form_unary (("A", "Type.Expression"), "Emb(A)", "Predicate"))
        | "mu-interpretation.html" =>
            ("FormMetaHygiene", mk_form_binary (("A", "Type"), ("u", "A.Expression"), (gGreekSmallMu ^ "_A(u)"), "Class"))
        | "eval.html" =>
            ("FormEval", mk_form_unary (("u", "A.Expression"), "eval(u)", "A"))
        | "quotation.html" =>
            ("FormMetaHygiene", mk_form_unary ((gMathBoldSmallPhi, "Fm"), (gSingleLeftPointingAngleQuotationMark ^ gMathBoldSmallPhi ^ gSingleRightPointingAngleQuotationMark), "Fm.Expression"))
        | "antiquotation.html" =>
            ("FormMetaHygiene", mk_form_unary (("u", "A.Expression.Expression"), (gMathLeftWhiteSquareBracket ^ "u" ^ gMathRightWhiteSquareBracket), "A.Expression"))
        | "metalevel-brackets.html" =>
            ("FormMetaHygiene", mk_form_unary (("v", "Variable"), (gLeftWhiteCurlyBracket ^ "v" ^ gRightWhiteCurlyBracket), "Variable"))
        | "func-arrow.html" =>
            ("FormTypeConstructor", mk_form_binary (("A", "Type"), ("B", "Type"), ("(A " ^ gRightwardsArrow ^ " B)"), "Type"))
        | "type-iff.html" =>
            ("FormTypeConstructor", mk_form_binary (("A", "Type"), ("B", "Type"), ("(A " ^ gLeftRightArrow ^ " B)"), "Type"))
        | "prod-type.html" =>
            ("FormTypeConstructor", mk_form_binary (("A", "Type"), ("B", "Type"), ("(A " ^ gMultiplicationSign ^ " B)"), "Type"))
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
        | "bool-true.html" =>
            ("FormTypeConstructor", mk_form_nullary ("true", "Bool"))
        | "bool-false.html" =>
            ("FormTypeConstructor", mk_form_nullary ("false", "Bool"))
        | "fm-sort.html" =>
            ("FormTypeConstructor", mk_form_nullary ("Fm", "Sort"))
        | "stmt-sort.html" =>
            ("FormTypeConstructor", mk_form_binary ((gGreekCapGamma, "Ctx"), (gMathBoldSmallPhi, "Fm"), ("(" ^ gGreekCapGamma ^ " " ^ gRightTack ^ " " ^ gMathBoldSmallPhi ^ ")"), "Stmt"))
        | "ctx-sort.html" =>
            ("FormTypeConstructor", mk_form_unary ((gMathBoldSmallPhi, "Fm"), ("[" ^ gMathBoldSmallPhi ^ "]"), "Ctx"))
        | "theory-sort.html" =>
            ("FormTypeConstructor", mk_form_nullary ("Theory", "Sort"))
        | "theory-tau.html" =>
            ("FormTypeConstructor", mk_form_nullary (gMathSansSerifItalicCapT, "Theory"))
        | "theory-fau.html" =>
            ("FormTypeConstructor", mk_form_nullary (gMathSansSerifItalicCapF, "Theory"))
        | "theory-eau.html" =>
            ("FormTypeConstructor", mk_form_nullary (gMathSansSerifItalicCapE, "Theory"))
        | "theory-wau.html" =>
            ("FormTypeConstructor", mk_form_nullary (gMathSansSerifItalicCapW, "Theory"))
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
        if is_b then [ParamBoundVar ("x", "Class", gMathBoldSmallPhi)]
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
