(* ========================================================================= *)
(* set_theory_prover/ai_playground/symbol_ontology.ML                        *)
(*                                                                           *)
(* Polymorphic & Compositional Algebraic Datatype Ontology for Obelisk       *)
(*                                                                           *)
(* [WHY]                                                                     *)
(* 1. Instead of untyped string tuples ((string * string * ...) list), we    *)
(*    define in SML datatypes what each mathematical and syntactic concept   *)
(*    actually IS.                                                           *)
(* 2. Instead of hardcoding specific types into constructor names (such as   *)
(*    separate constructors for ClassConstant vs LogicalConnective vs        *)
(*    Predicate, or VarSort_Class vs VarSort_Formula, or Qual_Fm vs          *)
(*    Qual_Ctx), all core constructors are POLYMORPHIC in `'Type`.           *)
(* 3. Concrete type-qualified operators (such as `Fm.IFV`, `Ctx.IFV`,        *)
(*    `ClassTerm.IFV`, `Fm.FFI`, `Enc_Fm`, `Dec_Fm`) are generated           *)
(*    automatically from a single polymorphic `TypeIndexedFamily` over the   *)
(*    list of types actually in use.                                         *)
(* [SEE: /botworkspace/FACTBOOK.md]                                          *)
(* [SEE: set_theory_prover/program/mktd1/kernel/typetheory.ML]                      *)
(* ========================================================================= *)

structure SymbolOntology =
struct

  (* ----------------------------------------------------------------------- *)
  (* 1. Strict Decoupled MKTD1 vs. MKTD3 Taxonomy (Fact 14)                  *)
  (*    MKTD1 and MKTD3 are fundamentally different in their nature across   *)
  (*    frameworks, systems/provers, and theories. Never merge them into a   *)
  (*    synthetic "shared" variant.                                          *)
  (* ----------------------------------------------------------------------- *)
  datatype MKTDVariant =
      MKTD1   (* MKTD1-framework / MKTD1-system (MKTD1-prover) / MKTD1-theory: Gamma |- phi *)
    | MKTD3   (* MKTD3-framework / MKTD3-system (MKTD3-prover) / MKTD3-theory: p : A *)

  fun framework_name MKTD1 = (nameMKTD1 ^ "-framework")
    | framework_name MKTD3 = (nameMKTD3 ^ "-framework")

  fun system_name MKTD1 = (nameMKTD1 ^ "-system")
    | system_name MKTD3 = (nameMKTD3 ^ "-system")

  fun prover_name MKTD1 = (nameMKTD1 ^ "-prover")
    | prover_name MKTD3 = (nameMKTD3 ^ "-prover")

  fun theory_name MKTD1 = (nameMKTD1 ^ "-theory")
    | theory_name MKTD3 = (nameMKTD3 ^ "-theory")

  fun variant_to_string v =
    system_name v ^ " (" ^ theory_name v ^ ", " ^ framework_name v ^ ")"

  (* ----------------------------------------------------------------------- *)
  (* 2. Metalevels & Yellow Metalevel Badges (Fact 4)                        *)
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
  (* 3. Compositional Type Algebra (`TypeExpr`)                              *)
  (*    No hardcoded ad-hoc sort enums:                                      *)
  (*    - `Fm` is literally `TE_Expression (TE_Prim PT_Bool)`                *)
  (*    - `ClassTerm` is `TE_Expression (TE_Prim PT_Class)`                  *)
  (*    - Whether a type is a semantic object (Fact 1) or a syntactic        *)
  (*      `.Expression` sort is computed compositionally from `TypeExpr`!    *)
  (* ----------------------------------------------------------------------- *)
  datatype PrimType =
      PT_Class
    | PT_Bool
    | PT_Variable
    | PT_Ctx
    | PT_Theory
    | PT_Stmt
    | PT_Prf
    | PT_Type

  datatype TypeExpr =
      TE_Prim of PrimType
    | TE_Expression of TypeExpr                       (* A.Expression: syntactic AST sort of A *)
    | TE_Product of TypeExpr list                     (* A_1 * ... * A_n *)
    | TE_Arrow of TypeExpr * TypeExpr                 (* A -> B *)
    | TE_DependentPi of string * TypeExpr * TypeExpr  (* Pi(x : A), B(x) *)
    | TE_DependentSigma of string * TypeExpr * TypeExpr (* Sigma(x : A), B(x) *)
    | TE_PolyParam of string                          (* Schematic type parameter 'a / X *)

  (* Canonical type abbreviations constructed compositionally *)
  val ty_Class     = TE_Prim PT_Class
  val ty_Bool      = TE_Prim PT_Bool
  val ty_Variable  = TE_Prim PT_Variable
  val ty_Ctx       = TE_Prim PT_Ctx
  val ty_Theory    = TE_Prim PT_Theory
  val ty_Stmt      = TE_Prim PT_Stmt
  val ty_Prf       = TE_Prim PT_Prf
  val ty_Type      = TE_Prim PT_Type
  val ty_Fm        = TE_Expression (TE_Prim PT_Bool)   (* Fm === Bool.Expression *)
  val ty_ClassTerm = TE_Expression (TE_Prim PT_Class)  (* ClassTerm === Class.Expression *)

  (* Is a TypeExpr a syntactic expression sort (where FV / IFV / FFI make sense)? *)
  fun is_syntactic_expression_type (TE_Expression _)      = true
    | is_syntactic_expression_type (TE_Prim PT_Variable)  = true
    | is_syntactic_expression_type (TE_Prim PT_Ctx)       = true
    | is_syntactic_expression_type (TE_Prim PT_Stmt)      = true
    | is_syntactic_expression_type (TE_Prim PT_Prf)       = true
    | is_syntactic_expression_type _                      = false

  (* Fact 1: Semantic objects (Class, Bool, Type, arrows/products of semantic objects)
     cannot themselves be free or bound; only syntactic variables ranging over them can. *)
  fun is_semantic_object_type (TE_Prim PT_Class) = true
    | is_semantic_object_type (TE_Prim PT_Bool)  = true
    | is_semantic_object_type (TE_Prim PT_Type)  = true
    | is_semantic_object_type _                  = false

  (* Short qualifier prefix used when generating type-indexed operator instances
     (e.g. Fm.IFV, Ctx.IFV, ClassTerm.IFV, Stmt.ENC) *)
  fun type_qualifier_prefix (TE_Expression (TE_Prim PT_Bool))  = "Fm"
    | type_qualifier_prefix (TE_Expression (TE_Prim PT_Class)) = "ClassTerm"
    | type_qualifier_prefix (TE_Expression inner)              = type_qualifier_prefix inner ^ "Expr"
    | type_qualifier_prefix (TE_Prim PT_Class)                 = "Class"
    | type_qualifier_prefix (TE_Prim PT_Bool)                  = "Bool"
    | type_qualifier_prefix (TE_Prim PT_Variable)              = "Variable"
    | type_qualifier_prefix (TE_Prim PT_Ctx)                   = "Ctx"
    | type_qualifier_prefix (TE_Prim PT_Theory)                = "Theory"
    | type_qualifier_prefix (TE_Prim PT_Stmt)                  = "Stmt"
    | type_qualifier_prefix (TE_Prim PT_Prf)                   = "Prf"
    | type_qualifier_prefix (TE_Prim PT_Type)                  = "Type"
    | type_qualifier_prefix (TE_PolyParam a)                   = a
    | type_qualifier_prefix _                                  = " Composite"

  (* Human-readable & SML notation for any TypeExpr *)
  fun type_to_string (TE_Expression (TE_Prim PT_Bool))  = "Fm (= Bool.Expression)"
    | type_to_string (TE_Expression (TE_Prim PT_Class)) = "Class.Expression"
    | type_to_string (TE_Expression inner)              = type_to_string inner ^ ".Expression"
    | type_to_string (TE_Prim PT_Class)                 = "Class"
    | type_to_string (TE_Prim PT_Bool)                  = "Bool"
    | type_to_string (TE_Prim PT_Variable)              = "Variable"
    | type_to_string (TE_Prim PT_Ctx)                   = "Ctx"
    | type_to_string (TE_Prim PT_Theory)                = "Theory"
    | type_to_string (TE_Prim PT_Stmt)                  = "Stmt"
    | type_to_string (TE_Prim PT_Prf)                   = "Prf"
    | type_to_string (TE_Prim PT_Type)                  = "Type"
    | type_to_string (TE_PolyParam a)                   = a
    | type_to_string (TE_Product ts)                    = String.concatWith " * " (List.map type_to_string ts)
    | type_to_string (TE_Arrow (a, b))                  = "(" ^ type_to_string a ^ " -> " ^ type_to_string b ^ ")"
    | type_to_string (TE_DependentPi (v, a, b))         = "Pi(" ^ v ^ " : " ^ type_to_string a ^ "), " ^ type_to_string b
    | type_to_string (TE_DependentSigma (v, a, b))      = "Sigma(" ^ v ^ " : " ^ type_to_string a ^ "), " ^ type_to_string b

  (* Fact 2: Compositional derivation of a variable's sort noun from its TypeExpr
     (without needing 8 hardcoded variable-sort constructors!). *)
  fun variable_noun_for_type (TE_Prim PT_Variable)              = "variable-name variable"
    | variable_noun_for_type (TE_Prim PT_Class)                 = "class variable"
    | variable_noun_for_type (TE_Expression (TE_Prim PT_Class)) = "class expression variable"
    | variable_noun_for_type (TE_Expression (TE_Prim PT_Bool))  = "formula variable"
    | variable_noun_for_type (TE_Prim PT_Type)                  = "type variable"
    | variable_noun_for_type (TE_Prim PT_Ctx)                   = "context variable"
    | variable_noun_for_type (TE_Prim PT_Theory)                = "theory variable"
    | variable_noun_for_type (TE_Prim PT_Prf)                   = "proof variable"
    | variable_noun_for_type ty                                 = type_to_string ty ^ " variable"

  (* ----------------------------------------------------------------------- *)
  (* 4. Variable Binders vs. Variable Occurrences (Fact 3)                   *)
  (*    Parameterized by `'Type` rather than hardcoded variable sorts!       *)
  (* ----------------------------------------------------------------------- *)
  datatype VariableOccurrence =
      BoundVarOccurrence
    | FreeVarOccurrence

  datatype VariablePositionKind =
      VarPos_Binder                           (* Binding declaration site; NOT an occurrence *)
    | VarPos_Occurrence of VariableOccurrence (* Usage occurrence (Bound or Free) inside an expression *)

  type 'Type TypedVariablePosition = {
    var_name : string,
    var_type : 'Type,
    position : VariablePositionKind
  }

  fun is_variable_occurrence ({ position = VarPos_Binder, ... } : 'Type TypedVariablePosition) = false
    | is_variable_occurrence ({ position = VarPos_Occurrence _, ... }) = true

  fun admits_meaning_preserving_alpha_rename ({ position = VarPos_Binder, ... } : 'Type TypedVariablePosition) = true
    | admits_meaning_preserving_alpha_rename ({ position = VarPos_Occurrence BoundVarOccurrence, ... }) = true
    | admits_meaning_preserving_alpha_rename ({ position = VarPos_Occurrence FreeVarOccurrence, ... })  = false

  fun variable_position_color_class VarPos_Binder                         = "ansi-light-yellow"
    | variable_position_color_class (VarPos_Occurrence BoundVarOccurrence) = "ansi-light-yellow"
    | variable_position_color_class (VarPos_Occurrence FreeVarOccurrence)  = "ansi-light-cyan"

  fun variable_position_tooltip (type_noun_fn : 'Type -> string)
                                ({ var_name, var_type, position } : 'Type TypedVariablePosition) : string =
    let
      val noun = type_noun_fn var_type
    in
      case position of
          VarPos_Binder                        => "Bound " ^ noun ^ " " ^ var_name ^ " (binder)"
        | VarPos_Occurrence BoundVarOccurrence => "Bound " ^ noun ^ " " ^ var_name
        | VarPos_Occurrence FreeVarOccurrence  => "Free " ^ noun ^ " " ^ var_name
    end

  (* ----------------------------------------------------------------------- *)
  (* 4b. Explicit 3-Argument Substitution & Alpha-Renaming                   *)
  (*     Every substitution / renaming operation takes 3 explicit arguments: *)
  (*       1) with_what    : what is being substituted                       *)
  (*       2) instead_of   : instead of which variable                       *)
  (*       3) where_in     : in which expression (where)                     *)
  (*     Matching Fact 8: Fm.FFI(with_what, instead_of, where_in).           *)
  (* ----------------------------------------------------------------------- *)
  datatype 'Type ScopedTerm =
      ST_VarOcc of { var_name : string, var_type : 'Type }
    | ST_App of { op_name : string, args : 'Type ScopedTerm list }
    | ST_Bind of {
        binder_symbol : string,
        binder_var    : string,
        binder_type   : 'Type,
        body          : 'Type ScopedTerm
      }

  fun free_vars_scoped (ST_VarOcc { var_name, ... }) = [var_name]
    | free_vars_scoped (ST_App { args, ... }) = List.concat (List.map free_vars_scoped args)
    | free_vars_scoped (ST_Bind { binder_var, body, ... }) =
        List.filter (fn x => x <> binder_var) (free_vars_scoped body)

  (* 3-argument Free-For-Instantiation check (Vereschagin & Shen, Sec. 4.2, p. 134):
     is_free_for_in { with_what = t, instead_of = xi, where_in = phi }
     In a bound expression Q eta. body, substitution of `with_what` instead of
     `instead_of` is correct in exactly TWO cases (p. 134):
       Case (1): `instead_of` is NOT a parameter (free variable) of `Q eta. body`
                 (either `instead_of = eta` or `instead_of` is not free in `body`).
                 Then substitution is a no-op and is unconditionally correct!
       Case (2): `instead_of` IS a parameter of `Q eta. body` (`instead_of <> eta`
                 and occurs free in `body`), the binder variable `eta` does NOT
                 occur free in `with_what`, and substitution into `body` is
                 recursively correct. *)
  fun is_free_for_in {
        with_what  : 'Type ScopedTerm,
        instead_of : string,
        where_in   : 'Type ScopedTerm
      } : bool =
    let
      val fv_t = free_vars_scoped with_what
      fun check (ST_VarOcc _) = true
        | check (ST_App { args, ... }) = List.all check args
        | check (ST_Bind { binder_var, body, ... }) =
            if binder_var = instead_of then
              (* Case (1a): `instead_of` coincides with `binder_var`; not a parameter *)
              true
            else if not (List.exists (fn v => v = instead_of) (free_vars_scoped body)) then
              (* Case (1b): `instead_of` is not a parameter of `body` *)
              true
            else if List.exists (fn v => v = binder_var) fv_t then
              (* Case (2) violation: `binder_var` occurs free in `with_what` (variable collision!) *)
              false
            else
              (* Case (2): check recursively on `body` *)
              check body
    in
      check where_in
    end

  (* 3-argument Capture-Checked Free-Variable Substitution:
     substitute_free { with_what = t, instead_of = x, where_in = phi }
     Replaces free occurrences of `instead_of` with `with_what` inside `where_in`,
     returning NONE if `is_free_for_in` fails (capture would occur). *)
  fun substitute_free {
        with_what  : 'Type ScopedTerm,
        instead_of : string,
        where_in   : 'Type ScopedTerm
      } : 'Type ScopedTerm option =
    if not (is_free_for_in { with_what = with_what, instead_of = instead_of, where_in = where_in }) then
      NONE
    else
      let
        fun subst (ST_VarOcc { var_name, var_type }) =
              if var_name = instead_of then with_what
              else ST_VarOcc { var_name = var_name, var_type = var_type }
          | subst (ST_App { op_name, args }) =
              ST_App { op_name = op_name, args = List.map subst args }
          | subst (ST_Bind { binder_symbol, binder_var, binder_type, body }) =
              if binder_var = instead_of then
                ST_Bind {
                  binder_symbol = binder_symbol,
                  binder_var = binder_var,
                  binder_type = binder_type,
                  body = body
                }
              else
                ST_Bind {
                  binder_symbol = binder_symbol,
                  binder_var = binder_var,
                  binder_type = binder_type,
                  body = subst body
                }
      in
        SOME (subst where_in)
      end

  (* 3-argument Capture-Avoiding Alpha-Renaming of a Binder and Its Bound Occurrences:
     alpha_rename_bound { with_what = new_v, instead_of = old_v, where_in = phi }
     Replaces binder `instead_of` and all bound occurrences governed by that binder
     with `with_what` inside `where_in`, returning NONE if `with_what` would capture
     a free occurrence in the binder's scope or become captured by an inner binder. *)
  fun alpha_rename_bound {
        with_what  : string,
        instead_of : string,
        where_in   : 'Type ScopedTerm
      } : 'Type ScopedTerm option =
    case where_in of
        ST_VarOcc v => SOME (ST_VarOcc v)
      | ST_App { op_name, args } =>
          let
            fun step [] acc = SOME (List.rev acc)
              | step (a :: rest) acc =
                  case alpha_rename_bound { with_what = with_what, instead_of = instead_of, where_in = a } of
                      SOME a' => step rest (a' :: acc)
                    | NONE => NONE
          in
            case step args [] of
                SOME args' => SOME (ST_App { op_name = op_name, args = args' })
              | NONE => NONE
          end
      | ST_Bind { binder_symbol, binder_var, binder_type, body } =>
          if binder_var = instead_of then
            if with_what = instead_of then
              SOME where_in
            else if List.exists (fn fv => fv = with_what) (free_vars_scoped body) then
              NONE (* `with_what` already occurs free in `body`; renaming binder would capture it *)
            else
              let
                val new_var_term = ST_VarOcc { var_name = with_what, var_type = binder_type }
              in
                case substitute_free { with_what = new_var_term, instead_of = instead_of, where_in = body } of
                    SOME body' =>
                      SOME (ST_Bind {
                        binder_symbol = binder_symbol,
                        binder_var = with_what,
                        binder_type = binder_type,
                        body = body'
                      })
                  | NONE => NONE
              end
          else
            case alpha_rename_bound { with_what = with_what, instead_of = instead_of, where_in = body } of
                SOME body' =>
                  SOME (ST_Bind {
                    binder_symbol = binder_symbol,
                    binder_var = binder_var,
                    binder_type = binder_type,
                    body = body'
                  })
              | NONE => NONE

  (* ----------------------------------------------------------------------- *)
  (* 4c. Vereschagin & Shen's Wire-and-Box Formula Schema (Sec. 4.6, p. 155) *)
  (*     Enclose all bound occurrences and quantifier binders in boxes,      *)
  (*     connect each binder by a wire to the bound occurrences governed by  *)
  (*     that specific binder, leave free occurrences unboxed, and erase the *)
  (*     variable names inside the boxes to obtain the canonical formula     *)
  (*     schema ("skhema formuly"). Two formulas are similar ("podobnye",    *)
  (*     alpha-equivalent, Theorem 52) iff they share the same schema.       *)
  (* ----------------------------------------------------------------------- *)
  datatype 'Type WireBoxVertex =
      WB_FreeVarOcc of { var_name : string, var_type : 'Type }   (* Unboxed free parameter occurrence *)
    | WB_BoxedBoundOcc of { binder_depth_wire : int, var_type : 'Type } (* Boxed bound occurrence wired to its binder *)

  datatype 'Type WireBoxSchema =
      WBS_Var of 'Type WireBoxVertex
    | WBS_App of { op_name : string, args : 'Type WireBoxSchema list }
    | WBS_Bind of {
        binder_symbol : string,
        binder_type   : 'Type,     (* Boxed binder with variable name erased! *)
        body          : 'Type WireBoxSchema
      }

  (* Erase bound variable names inside boxes while keeping binding wires and free parameter names *)
  fun to_wire_box_schema (term : 'Type ScopedTerm) : 'Type WireBoxSchema =
    let
      fun find_wire (_ : string, [] : string list, _ : int) : int option = NONE
        | find_wire (v, b :: rest, idx) =
            if v = b then SOME idx else find_wire (v, rest, idx + 1)

      fun build (env : string list) (ST_VarOcc { var_name, var_type }) =
            (case find_wire (var_name, env, 0) of
                 SOME wire_idx =>
                   WBS_Var (WB_BoxedBoundOcc { binder_depth_wire = wire_idx, var_type = var_type })
               | NONE =>
                   WBS_Var (WB_FreeVarOcc { var_name = var_name, var_type = var_type }))
        | build env (ST_App { op_name, args }) =
            WBS_App { op_name = op_name, args = List.map (build env) args }
        | build env (ST_Bind { binder_symbol, binder_var, binder_type, body }) =
            WBS_Bind {
              binder_symbol = binder_symbol,
              binder_type   = binder_type,
              body          = build (binder_var :: env) body
            }
    in
      build [] term
    end

  (* Vereschagin & Shen Section 4.6 (p. 155, Theorem 52):
     Two formulas/terms are similar ("podobnye formuly", alpha-equivalent)
     iff they have the exact same wire-and-box schema. *)
  fun are_similar_formulas (t1 : ''Type ScopedTerm, t2 : ''Type ScopedTerm) : bool =
    to_wire_box_schema t1 = to_wire_box_schema t2

  (* ----------------------------------------------------------------------- *)
  (* 5. Polymorphic Symbol Ontology (`'Type SymbolRole` & `'Type SymbolDef`) *)
  (*    Constructors describe the STRUCTURAL ROLE of a symbol without        *)
  (*    hardcoding specific types:                                           *)
  (*    - A 0-ary constant, unary/binary operator, predicate, or connective  *)
  (*      is uniformly `Role_Operator of { arg_types : 'Type list,           *)
  (*      result_type : 'Type, ... }`!                                       *)
  (*    - Whether it is a Constant (`null arg_types`), a Predicate           *)
  (*      (`result_type = Bool / Fm`), or a Function Operator is derived     *)
  (*      automatically from `(arg_types, result_type)`!                     *)
  (* ----------------------------------------------------------------------- *)
  datatype Fixity =
      Fixity_Nullary
    | Fixity_PrefixUnary
    | Fixity_PostfixUnary
    | Fixity_InfixBinary of int
    | Fixity_FunctionalApp
    | Fixity_BinderScope
    | Fixity_EnclosingDelimiter of { open_delim : string, middle_delims : string list, close_delim : string }

  datatype SymbolPageAllocation =
      DedicatedPersonalPage of string
    | DualSymbolPage of { page : string, pair_id : string }
    | AlphabetVariablePage of { page : string, alphabet_group : string }

  fun page_href (DedicatedPersonalPage p) = p
    | page_href (DualSymbolPage { page, ... }) = page
    | page_href (AlphabetVariablePage { page, ... }) = page

  (* Polymorphic SymbolRole: zero hardcoded types inside constructors! *)
  datatype 'Type SymbolRole =
      Role_TypeFormer of {
        represented_type : 'Type,
        off_by_one_note  : string,
        ast_constructor  : string
      }
    | Role_Operator of {
        is_primitive    : bool,
        arg_types       : 'Type list,
        result_type     : 'Type,
        metalevel       : Metalevel,
        ast_constructor : string
      }
    | Role_Binder of {
        is_primitive    : bool,
        bound_var_type  : 'Type,
        body_type       : 'Type,
        result_type     : 'Type,
        ast_constructor : string
      }
    | Role_Turnstile of {
        context_type    : 'Type,
        claim_type      : 'Type,
        metalevel       : Metalevel,
        ast_constructor : string
      }
    | Role_PairedDelimiter of {
        pair_group      : string,
        role_summary    : string
      }
    | Role_VariableToken of {
        var_type        : 'Type
      }

  type SurfaceNotation = {
    unicode : string,
    latex   : string,
    ansii   : string
  }

  type 'Type SymbolDef = {
    sym_id            : string,
    notation          : SurfaceNotation,
    fixity            : Fixity,
    role              : 'Type SymbolRole,
    variant           : MKTDVariant,
    page_target       : SymbolPageAllocation,
    short_title       : string,
    formal_or_nl_def  : string,
    canonical_entries : (string * string) list
  }

  (* Derive signature string and ontological category purely from `'Type SymbolRole` *)
  fun derive_signature (ty_str : 'Type -> string) (role : 'Type SymbolRole) : string =
    case role of
        Role_TypeFormer { represented_type, ... } =>
          ty_str represented_type ^ " : Type"
      | Role_Operator { arg_types = [], result_type, ... } =>
          ty_str result_type
      | Role_Operator { arg_types, result_type, ... } =>
          String.concatWith " * " (List.map ty_str arg_types) ^ " -> " ^ ty_str result_type
      | Role_Binder { bound_var_type, body_type, result_type, ... } =>
          "(Variable : " ^ ty_str bound_var_type ^ ") * " ^ ty_str body_type ^ " -> " ^ ty_str result_type
      | Role_Turnstile { context_type, claim_type, ... } =>
          ty_str context_type ^ " * " ^ ty_str claim_type ^ " -> Stmt"
      | Role_PairedDelimiter { role_summary, ... } =>
          role_summary
      | Role_VariableToken { var_type } =>
          ty_str var_type

  fun derive_category_badge (role : TypeExpr SymbolRole) : string =
    case role of
        Role_TypeFormer { represented_type, ... } =>
          if is_semantic_object_type represented_type then
            "Semantic Sort / Conglomerate Type"
          else
            "Syntactic Expression Sort"
      | Role_Operator { is_primitive, arg_types, result_type, metalevel, ... } =>
          let
            val prim_pref = if is_primitive then "Primitive " else "Defined "
            val arity = List.length arg_types
            val ml_suff =
              case metalevel of
                  Metalevel0_ObjectFormula => ""
                | Metalevel1_SideCondition => " (+1 Metatheory)"
          in
            if arity = 0 then
              prim_pref ^ "0-ary Constant (" ^ type_to_string result_type ^ ")" ^ ml_suff
            else if result_type = ty_Bool orelse result_type = ty_Fm then
              if List.all (fn t => t = ty_Bool orelse t = ty_Fm) arg_types then
                prim_pref ^ Int.toString arity ^ "-ary Logical Connective" ^ ml_suff
              else
                prim_pref ^ Int.toString arity ^ "-ary Predicate Symbol" ^ ml_suff
            else
              prim_pref ^ Int.toString arity ^ "-ary Functional Operator" ^ ml_suff
          end
      | Role_Binder { is_primitive, ... } =>
          (if is_primitive then "Primitive " else "Defined ") ^ "Variable-Binding Operator (Binder)"
      | Role_Turnstile _ =>
          "Formal Derivability / Typing Judgment Turnstile"
      | Role_PairedDelimiter _ =>
          "Paired Structural Delimiter"
      | Role_VariableToken { var_type } =>
          "Schematic Variable (" ^ variable_noun_for_type var_type ^ ")"

  fun role_ast_constructor (Role_TypeFormer { ast_constructor, ... }) = ast_constructor
    | role_ast_constructor (Role_Operator { ast_constructor, ... })   = ast_constructor
    | role_ast_constructor (Role_Binder { ast_constructor, ... })     = ast_constructor
    | role_ast_constructor (Role_Turnstile { ast_constructor, ... })  = ast_constructor
    | role_ast_constructor (Role_PairedDelimiter _)                   = "DelimiterToken"
    | role_ast_constructor (Role_VariableToken { var_type })          = "Var"

  (* ----------------------------------------------------------------------- *)
  (* 6. Code / Instance Generation for Type-Indexed Operator Families        *)
  (*    Instead of hardcoding `Fm.IFV`, `Ctx.IFV`, `ClassTerm.IFV`, etc. by  *)
  (*    hand, we define a polymorphic `TypeIndexedFamily` once and generate  *)
  (*    both the `SymbolDef` records AND the SML wrapper declarations for    *)
  (*    whichever types are actually in use!                                 *)
  (* ----------------------------------------------------------------------- *)
  type 'Type TypeIndexedFamily = {
    base_name          : string,
    is_primitive       : bool,
    metalevel          : Metalevel,
    variant            : MKTDVariant,
    page_slug_prefix   : string,
    ast_ctor_template  : string -> string,
    signature_builder  : 'Type -> ('Type list * 'Type),
    title_builder      : string -> string,
    definition_builder : string -> string,
    canonical_entries  : (string * string) list
  }

  (* Instantiate a polymorphic TypeIndexedFamily over the list of types actually used *)
  fun instantiate_family_for_used_types
        (qual_fn : 'Type -> string)
        (fam : 'Type TypeIndexedFamily)
        (used_types : 'Type list) : 'Type SymbolDef list =
    List.map (fn ty =>
      let
        val q = qual_fn ty
        val q_low = String.map Char.toLower q
        val full_name = q ^ "." ^ #base_name fam
        val (arg_tys, res_ty) = (#signature_builder fam) ty
      in
        {
          sym_id = q_low ^ "_" ^ String.map Char.toLower (#base_name fam),
          notation = {
            unicode = full_name,
            latex   = "\\mathsf{" ^ q ^ "." ^ #base_name fam ^ "}",
            ansii   = full_name
          },
          fixity = Fixity_FunctionalApp,
          role = Role_Operator {
            is_primitive    = #is_primitive fam,
            arg_types       = arg_tys,
            result_type     = res_ty,
            metalevel       = #metalevel fam,
            ast_constructor = (#ast_ctor_template fam) q
          },
          variant = #variant fam,
          page_target = DedicatedPersonalPage ("symbols/" ^ #page_slug_prefix fam ^ "-" ^ q_low ^ ".html"),
          short_title = (#title_builder fam) q,
          formal_or_nl_def = (#definition_builder fam) q,
          canonical_entries = #canonical_entries fam
        }
      end) used_types

  (* Generate executable SML code declarations for the specialized instances
     of a TypeIndexedFamily over the types actually in use *)
  fun generate_sml_code_for_used_types
        (qual_fn : 'Type -> string)
        (ty_str  : 'Type -> string)
        (fam : 'Type TypeIndexedFamily)
        (used_types : 'Type list) : string =
    let
      fun gen_one ty =
        let
          val q = qual_fn ty
          val (arg_tys, res_ty) = (#signature_builder fam) ty
          val ctor = (#ast_ctor_template fam) q
          val params =
            List.tabulate (List.length arg_tys, fn i => "a" ^ Int.toString (i + 1))
          val param_tuple =
            case params of
                [single] => single
              | _ => "(" ^ String.concatWith ", " params ^ ")"
          val sig_comment =
            String.concatWith " * " (List.map ty_str arg_tys) ^ " -> " ^ ty_str res_ty
        in
          "(* Auto-generated instance for used type " ^ q ^ " (" ^ sig_comment ^ ") *)\n" ^
          "fun " ^ q ^ "_" ^ #base_name fam ^ " " ^ param_tuple ^ " = " ^ ctor ^ " " ^ param_tuple ^ ";\n"
        end
    in
      String.concat (List.map gen_one used_types)
    end

  (* Example polymorphic family definitions in MKTD1: IFV and FFI *)
  val family_IFV : TypeExpr TypeIndexedFamily = {
    base_name = "IFV",
    is_primitive = true,
    metalevel = Metalevel1_SideCondition,
    variant = MKTD1,
    page_slug_prefix = "ifv",
    ast_ctor_template = (fn q => if q = "Ctx" then "TpCtxIFV" else "TpIFV"),
    signature_builder = (fn target_ty => ([ty_Variable, target_ty], ty_Bool)),
    title_builder = (fn q => "Type-Qualified Is-Free-Variable Predicate (" ^ q ^ ".IFV)"),
    definition_builder = (fn q =>
      "Binary syntactic hygiene predicate " ^ q ^ (".IFV(v, expr) at Metalevel 1 in " ^ nameMKTD1 ^ "-theory asserting that variable v occurs free in a syntactic object of sort ") ^ q ^ "."),
    canonical_entries = [("def_class_conditional", "def_class_conditional"), ("axm_meta_generalisation", "axm_meta_generalisation")]
  }

  val family_FFI : TypeExpr TypeIndexedFamily = {
    base_name = "FFI",
    is_primitive = true,
    metalevel = Metalevel1_SideCondition,
    variant = MKTD1,
    page_slug_prefix = "ffi",
    ast_ctor_template = (fn _ => "TpFFI"),
    signature_builder = (fn target_ty => ([TE_Expression (TE_PolyParam "X"), ty_Variable, target_ty], ty_Bool)),
    title_builder = (fn q => "Type-Qualified Free-For-Instantiation Predicate (" ^ q ^ ".FFI)"),
    definition_builder = (fn q =>
      "Ternary syntactic hygiene predicate " ^ q ^ (".FFI((t:X.Expression), x, target) in " ^ nameMKTD1 ^ "-theory qualified by its 3rd argument sort (") ^ q ^ ")."),
    canonical_entries = [("rul_forall_instantiation", "rul_forall_instantiation"), ("thm_class_comprehension_at_class", "thm_class_comprehension_at_class")]
  }

  (* The types actually used with IFV and FFI in the kernel *)
  val used_hygiene_types : TypeExpr list = [
    ty_Fm,        (* Fm = Bool.Expression *)
    ty_Ctx,       (* Ctx *)
    ty_ClassTerm  (* Class.Expression *)
  ]

  (* ----------------------------------------------------------------------- *)
  (* 7. Executable Factbook & Epistemic Invariant Checkers                   *)
  (* ----------------------------------------------------------------------- *)
  fun check_fact1_semantic_sort_not_variable (sym : TypeExpr SymbolDef) : bool =
    let
      val d = #formal_or_nl_def sym ^ " " ^ #short_title sym
    in
      not (String.isSubstring "Bound Class" d)
      andalso not (String.isSubstring "Free Class" d)
      andalso not (String.isSubstring "Bound or free Class" d)
    end

  fun check_comprehension_binds_class (sym : TypeExpr SymbolDef) : bool =
    if #sym_id sym = "kappa_comprehension" then
      case #role sym of
          Role_Binder { bound_var_type, ... } => bound_var_type = ty_Class
        | _ => false
    else true

  fun check_ansii_in_whitespace (sym : TypeExpr SymbolDef) : bool =
    let
      val a = #ansii (#notation sym)
    in
      if #sym_id sym = "in" then a = " in "
      else if #sym_id sym = "notin" then a = " notin "
      else true
    end

  fun check_fact6_distinct_personal_pages (syms : TypeExpr SymbolDef list) : (bool * string list) =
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

  fun verify_all_invariants (syms : TypeExpr SymbolDef list) =
    let
      val f1 = List.all check_fact1_semantic_sort_not_variable syms
      val comp = List.all check_comprehension_binds_class syms
      val ans = List.all check_ansii_in_whitespace syms
      val (f6, f6_errs) = check_fact6_distinct_personal_pages syms
      val all_ok = f1 andalso comp andalso ans andalso f6
    in
      {
        passed = all_ok,
        total_symbols = List.length syms,
        fact1_ok = f1,
        comprehension_ok = comp,
        ansii_in_ok = ans,
        fact6_ok = f6,
        errors = f6_errs
      }
    end

  (* ----------------------------------------------------------------------- *)
  (* 8. Multi-Format Generators Driven Purely by `'Type SymbolDef`           *)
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

  fun render_symbol_plain_text (idx : int, s : TypeExpr SymbolDef) : string =
    let
      val { unicode, latex, ansii } = #notation s
      val href = page_href (#page_target s)
      val cat = derive_category_badge (#role s)
      val ctor = role_ast_constructor (#role s)
      val sig_str = derive_signature type_to_string (#role s)
    in
      "[" ^ Int.toString idx ^ "] " ^ unicode ^
      "  (ANSII: \"" ^ ansii ^ "\" | LaTeX: " ^ latex ^ ")\n" ^
      "  ID & Variant:    " ^ #sym_id s ^ " [" ^ variant_to_string (#variant s) ^ "]\n" ^
      "  Derived Role:    " ^ cat ^ " (AST: " ^ ctor ^ ")\n" ^
      "  Signature:       " ^ sig_str ^ "\n" ^
      "  Personal Page:   " ^ href ^ " -- " ^ #short_title s ^ "\n" ^
      "  Definition:      " ^ #formal_or_nl_def s ^ "\n\n"
    end

  fun render_symbol_markdown (idx : int, s : TypeExpr SymbolDef) : string =
    let
      val { unicode, latex, ansii } = #notation s
      val href = page_href (#page_target s)
      val cat = derive_category_badge (#role s)
      val ctor = role_ast_constructor (#role s)
      val sig_str = derive_signature type_to_string (#role s)
    in
      "### " ^ Int.toString idx ^ ". `" ^ unicode ^ "` \226\128\148 " ^ #short_title s ^ "\n" ^
      "- **Symbol ID**: `" ^ #sym_id s ^ "` (" ^ variant_to_string (#variant s) ^ ")\n" ^
      "- **Notations**: Unicode `" ^ unicode ^ "` | LaTeX `$" ^ latex ^ "$` | ANSII `\"" ^ ansii ^ "\"`\n" ^
      "- **Derived Role**: " ^ cat ^ " (`" ^ ctor ^ "`)\n" ^
      "- **Signature**: `" ^ sig_str ^ "`\n" ^
      "- **Reference Page**: [" ^ href ^ "](" ^ href ^ ")\n" ^
      "- **Definition**: " ^ #formal_or_nl_def s ^ "\n\n"
    end

  fun render_symbol_html_row (idx : int, s : TypeExpr SymbolDef) : string =
    let
      val { unicode, latex, ansii } = #notation s
      val href = page_href (#page_target s)
      val cat = derive_category_badge (#role s)
      val ctor = role_ast_constructor (#role s)
      val sig_str = derive_signature type_to_string (#role s)
    in
      "      <tr id=\"sym-" ^ html_escape (#sym_id s) ^ "\" class=\"external-row\">\n" ^
      "        <td class=\"external-num\"><a href=\"" ^ html_escape href ^ "\" class=\"num-anchor\">" ^ Int.toString idx ^ "</a></td>\n" ^
      "        <td class=\"external-entity\">\n" ^
      "          <table class=\"internal-entity-table\">\n" ^
      "            <tbody>\n" ^
      "              <tr class=\"row-unicode\"><th class=\"field-name\">Symbol (Unicode)</th><td class=\"field-value formula-cell\"><a href=\"" ^ html_escape href ^ "\" class=\"sym-link\">" ^ html_escape unicode ^ "</a></td></tr>\n" ^
      "              <tr class=\"row-latex\"><th class=\"field-name\">Symbol (LaTeX)</th><td class=\"field-value formula-cell\">\\(\\href{" ^ html_escape href ^ "}{" ^ latex ^ "}\\) <code>" ^ html_escape latex ^ "</code></td></tr>\n" ^
      "              <tr class=\"row-ansii\"><th class=\"field-name\">Symbol (ANSII)</th><td class=\"field-value formula-cell\"><code>" ^ html_escape ansii ^ "</code></td></tr>\n" ^
      "              <tr><th class=\"field-name\">Derived Role</th><td class=\"field-value\"><span class=\"badge badge-def\">" ^ html_escape cat ^ "</span> <code>" ^ html_escape ctor ^ "</code></td></tr>\n" ^
      "              <tr><th class=\"field-name\">Signature</th><td class=\"field-value\"><code>" ^ html_escape sig_str ^ "</code></td></tr>\n" ^
      "              <tr><th class=\"field-name\">Reference Page</th><td class=\"field-value\"><a href=\"" ^ html_escape href ^ "\" class=\"sym-link\">" ^ html_escape (#short_title s) ^ "</a> (<code>" ^ html_escape href ^ "</code>)</td></tr>\n" ^
      "              <tr><th class=\"field-name\">Definition</th><td class=\"field-value\">" ^ html_escape (#formal_or_nl_def s) ^ "</td></tr>\n" ^
      "            </tbody>\n" ^
      "          </table>\n" ^
      "        </td>\n" ^
      "      </tr>\n"
    end

  fun render_symbol_json (idx : int, s : TypeExpr SymbolDef) : string =
    let
      val { unicode, latex, ansii } = #notation s
      val href = page_href (#page_target s)
      val cat = derive_category_badge (#role s)
      val ctor = role_ast_constructor (#role s)
      val sig_str = derive_signature type_to_string (#role s)
    in
      "    {\n" ^
      "      \"index\": " ^ Int.toString idx ^ ",\n" ^
      "      \"id\": \"" ^ json_escape (#sym_id s) ^ "\",\n" ^
      "      \"unicode\": \"" ^ json_escape unicode ^ "\",\n" ^
      "      \"latex\": \"" ^ json_escape latex ^ "\",\n" ^
      "      \"ansii\": \"" ^ json_escape ansii ^ "\",\n" ^
      "      \"category\": \"" ^ json_escape cat ^ "\",\n" ^
      "      \"ast_constructor\": \"" ^ json_escape ctor ^ "\",\n" ^
      "      \"signature\": \"" ^ json_escape sig_str ^ "\",\n" ^
      "      \"page_href\": \"" ^ json_escape href ^ "\",\n" ^
      "      \"title\": \"" ^ json_escape (#short_title s) ^ "\",\n" ^
      "      \"definition\": \"" ^ json_escape (#formal_or_nl_def s) ^ "\"\n" ^
      "    }"
    end

  (* ----------------------------------------------------------------------- *)
  (* 9. Strictly Decoupled MKTD1 and MKTD3 Symbol Indexes                   *)
  (* ----------------------------------------------------------------------- *)
  val mktd1_core_symbols : TypeExpr SymbolDef list = [
    {
      sym_id = "in",
      notation = { unicode = "\226\136\136", latex = "\\in", ansii = " in " },
      fixity = Fixity_InfixBinary 50,
      role = Role_Operator {
        is_primitive = true,
        arg_types = [ty_Class, ty_Class],
        result_type = ty_Bool,
        metalevel = Metalevel0_ObjectFormula,
        ast_constructor = "HP (TpIn (x, Y))"
      },
      variant = MKTD1,
      page_target = DedicatedPersonalPage "symbols/in-pred.html",
      short_title = ("Primitive Class Membership Predicate (" ^ nameMKTD1 ^ "-theory)"),
      formal_or_nl_def = ("Primitive binary membership relation of " ^ nameMKTD1 ^ "-theory (x is a member of class Y). Surrounded by mandatory spaces in ANSII mode (\" in \")."),
      canonical_entries = [("thm_class_comprehension", "Class Comprehension"), ("def_is_set", "Sethood Definition")]
    },
    {
      sym_id = "class_type",
      notation = { unicode = "Class", latex = "\\mathsf{Class}", ansii = "Class" },
      fixity = Fixity_Nullary,
      role = Role_TypeFormer {
        represented_type = ty_Class,
        off_by_one_note = "Nonstored.t in SML; expressions stored in Class_Expre",
        ast_constructor = "OpClass"
      },
      variant = MKTD1,
      page_target = DedicatedPersonalPage "symbols/class-type.html",
      short_title = ("Default Object Domain Type Class (" ^ nameMKTD1 ^ "-theory)"),
      formal_or_nl_def = ("Semantic domain of all classes (both sets and proper classes) in " ^ nameMKTD1 ^ "-theory. By Fact 1, Class is a semantic object and cannot be free or bound; by the Off-by-One rule, SML stores Class_Expre rather than Class."),
      canonical_entries = [("axm_discourse_non_empty", "Non-Emptiness"), ("def_universal_class", "Universal Class V")]
    },
    {
      sym_id = "kappa_comprehension",
      notation = { unicode = "{ x | \240\157\155\151 }", latex = "\\{ x \\mid \\varphi \\}", ansii = "{ x | phi }" },
      fixity = Fixity_EnclosingDelimiter { open_delim = "{", middle_delims = ["|"], close_delim = "}" },
      role = Role_Binder {
        is_primitive = true,
        bound_var_type = ty_Class,
        body_type = ty_Fm,
        result_type = ty_ClassTerm,
        ast_constructor = "HC (CpKappa (x, phi))"
      },
      variant = MKTD1,
      page_target = DualSymbolPage { page = "symbols/class-comprehension.html", pair_id = "{|}" },
      short_title = ("Class Comprehension Binder (" ^ nameMKTD1 ^ "-theory)"),
      formal_or_nl_def = ("Primitive class-forming binder {x : Class | phi(x)} (kappa-binder) in " ^ nameMKTD1 ^ "-theory. Binds a class variable x : Class (never Set) ranging over all classes."),
      canonical_entries = [("thm_class_comprehension", "thm_class_comprehension"), ("thm_class_comprehension_at_class", "thm_class_comprehension_at_class")]
    },
    {
      sym_id = "var_x_class",
      notation = { unicode = "x", latex = "x", ansii = "x" },
      fixity = Fixity_Nullary,
      role = Role_VariableToken {
        var_type = ty_Class
      },
      variant = MKTD1,
      page_target = AlphabetVariablePage { page = "symbols/variables.html", alphabet_group = "Latin" },
      short_title = "Object-Language Class Variable x",
      formal_or_nl_def = "Latin variable whose sort ('class variable') is derived compositionally from its type parameter Class.",
      canonical_entries = [("def_empty_set", "Binder x in {x | bot}")]
    },
    {
      sym_id = "var_phi_fm",
      notation = { unicode = "\240\157\155\151", latex = "\\boldsymbol{\\varphi}", ansii = "phi" },
      fixity = Fixity_Nullary,
      role = Role_VariableToken {
        var_type = ty_Fm
      },
      variant = MKTD1,
      page_target = AlphabetVariablePage { page = "symbols/formula-metavariables.html", alphabet_group = "Greek" },
      short_title = "Greek Formula Variable phi",
      formal_or_nl_def = "Greek variable whose sort ('formula variable') is derived compositionally from its type parameter Fm (= Bool.Expression).",
      canonical_entries = [("axm_prop_weakening", "axm_prop_weakening")]
    },
    {
      sym_id = "restrict_op",
      notation = { unicode = "Restrict", latex = "\\mathrm{Restrict}", ansii = "Restrict" },
      fixity = Fixity_FunctionalApp,
      role = Role_Operator {
        is_primitive = false,
        arg_types = [ty_Class, ty_Class],
        result_type = ty_Class,
        metalevel = Metalevel0_ObjectFormula,
        ast_constructor = "HC (CpSymbol (\"Restrict\", false, [F, A]))"
      },
      variant = MKTD1,
      page_target = DedicatedPersonalPage "symbols/restrict-op.html",
      short_title = ("Domain Restriction Operator Restrict(F, A) (" ^ nameMKTD1 ^ "-theory)"),
      formal_or_nl_def = "Conservative definition (def_domain_restriction): Restrict(F, A) = { z : Class | (z in F) /\\ (pr1(z) in A) }.",
      canonical_entries = [("def_domain_restriction", "def_domain_restriction"), ("thm_transfinite_recursion_equation", "thm_transfinite_recursion_equation")]
    },
    {
      sym_id = "transfinite_approx_pred",
      notation = { unicode = "TransfiniteApprox", latex = "\\mathrm{TransfiniteApprox}", ansii = "TransfiniteApprox" },
      fixity = Fixity_FunctionalApp,
      role = Role_Operator {
        is_primitive = false,
        arg_types = [ty_Class, ty_Class],
        result_type = ty_Bool,
        metalevel = Metalevel0_ObjectFormula,
        ast_constructor = "HP (TpSymbol (\"TransfiniteApprox\", false, [G, g]))"
      },
      variant = MKTD1,
      page_target = DedicatedPersonalPage "symbols/transfinite-approx-pred.html",
      short_title = ("Transfinite Recursion Ordinal Approximation Predicate (" ^ nameMKTD1 ^ "-theory)"),
      formal_or_nl_def = "Conservative definition (def_transfinite_approximation): TransfiniteApprox(G, g) <-> (g function) /\\ (Dom(g) in On) /\\ forall(B:Class) forall(X:Class) (((B in Dom(g)) /\\ (X = Restrict(g, B))) -> (g(B) = G(X))).",
      canonical_entries = [("def_transfinite_approximation", "def_transfinite_approximation"), ("thm_transfinite_approx_coherence", "thm_transfinite_approx_coherence")]
    },
    {
      sym_id = "transfinite_rec_op",
      notation = { unicode = "TransfiniteRec", latex = "\\mathrm{TransfiniteRec}", ansii = "TransfiniteRec" },
      fixity = Fixity_FunctionalApp,
      role = Role_Operator {
        is_primitive = false,
        arg_types = [ty_Class],
        result_type = ty_Class,
        metalevel = Metalevel0_ObjectFormula,
        ast_constructor = "HC (CpSymbol (\"TransfiniteRec\", false, [G]))"
      },
      variant = MKTD1,
      page_target = DedicatedPersonalPage "symbols/transfinite-rec-op.html",
      short_title = ("Canonical Transfinite Recursion Class-Function Graph Operator (" ^ nameMKTD1 ^ "-theory)"),
      formal_or_nl_def = "Conservative definition (def_transfinite_recursion_graph): TransfiniteRec(G) = U { g : Class | TransfiniteApprox(G, g) }.",
      canonical_entries = [("def_transfinite_recursion_graph", "def_transfinite_recursion_graph"), ("thm_transfinite_recursion_equation", "thm_transfinite_recursion_equation"), ("thm_transfinite_recursion_uniqueness", "thm_transfinite_recursion_uniqueness")]
    },
    {
      sym_id = "von_neumann_step_g_op",
      notation = { unicode = "VonNeumannStepG", latex = "\\mathrm{VonNeumannStepG}", ansii = "VonNeumannStepG" },
      fixity = Fixity_FunctionalApp,
      role = Role_Operator {
        is_primitive = false,
        arg_types = [ty_Class],
        result_type = ty_Class,
        metalevel = Metalevel0_ObjectFormula,
        ast_constructor = "HC (CpSymbol (\"VonNeumannStepG\", false, [f]))"
      },
      variant = MKTD1,
      page_target = DedicatedPersonalPage "symbols/von-neumann-step-g-op.html",
      short_title = ("Von Neumann Cumulative Hierarchy Transfinite Step Generator (" ^ nameMKTD1 ^ "-theory)"),
      formal_or_nl_def = "Conservative definition (def_von_neumann_step_generator): VonNeumannStepG(f) = U { Y : Class | exists(B:Class) ((B in Dom(f)) /\\ (Y = Pow(f(B)))) }.",
      canonical_entries = [("def_von_neumann_step_generator", "def_von_neumann_step_generator"), ("thm_von_neumann_hierarchy_by_transfinite_recursion", "thm_von_neumann_hierarchy_by_transfinite_recursion")]
    },
    {
      sym_id = "subst_var_op",
      notation = { unicode = "SubstVar", latex = "\\mathrm{SubstVar}", ansii = "SubstVar" },
      fixity = Fixity_FunctionalApp,
      role = Role_Operator {
        is_primitive = false,
        arg_types = [ty_Class, ty_Class, ty_Class],
        result_type = ty_Class,
        metalevel = Metalevel0_ObjectFormula,
        ast_constructor = "HC (CpSymbol (\"SubstVar\", false, [t, x, v]))"
      },
      variant = MKTD1,
      page_target = DedicatedPersonalPage "symbols/subst-var-op.html",
      short_title = ("Reduced 3-Argument Object-Level Variable Substitution Operator SubstVar(t, x, v) (" ^ nameMKTD1 ^ "-theory)"),
      formal_or_nl_def = "Conservative definition (def_reduced_var_subst, FACTBOOK section 6 (substitution)): SubstVar(t, x, v) = { u : Class | (((v = x) /\\ (u in t)) \\/ ((~(v = x)) /\\ (u in v))) } taking (1) what is being substituted (t), (2) instead of what (x), and (3) where (v).",
      canonical_entries = [("def_reduced_var_subst", "def_reduced_var_subst"), ("thm_reduced_var_subst_laws", "thm_reduced_var_subst_laws")]
    }
  ]

  (* Decoupled MKTD3-system (Dependent Type Theory / Formulas-as-Types) index *)
  val mktd3_core_symbols : TypeExpr SymbolDef list = [
    {
      sym_id = "mktd3_in_type",
      notation = { unicode = "\226\136\136", latex = "\\in", ansii = " in " },
      fixity = Fixity_InfixBinary 50,
      role = Role_Operator {
        is_primitive = true,
        arg_types = [ty_Class, ty_Class],
        result_type = ty_Type,
        metalevel = Metalevel0_ObjectFormula,
        ast_constructor = "NBGCompiler.TIn (x, Y)"
      },
      variant = MKTD3,
      page_target = DedicatedPersonalPage "symbols/in-pred.html",
      short_title = ("Membership Proposition-as-Type Former (" ^ nameMKTD3 ^ "-theory)"),
      formal_or_nl_def = ("In " ^ nameMKTD3 ^ "-theory (Formulas-as-Types), (x in Y) is a Type inhabited by proof terms witnessing membership."),
      canonical_entries = [("MKTD3_library.html", (nameMKTD3 ^ "-system Library"))]
    },
    {
      sym_id = "mktd3_pi_binder",
      notation = { unicode = "\206\160", latex = "\\Pi", ansii = "Pi" },
      fixity = Fixity_BinderScope,
      role = Role_Binder {
        is_primitive = true,
        bound_var_type = ty_Class,
        body_type = ty_Type,
        result_type = ty_Type,
        ast_constructor = "NBGCompiler.TPi (x, A, B)"
      },
      variant = MKTD3,
      page_target = DedicatedPersonalPage "symbols/pi-binder.html",
      short_title = ("Dependent Product Type Former Pi (" ^ nameMKTD3 ^ "-theory)"),
      formal_or_nl_def = ("Primitive dependent product binder Pi(x : A), B(x) in " ^ nameMKTD3 ^ "-theory, inhabited by lambda abstractions Lam(x, body)."),
      canonical_entries = [("MKTD3_library.html", (nameMKTD3 ^ "-system Library"))]
    }
  ]

  (* Auto-generated type-qualified IFV and FFI symbols for the types actually in use in MKTD1 *)
  val generated_hygiene_symbols : TypeExpr SymbolDef list =
    instantiate_family_for_used_types type_qualifier_prefix family_IFV used_hygiene_types @
    instantiate_family_for_used_types type_qualifier_prefix family_FFI [ty_Fm, ty_ClassTerm]

  val mktd1_symbols : TypeExpr SymbolDef list =
    mktd1_core_symbols @ generated_hygiene_symbols

  val canonical_symbols : TypeExpr SymbolDef list =
    mktd1_symbols

  (* ----------------------------------------------------------------------- *)
  (* 10. Deterministic 4-Stage SML AST Constructor Naming Algebra            *)
  (*     (FACTBOOK section 9 (constructor naming))                *)
  (*     Computes Stage 1a (Cp<Stem>/Tp<Stem>), Stage 1b (CH<Stem>/HP<Stem>),*)
  (*     Stage 1c short (C<Stem>/EP<Stem>/F<Stem>), Stage 1c canonical       *)
  (*     (C<Stem>_<ArgTypes>_Class_Expression /                              *)
  (*      F<Stem>_<ArgTypes>_Truth_Expression), Stage 2 (<Stem>Term), and    *)
  (*     the Isabelle/HOL4-style Formation Rule judgement from datatypes.    *)
  (* ----------------------------------------------------------------------- *)
  datatype ASTSortFamily =
      Sort_Class
    | Sort_Truth
    | Sort_Stmt
    | Sort_Theory
    | Sort_Ctx
    | Sort_Prf

  type FourStageConstructors = {
    stage1a_pattern   : string,
    stage1b_expre     : string,
    stage1c_short     : string,
    stage1c_canonical : string,
    stage2_reflected  : string,
    sml_declarations  : string
  }

  fun type_token_for_ctor (TE_Expression (TE_Prim PT_Class)) = "Class"
    | type_token_for_ctor (TE_Prim PT_Class)                 = "Class"
    | type_token_for_ctor (TE_Expression (TE_Prim PT_Bool))  = "Truth"
    | type_token_for_ctor (TE_Prim PT_Bool)                  = "Truth"
    | type_token_for_ctor (TE_Prim PT_Variable)              = "Variable"
    | type_token_for_ctor (TE_Prim PT_Ctx)                   = "Ctx"
    | type_token_for_ctor (TE_Prim PT_Theory)                = "Theory"
    | type_token_for_ctor (TE_Prim PT_Stmt)                  = "Stmt"
    | type_token_for_ctor (TE_Prim PT_Prf)                   = "Prf"
    | type_token_for_ctor (TE_Prim PT_Type)                  = "Type"
    | type_token_for_ctor (TE_PolyParam s)                   = s
    | type_token_for_ctor _                                  = "Composite"

  fun derive_four_stage_constructors
        (sort_fam : ASTSortFamily)
        (stem     : string)
        (arg_tys  : TypeExpr list) : FourStageConstructors =
    let
      val (p_pref, h_pref, h_inj, c_pref, e_inj, res_tok, res_sort_str, ex_sort_str, p_sort_str) =
        case sort_fam of
            Sort_Class  => ("Cp", "CH", "HC", "C", "CEInject", "Class", "Class.Expression", "Class.Expre", "Class_p")
          | Sort_Truth  => ("Tp", "HP", "HP", "F", "Fm_id o EInject", "Truth", "Truth.Expression", "Truth.Expre", "Truth_p")
          | Sort_Stmt   => ("Ap", "HA", "HA", "S", "EInject", "Stmt", "Stmt.Expression", "Stmt.Expre", "Stmt_p")
          | Sort_Theory => ("Ip", "HI", "HI", "I", "EInject", "Theory", "Theory.Expression", "Theory.Expre", "Theory_p")
          | Sort_Ctx    => ("Lp", "HL", "HL", "X", "EInject", "Ctx", "Ctx.Expression", "Ctx.Expre", "Ctx_p")
          | Sort_Prf    => ("P",  "HPrf", "HPrf", "Prf", "EInject", "Prf", "Prf.Expression", "Prf.Expre", "Prf_p")
      val s1a = p_pref ^ stem
      val s1b = h_pref ^ stem
      val s1c_short = c_pref ^ stem
      val arg_toks = List.map type_token_for_ctor arg_tys
      val arg_mid =
        case arg_toks of
            [] => ""
          | ts => "_" ^ String.concatWith "_" ts
      val s1c_canon = c_pref ^ stem ^ arg_mid ^ "_" ^ res_tok ^ "_Expression"
      val s2 = stem ^ "Term"
      val is_nullary = List.null arg_tys
      val sml_decls =
        if is_nullary then
          "val " ^ s1b ^ " : " ^ ex_sort_str ^ " = " ^ h_inj ^ " " ^ s1a ^ ";\n" ^
          "val " ^ s1c_short ^ " : " ^ res_sort_str ^ " = " ^ e_inj ^ " " ^ s1b ^ ";\n" ^
          "val " ^ s1c_canon ^ " : " ^ res_sort_str ^ " = " ^ s1c_short ^ ";\n"
        else
          "val " ^ s1b ^ " = " ^ h_inj ^ " o " ^ s1a ^ ";\n" ^
          "val " ^ s1c_short ^ " = (" ^ e_inj ^ ") o " ^ s1b ^ ";\n" ^
          "val " ^ s1c_canon ^ " = " ^ s1c_short ^ ";\n"
    in
      {
        stage1a_pattern   = s1a,
        stage1b_expre     = s1b,
        stage1c_short     = s1c_short,
        stage1c_canonical = s1c_canon,
        stage2_reflected  = s2,
        sml_declarations  = sml_decls
      }
    end

  (* ----------------------------------------------------------------------- *)
  (* 11. The Seven Mathematical Points of View                               *)
  (*     (FACTBOOK section 10 (points of view))                  *)
  (* ----------------------------------------------------------------------- *)
  datatype MathematicalPointOfView =
      POV1_PureClassOntology
    | POV2_ConglomeratePredicateType
    | POV3_InternalDependentTypeModel
    | POV4_ConstructivePropositionsAsTypes
    | POV5_SMLFunctorialExpressionTower
    | POV6_CombinatorialWireBoxGraph
    | POV7_InternalizedGoedelReflection

  val all_seven_points_of_view : MathematicalPointOfView list = [
    POV1_PureClassOntology,
    POV2_ConglomeratePredicateType,
    POV3_InternalDependentTypeModel,
    POV4_ConstructivePropositionsAsTypes,
    POV5_SMLFunctorialExpressionTower,
    POV6_CombinatorialWireBoxGraph,
    POV7_InternalizedGoedelReflection
  ]

  fun point_of_view_title POV1_PureClassOntology =
        ("View 1: Pure Class-Ontological View (" ^ nameMKTD1 ^ "-theory at Metalevel 0)")
    | point_of_view_title POV2_ConglomeratePredicateType =
        "View 2: Conglomerate / Predicate-on-Classes Type View (Huge_Col : Class -> Bool)"
    | point_of_view_title POV3_InternalDependentTypeModel =
        "View 3: Internalized Set-Theoretic Dependent Type Model View (Sigma(B), PiModel(B), V_alpha, U = V_{U inter On})"
    | point_of_view_title POV4_ConstructivePropositionsAsTypes =
        ("View 4: Constructive Curry-Howard Propositions-as-Types View (" ^ nameMKTD3 ^ "-system / " ^ nameMKTD3 ^ "-theory)")
    | point_of_view_title POV5_SMLFunctorialExpressionTower =
        "View 5: SML Metalanguage Off-by-One Functorial Tower View (Nonstored.t -> .Expre -> .Expression -> .Expression.Expression)"
    | point_of_view_title POV6_CombinatorialWireBoxGraph =
        "View 6: Combinatorial Wire-and-Box Syntax View (Vereschagin & Shen WireBoxSchema)"
    | point_of_view_title POV7_InternalizedGoedelReflection =
        "View 7: Self-Referential Internalized Metatheory View (Enc, Dec, SubstVar(t,x,v), T vs. F)"

  fun interpret_typing_in_view (pov : MathematicalPointOfView) (term_str : string, ty_str : string) : string =
    case pov of
        POV1_PureClassOntology =>
          "(" ^ term_str ^ " in " ^ ty_str ^ (")  [Class membership in " ^ nameMKTD1 ^ "-theory; sets satisfy (x in V)]")
      | POV2_ConglomeratePredicateType =>
          ty_str ^ "(" ^ term_str ^ ") : Bool  [Conglomerate predicate TyPredicate : Class -> Bool]"
      | POV3_InternalDependentTypeModel =>
          "(" ^ term_str ^ " in " ^ ty_str ^ ")  [Internal family model membership in Sigma(B) / PiModel(B) / V_{U inter On}]"
      | POV4_ConstructivePropositionsAsTypes =>
          "(" ^ term_str ^ " : " ^ ty_str ^ (")  [Proof term inhabitation in " ^ nameMKTD3 ^ "-theory]")
      | POV5_SMLFunctorialExpressionTower =>
          "(" ^ term_str ^ " :: " ^ ty_str ^ ".Expression)  [SML AST value in MAKE functor tower over Nonstored.t]"
      | POV6_CombinatorialWireBoxGraph =>
          "to_wire_box_schema(" ^ term_str ^ ") : " ^ ty_str ^ " WireBoxSchema  [Bound-variable-free wire-and-box graph]"
      | POV7_InternalizedGoedelReflection =>
          "(Enc(" ^ term_str ^ ") in Code_" ^ ty_str ^ ")  [Goedel-Dunaev coded syntax set inside V]"

end;
