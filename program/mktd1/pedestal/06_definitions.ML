(**
  program/mktd1/pedestal/06_definitions.ML
**)

signature PEDESTAL_DEFINITIONS =
sig
  type def_cert
  exception PedestalDefinitionError of string

  val new_pred_definition :
    {
      name : string,
      params : Variable list,
      extra_bound : Variable list,
      lhs : Class.Expression list -> Truth.Expression,
      rhs : Class.Expression list -> Variable list -> Truth.Expression
    } -> def_cert

  val new_class_definition :
    {
      name : string,
      params : Variable list,
      extra_bound : Variable list,
      lhs : Class.Expression list -> Class.Expression,
      rhs : Class.Expression list -> Variable list -> Class.Expression
    } -> def_cert

  val new_membership_class_definition :
    {
      name : string,
      params : Variable list,
      elem_var : Variable,
      extra_bound : Variable list,
      lhs_class : Class.Expression list -> Class.Expression,
      rhs : Class.Expression list -> Class.Expression -> Variable list -> Truth.Expression
    } -> def_cert

  val new_general_definition :
    {
      name : string,
      bound_vars : Variable list,
      body : Variable list -> Truth.Expression
    } -> def_cert

  (* names whose GeneralDef body is an unchecked postulate (see new_general_definition) *)
  val general_definition_allowlist : string list
  val register_alias : string -> def_cert -> def_cert
  (* true for a name registered by register_alias (a second name of an existing definition) *)
  val is_alias : string -> bool
  (* the name under which the definition was made; the name itself if it is no alias *)
  val canonical_name : string -> string
  val lookup_cert : string -> def_cert
  val def_unchecked_assumption : def_cert -> string option
  val def_name : def_cert -> string
  val def_named_head : def_cert -> PrintOccurrence.symbol option
  val def_arity : def_cert -> int
  (* the symbol of an ordinary definition and the symbol applied to class terms, one for each parameter *)
  val def_symbol_at : def_cert -> Class.Expression list -> string * Large.Obj.Expression
  val def_total_bound : def_cert -> int
  val def_is_predicate : def_cert -> bool
  val def_formula : def_cert -> Truth.Expression
  (* [WHY] Read-only accessor for derived-proof generators (mktd1/library/def_generators.ML):
     the canonical instantiation variables params @ [elem_var] @ extra_bound, in the
     exact order expected by def_stmt / PPedestalDef_prf.  Exposes no other way to make a cert. *)
  val def_vars : def_cert -> Variable list
  (* All variable names, including internal binders, in ordinary definition syntax. *)
  val def_used_vars : def_cert -> Variable list
  val def_stmt : def_cert -> Variable list -> Stmt.Expression
  val lookup_formula : string -> Truth.Expression
  val lookup_stmt : string -> Variable list -> Stmt.Expression
  (* the bound variables of a registered definition, in the order def_stmt uses them;
     PedestalDefByName name (lookup_vars name) states exactly lookup_formula name *)
  val lookup_vars : string -> Variable list
  val is_registered : string -> bool
  val is_object_level_class0 : Class.Expression -> bool
  val is_object_level_fm0 : Truth.Expression -> bool
  val is_schematic_level_fm0 : (Variable -> bool) -> Truth.Expression -> bool
  val is_schematic_level_class0 : (Variable -> bool) -> Class.Expression -> bool
  (* free variables of a formula / class term (complete on Fm_0 / Class_0); used by the
     instance guard for eigenvariable names (07_theorems.ML, #8237) *)
  val free_vars_fm : Truth.Expression -> Variable list
  val free_vars_cl : Class.Expression -> Variable list
  (* the free variables of the sorts Class and Truth, with their sorts *)
  val free_objects_fm : Truth.Expression -> TyVariable list
  (* the free variables of sorts Fm, Class.Expression, Ctx and Theory of a statement; raises
     PedestalDefinitionError outside the fragment admitted by Omnis and Credo (#8239) *)
  val free_codes_stmt : Stmt.Expression -> Variable list
  (* restriction R on let and explicit substitution (fragment L_R, #8260); raise
     PedestalDefinitionError outside L_R *)
  val lr_fm : Truth.Expression -> unit
  val lr_cl : Class.Expression -> unit
  val lr_lo : Large.Obj.Expression -> unit
  val lr_ctx : Ctx.Expression -> unit
  val lr_fcode : Truth.Expression expression -> unit
  val def_count : unit -> int
  val list_registered_names : unit -> string list

  (* [WHY] D11 option 2: defined binders.  A binder definition gives a
     name, the canonical bound variable x, a body variable P standing for the body, the auxiliary
     bound variables of the right-hand side, and the right-hand side delta (a formula for a
     formula binder TpBinder, a class term for a class binder CpBinder).  In delta the body occurs
     as P (the body at the x bound at that place) or as P[t/x] (ESubst (P, t, x)).  The pedestal rule
     BinderDef (07_theorems.ML) instantiates  B x.phi <-> delta[phi/P]  (or  = ). *)
  type binder_cert
  val new_formula_binder_definition :
    { name : string, symbol : string, var : Variable, body_var : Variable,
      aux_bound : Variable list, rhs : Truth.Expression } -> binder_cert
  val new_class_binder_definition :
    { name : string, symbol : string, var : Variable, body_var : Variable,
      aux_bound : Variable list, rhs : Class.Expression } -> binder_cert
  (* As for predicates and operators, a binder definition has a name (def_description_binder) and
     defines a symbol (Description, the string carried by TpBinder / CpBinder).  The functions
     below take the definition name, except is_binder_symbol. *)
  val is_binder_symbol : string -> bool
  val is_binder_definition : string -> bool
  val binder_symbol : string -> string
  val binder_is_class : string -> bool
  (* the canonical bound variable and auxiliary bound variables *)
  val binder_vars : string -> Variable * Variable list
  (* the canonical right-hand side, with the body variable *)
  val binder_body_var : string -> Variable
  val binder_rhs_formula : string -> Truth.Expression option
  val binder_rhs_class : string -> Class.Expression option
  (* binder_formula name x phi aux = the defining formula  B x.phi <-> delta  or  B x.phi = delta;
     raises PedestalDefinitionError when the instance would capture a variable *)
  val binder_formula : string -> Variable -> Truth.Expression -> Variable list -> Truth.Expression
  (* the definition as registered, with the body variable P (for display only) *)
  val binder_canonical_formula : string -> Truth.Expression
  (* the definition name of a binder symbol *)
  val binder_definition_of_symbol : string -> string option
  val list_binder_names : unit -> string list
end;

structure PedestalDefinitions :> PEDESTAL_DEFINITIONS =
struct
  exception PedestalDefinitionError of string

  datatype def_kind =
      PredDef of {
        params : Variable list,
        extra_bound : Variable list,
        lhs : Truth.Expression,
        rhs : Truth.Expression
      }
    | ClassDef of {
        params : Variable list,
        extra_bound : Variable list,
        lhs : Class.Expression,
        rhs : Class.Expression
      }
    | MembershipClassDef of {
        params : Variable list,
        elem_var : Variable,
        extra_bound : Variable list,
        lhs_class : Class.Expression,
        rhs : Truth.Expression
      }
    | GeneralDef of {
        bound_vars : Variable list,
        body : Variable list -> Truth.Expression
      }

  type def_cert = {
    name : string,
    unchecked_assumption : string option,
    kind : def_kind
  }

  (* The definitions, the newest one first, and the same entries by their names and by the symbols that they define.
     [WHY] SOUNDNESS: enter is the only function that writes here, and an entry is compared as before; the hash only says where to look.
     A symbol is entered first: if the program is interrupted in between, the symbol counts as defined and never gets a definition.
     [WHY] SOUNDNESS (GitHub #317): enter tests that the name and the symbol are new, and holds a lock from the test to the last entry. When
     only its callers tested this, two threads could both pass the test, and one symbol was defined as true and as false. So the test here is
     the one that counts, also after a callback of the caller has made a definition. Threads are an addition of Poly/ML; Standard ML without
     them needs no lock.
     [WHY] An index: every formula of a new definition asks for each of its symbols. With a list alone, the search was
     80% of the time of a proof on codes, which makes thousands of definitions (GitHub #38). *)
  type definition_index = (string * def_cert) list Array.array
  val registry : (string * def_cert) list ref = ref []
  val by_name : definition_index = Array.array (65536, [])
  val by_pred_symbol : definition_index = Array.array (65536, [])
  val by_class_symbol : definition_index = Array.array (65536, [])
  fun index_slot (s: string) : int = CharVector.foldl (fn (c, h) => (h * 31 + Char.ord c) mod 65536) 0 s
  fun entries_at (index: definition_index) (s: string) = Array.sub (index, index_slot s)
  local val lock = Thread.Mutex.mutex () in
    fun alone (f: unit -> unit) : unit = ThreadLib.protect lock f ()  (* f must not call alone *)
  end
  (* the symbol that a certificate defines, with the index of its kind *)
  fun symbol_entry (cert: def_cert) : (definition_index * string) option =
    let
      fun operator (EInject (HC (CpSymbol (sym, _, _)))) = SOME (by_class_symbol, sym)
        | operator _ = raise PedestalDefinitionError ("Definition '" ^ #name cert ^ "' defines no symbol.")
    in
      case #kind cert of
          PredDef {lhs = EInject (HP (TpSymbol (sym, _, _))), ...} => SOME (by_pred_symbol, sym)
        | PredDef _ => raise PedestalDefinitionError ("Definition '" ^ #name cert ^ "' defines no symbol.")
        | ClassDef {lhs, ...} => operator lhs
        | MembershipClassDef {lhs_class, ...} => operator lhs_class
        | GeneralDef _ => NONE
    end
  (* alias: only the name is new; the certificate defines the symbol of an earlier one, in the same way *)
  fun enter {alias: bool} (name: string, cert: def_cert) : unit =
    let
      val symbol = symbol_entry cert
      fun add (index, key) = Array.update (index, index_slot key, (name, cert) :: entries_at index key)
      fun taken (index, key) = List.exists (fn (_, c) => symbol_entry c = symbol) (entries_at index key)
    in
      alone (fn () =>
        (if List.exists (fn (n, _) => n = name) (entries_at by_name name)
         then raise PedestalDefinitionError ("Symbol/definition '" ^ name ^ "' is already registered.") else ();
         case symbol of
             NONE => ()
           | SOME s => if taken s andalso not alias
                       then raise PedestalDefinitionError ("The symbol '" ^ #2 s ^ "' of '" ^ name ^ "' is already defined.")
                       else add s;
         add (by_name, name);
         registry := (name, cert) :: !registry))
    end

  datatype binder_rhs = BinderFormula of Truth.Expression | BinderClass of Class.Expression
  type binder_cert = {
    name : string,
    symbol : string,
    var : Variable,
    body_var : Variable,
    aux_bound : Variable list,
    rhs : binder_rhs
  }
  val binder_registry : (string * binder_cert) list ref = ref []
  fun is_binder_symbol (sym : string) : bool =
    List.exists (fn (_, c : binder_cert) => #symbol c = sym) (!binder_registry)
  fun is_binder_definition (name : string) : bool =
    List.exists (fn (n, _) => n = name) (!binder_registry)

  fun mem_var (v: Variable) (vs: Variable list) : bool =
    List.exists (fn w => Variable_eq v w) vs

  fun dedup_vars ([] : Variable list) : Variable list = []
    | dedup_vars (v :: vs) =
        if mem_var v vs then dedup_vars vs else v :: dedup_vars vs

  fun has_dup_vars ([] : Variable list) : bool = false
    | has_dup_vars (v :: vs) =
        mem_var v vs orelse has_dup_vars vs

  fun lvar_to_var (v : Variable) : Variable = v

  fun has_dup_lvars (lvs: Variable list) : bool =
    has_dup_vars (List.map lvar_to_var lvs)

  (* [WHY] SOUNDNESS (#8567, #8568): a variable is a name and a sort, as in substitution (clean_rl, 04_subst.ML): a binder binds the
     occurrences of its own sort only, and the place of an occurrence says its sort. In  all x : Class. x  the formula variable x
     is free. When names alone were compared, the definition  E(x) <-> x  of a predicate of classes was accepted, and it
     proved False; so did the instance of [[phi]] at that formula, with a reserved eigenvariable for x (07_theorems.ML).
     A let or a substitution of a formula binds nothing here: 04_subst.ML gives its variable the sort Class. *)
  fun free_at (ty: Huge.Col.Expression) (bound: TyVariable list) (v: Variable) : TyVariable list =
    let val w = TyVariable_id (v, ty) in if List.exists (fn u => u = w) bound then [] else [w] end
  fun is_object_sort ty = ty = TClass orelse ty = TTruth
  (* [WHY] The type of a code variable may be computed, as in  all t : A.Expression , so its place
     does not say it exactly: every binder of the name binds it, except one of sort Class or Truth. *)
  fun free_code ty (bound: TyVariable list) (v: Variable) : TyVariable list =
    if List.exists (fn TyVariable_id (w, u) => Variable_eq v w andalso not (is_object_sort u)) bound then [] else [TyVariable_id (v, ty)]

  (* the binders inside a let or a substitution of the value va for b *)
  fun bind_value (va: Large.Obj.Expression) (b: Variable) (bound: TyVariable list) : TyVariable list =
    case va of
        EInject (HLO (VClass _)) => TyVariable_id (b, TClass) :: bound
      | EInject (HLO (VTruth _)) => bound
      | _ => TyVariable_id (b, typeof va) :: bound

  fun free_vars_class (bound: TyVariable list) (t: Class.Expression) : TyVariable list =
    case t of
        EVar v => free_at TClass bound v
      | EInject (HC hc) =>
          (case hc of
               CpKappa (Fm_TyBound_id (TyBound_id (b, phi))) =>
                 free_vars_truth (b :: bound) phi
             | CpEps (Fm_TyBound_id (TyBound_id (b, phi))) =>
                 free_vars_truth (b :: bound) phi
             | CpEpsClass (Fm_TyBound_id (TyBound_id (b, phi))) =>
                 free_vars_truth (b :: bound) phi
             | CpBinder (_, Fm_TyBound_id (TyBound_id (b, phi))) =>
                 free_vars_truth (b :: bound) phi
             | CpSymbol (_, _, vals) =>
                 List.concat (List.map (free_vars_lo bound) vals)
             | CpEnc va => free_vars_lo bound va
             | CpFV t' => free_vars_term bound t'
             | CpCtxFV c => free_vars_ctx bound c)
      | EIf (p, a, b) =>
          free_vars_truth bound p @ free_vars_class bound a @ free_vars_class bound b
      | ESubst (ct, va, b) => free_vars_lo bound va @ free_vars_class (bind_value va b bound) ct
      | ELet (ct, va, b) => free_vars_lo bound va @ free_vars_class (bind_value va b bound) ct
      (* [WHY] #8112: a variable directly under an antiquotation, or free in a
         quoted class term, is a free occurrence; before 2026-11-28 these returned [] *)
      | EAnti u => free_vars_ccode bound u
      | _ => []

  and free_vars_truth (bound: TyVariable list) (f: Truth.Expression) : TyVariable list =
    case f of
        EVar v => free_at TTruth bound v
      | EInject (HP hp) =>
          (case hp of
               TpBot => []
             | TpTop => []
             | TpNeg p => free_vars_truth bound p
             | TpImpl (p, q) => free_vars_truth bound p @ free_vars_truth bound q
             | TpIff (p, q) => free_vars_truth bound p @ free_vars_truth bound q
             | TpConj ps => List.concat (List.map (free_vars_truth bound) ps)
             | TpDisj ps => List.concat (List.map (free_vars_truth bound) ps)
             | TpFora (Fm_TyBound_id (TyBound_id (b, p))) =>
                 free_vars_truth (b :: bound) p
             | TpExis (Fm_TyBound_id (TyBound_id (b, p))) =>
                 free_vars_truth (b :: bound) p
             | TpBinder (_, Fm_TyBound_id (TyBound_id (b, p))) =>
                 free_vars_truth (b :: bound) p
             | TpIn (a, b) => free_vars_class bound a @ free_vars_class bound b
             | TpSymbol (_, _, vals) =>
                 List.concat (List.map (free_vars_lo bound) vals)
             (* [WHY] #8112: the context and the formula of a Holds statement *)
             | TpHolds (EVar v) => free_code TStmt bound v
             (* #8239: and its theory, when that is a variable *)
             | TpHolds (EInject (HA (ApStmt (th, ctx, fe)))) =>
                 (case th of
                      EVar v => free_code TTheory bound v
                    | _ => [])
                 @ free_vars_ctx bound ctx
                 @ free_vars_fcode bound fe  (* D1 (PLAN_7): every slot is a formula code *)
             | TpHolds _ => []
             | TpFFI (t1, t2, _) => free_vars_term bound t1 @ free_vars_term bound t2
             | TpIFV (_, t) => free_vars_term bound t
             | TpCtxIFV (_, va) => free_vars_lo bound va)
      | EIf (p, q, r) =>
          free_vars_truth bound p @ free_vars_truth bound q @ free_vars_truth bound r
      | EAnti u => free_vars_fcode bound u
      | ESubst (p, va, b) => free_vars_lo bound va @ free_vars_truth (bind_value va b bound) p
      | ELet (p, va, b) => free_vars_lo bound va @ free_vars_truth (bind_value va b bound) p
      | _ => []

  (* [WHY] #8574: the codes, values and syntactic arguments below are the forms that the fragment L_R admits (lr_fcode, lr_lo_in,
     lr_term, lr_ctx_in). A form that is not walked here hides its variables from no_cross, so that an explicit substitution
     crosses a quotation in which its variable occurs free. So a new form of L_R needs a clause here too. *)
  and free_vars_fcode (bound: TyVariable list) (u: Truth.Expression expression) : TyVariable list =
    case u of
        EVar v => free_code TTruth_Expression bound v
      | EInject (HQuote f) => free_vars_truth bound f
      | EIf (p, a, b) => free_vars_truth bound p @ free_vars_fcode bound a @ free_vars_fcode bound b
      | ESubst (a, va, x) => free_vars_lo bound va @ free_vars_fcode (bind_value va x bound) a
      | ELet (a, va, x) => free_vars_lo bound va @ free_vars_fcode (bind_value va x bound) a
      | _ => []

  and free_vars_ccode (bound: TyVariable list) (u: Class.Expression expression) : TyVariable list =
    case u of
        EVar v => free_code TClass_Expression bound v
      | EInject (HQuote t) => free_vars_class bound t
      | EIf (p, a, b) => free_vars_truth bound p @ free_vars_ccode bound a @ free_vars_ccode bound b
      | ESubst (a, va, x) => free_vars_lo bound va @ free_vars_ccode (bind_value va x bound) a
      | ELet (a, va, x) => free_vars_lo bound va @ free_vars_ccode (bind_value va x bound) a
      | _ => []

  and free_vars_lo (bound: TyVariable list) (va: Large.Obj.Expression) : TyVariable list =
    case va of
        EInject (HLO (VClass c)) => free_vars_class bound c
      | EInject (HLO (VTruth p)) => free_vars_truth bound p
      | EInject (HLO (VClass_Expression ce)) => free_vars_ccode bound ce
      | EInject (HLO (VTruth_Expression fe)) => free_vars_fcode bound fe
      | EInject (HLO (VSmall_Obj (EInject (HSO (SDpCtx c))))) => free_vars_ctx bound c
      | EInject (HLO (VTheory (EVar v))) => free_code TTheory bound v
      | _ => []

  and free_vars_term (bound: TyVariable list) (t: Large.Term.Expression) : TyVariable list =
    case t of
        EInject (HLT (VTruth fe)) => free_vars_fcode bound fe
      | EInject (HLT (VClass ce)) => free_vars_ccode bound ce
      | _ => []

  and free_vars_ctx (bound: TyVariable list) (c: Ctx.Expression) : TyVariable list =
    case c of
        EVar v => free_code TCtx bound v
      | EAnti (EVar v) => free_code TCtx bound v
      | EInject (HX (XCtx hyps)) => List.concat (List.map (free_vars_fcode bound) hyps)
      | _ => []

  fun names_of (vs: TyVariable list) : Variable list = dedup_vars (List.map (fn TyVariable_id (v, _) => v) vs)
  val free_objects_fm : Truth.Expression -> TyVariable list =
    List.filter (fn TyVariable_id (_, ty) => is_object_sort ty) o free_vars_truth []
  fun free_vars_fm (f: Truth.Expression) : Variable list = names_of (free_vars_truth [] f)

  (* [WHY] SOUNDNESS (PLAN_9 sections 2.9.1 and 4, #8239): (F, [] |- Holds(S)) speaks about every
     value of the free code variables of S, so a derivation of S must stay one under every instance
     (docs/reference/models/mktd1_model.tex, lemma "Instances of a plain derivation"). The lemma covers free
     variables of sorts Fm, Class.Expression, Ctx and Theory. It fails for the sorts Variable and
     Type: a step may use that a generic name differs from another name. This traversal is a
     whitelist. It returns the free variables of the four sorts and raises an error for a free
     variable of sort Variable or Type, for a node whose variables it cannot see (a computed
     antiquotation, FV, Enc, FFI, IFV, ...), and for one name used at two sorts: an EVar carries
     no sort, so a binder of that name would bind both uses. env lists the binders with their
     types, uses the free occurrences with their sorts; TClass stands for all object sorts. *)
  fun free_codes_stmt (s: Stmt.Expression) : Variable list =
    let
      fun refuse why = raise PedestalDefinitionError ("a statement inside Holds " ^ why ^ " (#8239)")
      val uses = ref []
      val code_sorts = [TTruth_Expression, TClass_Expression, TCtx, TTheory]
      val syntax_sorts = TVariable :: TType :: code_sorts
      fun mem_ty ty tys = List.exists (fn u => u = ty) tys
      fun bound_type env v = List.find (fn (w, _) => Variable_eq v w) env
      fun bound_at ty env v =
        case bound_type env v of SOME (_, u) => u = ty | NONE => false
      (* a name is literal, or a bound variable of sort Variable *)
      fun name env (IVariable_t n) =
        case n of
          EInject (IName_Expre (HS _)) => ()
        | EVar v => if bound_at TVariable env v then name env v
                    else refuse "has a free variable of sort Variable"
        | _ => refuse "has a computed variable name"
      fun use ty v =
        if List.exists (fn (w, u) => Variable_eq v w andalso u <> ty) (!uses)
        then refuse "uses one name at two sorts"
        else uses := (v, ty) :: !uses
      fun object env v =
        (name env v;
         case bound_type env v of
           SOME (_, ty) => if mem_ty ty syntax_sorts then refuse "uses a bound syntax variable as an object" else ()
         | NONE => use TClass v)
      fun code ty env v =
        (name env v;
         case bound_type env v of
           SOME (_, u) => if u = ty then () else refuse "uses a bound variable at another sort"
         | NONE => use ty v)
      fun annotation env ty =
        if mem_ty ty (TClass :: TSet :: TFamily :: TTruth :: syntax_sorts) then ()
        else case ty of
          EVar a => if bound_at TType env a then () else refuse "has a free variable of sort Type"
        | EAnti (EVar a) => if bound_at TType env a then () else refuse "has a free variable of sort Type"
        | _ => refuse "has a type annotation whose variables are not checked"
      fun bind env (x, ty) = (name env x; annotation env ty; (x, ty) :: env)
      fun binder env (Fm_TyBound_id (TyBound_id (TyVariable_id b, p))) = fm (bind env b) p
      (* let and explicit substitution: the bound variable is an object variable *)
      and local_env env (va, b) =
        case va of
          EInject (HLO (VClass c)) => (class env c; bind env (b, TClass))
        | EInject (HLO (VTruth p)) => (fm env p; bind env (b, TTruth))
        | _ => refuse "binds a syntax variable by let or substitution"
      and value env va =
        case va of
          EInject (HLO (VClass c)) => class env c
        | EInject (HLO (VTruth p)) => fm env p
        | _ => refuse "applies a symbol to an argument that is not a class or a formula"
      and class env t =
        case t of
          EVar v => object env v
        | EInject (HC hc) =>
            (case hc of
               CpKappa b => binder env b
             | CpEps b => binder env b
             | CpEpsClass b => binder env b
             | CpBinder (_, b) => binder env b
             | CpSymbol (_, _, vals) => List.app (value env) vals
             | _ => refuse "contains FV, CtxFV or Enc")
        | EIf (p, a, b) => (fm env p; class env a; class env b)
        | ESubst (c, va, b) => class (local_env env (va, b)) c
        | ELet (c, va, b) => class (local_env env (va, b)) c
        | EAnti (EVar v) => code TClass_Expression env v
        | _ => refuse "contains a class term whose variables are not checked"
      and fm env f =
        case f of
          EVar v => object env v
        | EInject (HP hp) =>
            (case hp of
               TpBot => ()
             | TpTop => ()
             | TpNeg p => fm env p
             | TpImpl (p, q) => (fm env p; fm env q)
             | TpIff (p, q) => (fm env p; fm env q)
             | TpConj ps => List.app (fm env) ps
             | TpDisj ps => List.app (fm env) ps
             | TpFora b => binder env b
             | TpExis b => binder env b
             | TpBinder (_, b) => binder env b
             | TpIn (a, b) => (class env a; class env b)
             | TpSymbol (_, _, vals) => List.app (value env) vals
             | TpHolds st => stmt env st
             | _ => refuse "contains FFI, IFV or CtxIFV")
        | EIf (p, q, r) => (fm env p; fm env q; fm env r)
        | ESubst (p, va, b) => fm (local_env env (va, b)) p
        | ELet (p, va, b) => fm (local_env env (va, b)) p
        | EAnti (EVar v) => code TTruth_Expression env v
        | _ => refuse "contains a formula whose variables are not checked"
      and slot env u =
        case u of
          EVar v => code TTruth_Expression env v
        | EInject (HQuote f) => fm env f
        | _ => refuse "contains a computed formula code"
      and stmt env st =
        case st of
          EInject (HA (ApStmt (th, ctx, u))) =>
            ((case th of
                EVar v => code TTheory env v
              | EInject (HI _) => ()
              | _ => refuse "contains a computed theory");
             (case ctx of
                EVar v => code TCtx env v
              | EInject (HX (XCtx l)) => List.app (slot env) l
              | _ => refuse "contains a computed context");
             slot env u)
        | _ => refuse "is not given literally"
      val _ = stmt [] s
    in
      dedup_vars (List.map #1 (List.filter (fn (_, ty) => mem_ty ty code_sorts) (!uses)))
    end
  fun free_vars_cl (t: Class.Expression) : Variable list = names_of (free_vars_class [] t)

  (* Two-level stratification guard (FACTBOOK section 6, strata):
     Verifies that an object-level class term or formula in Fm_0 (the pure
     set/class language of T and F) contains no reflective node: reflection,
     valuation, or syntactic side-condition nodes (TpHolds, TpFFI, TpIFV,
     TpCtxIFV, EAnti, CpFV, CpCtxFV, CpEnc). Enforced on all
     object-level definitions and on the axioms of class comprehension. *)
  fun level_class (code_ok: Variable -> bool) (bound: Variable list) (t: Class.Expression) : bool =
    case t of
        EVar _ => true
      | EInject (HC hc) =>
          (case hc of
             (* [WHY] D4: the binder payload is typed; comprehension, eps and iota are defined only
                for type Class, so another type is not object-level. *)
               CpKappa (Fm_TyBound_id (TyBound_id (TyVariable_id (w, bty), phi))) => bty = TClass andalso level_fm code_ok (w :: bound) phi
             | CpEps (Fm_TyBound_id (TyBound_id (TyVariable_id (w, bty), phi))) => bty = TClass andalso level_fm code_ok (w :: bound) phi
             | CpEpsClass (Fm_TyBound_id (TyBound_id (TyVariable_id (w, bty), phi))) => bty = TClass andalso level_fm code_ok (w :: bound) phi
             (* a defined binder is object-level when it is registered (D11 option 2) *)
             | CpBinder (name, Fm_TyBound_id (TyBound_id (TyVariable_id (w, bty), phi))) =>
                 bty = TClass andalso is_binder_symbol name andalso level_fm code_ok (w :: bound) phi
             | CpSymbol (_, _, vals) =>
                 List.all
                   (fn EInject (HLO (VClass c)) => level_class code_ok bound c
                     | EInject (HLO (VTruth p)) => level_fm code_ok bound p
                     | _ => false)
                   vals
             | _ => false)
      | EIf (p, a, b) =>
          level_fm code_ok bound p andalso level_class code_ok bound a andalso level_class code_ok bound b
      | ESubst (ct, EInject (HLO (VClass repl_c)), w) =>
          level_class code_ok bound repl_c andalso level_class code_ok (w :: bound) ct
      | ESubst (ct, EInject (HLO (VTruth repl_f)), w) =>
          level_fm code_ok bound repl_f andalso level_class code_ok (w :: bound) ct
      | ELet (ct, EInject (HLO (VClass repl_c)), w) =>
          level_class code_ok bound repl_c andalso level_class code_ok (w :: bound) ct
      | ELet (ct, EInject (HLO (VTruth repl_f)), w) =>
          level_fm code_ok bound repl_f andalso level_class code_ok (w :: bound) ct
      | EAnti (EVar v) => code_ok v andalso not (mem_var v bound)
      | _ => false

  and level_fm (code_ok: Variable -> bool) (bound: Variable list) (f: Truth.Expression) : bool =
    case f of
        EVar _ => true
      | EInject (HP hp) =>
          (case hp of
               TpBot => true
             | TpTop => true
             | TpNeg p => level_fm code_ok bound p
             | TpImpl (p, q) => level_fm code_ok bound p andalso level_fm code_ok bound q
             | TpIff (p, q) => level_fm code_ok bound p andalso level_fm code_ok bound q
             | TpConj ps => List.all (level_fm code_ok bound) ps
             | TpDisj ps => List.all (level_fm code_ok bound) ps
             | TpFora (Fm_TyBound_id (TyBound_id (TyVariable_id (w, _), p))) => level_fm code_ok (w :: bound) p
             | TpExis (Fm_TyBound_id (TyBound_id (TyVariable_id (w, _), p))) => level_fm code_ok (w :: bound) p
             | TpBinder (name, Fm_TyBound_id (TyBound_id (TyVariable_id (w, bty), p))) =>
                 bty = TClass andalso is_binder_symbol name andalso level_fm code_ok (w :: bound) p
             | TpIn (a, b) => level_class code_ok bound a andalso level_class code_ok bound b
             | TpSymbol (_, _, vals) =>
                 List.all
                   (fn EInject (HLO (VClass c)) => level_class code_ok bound c
                     | EInject (HLO (VTruth p)) => level_fm code_ok bound p
                     | _ => false)
                   vals
             | TpHolds _ => false
             | TpFFI _ => false
             | TpIFV _ => false
             | TpCtxIFV _ => false)
      | EIf (p, q, r) =>
          level_fm code_ok bound p andalso level_fm code_ok bound q andalso level_fm code_ok bound r
      | ESubst (p, EInject (HLO (VClass repl_c)), w) =>
          level_class code_ok bound repl_c andalso level_fm code_ok (w :: bound) p
      | ESubst (p, EInject (HLO (VTruth repl_f)), w) =>
          level_fm code_ok bound repl_f andalso level_fm code_ok (w :: bound) p
      | ELet (p, EInject (HLO (VClass repl_c)), w) =>
          level_class code_ok bound repl_c andalso level_fm code_ok (w :: bound) p
      | ELet (p, EInject (HLO (VTruth repl_f)), w) =>
          level_fm code_ok bound repl_f andalso level_fm code_ok (w :: bound) p
      | EAnti (EVar v) => code_ok v andalso not (mem_var v bound)
      | _ => false

  val is_object_level_class0 : Class.Expression -> bool = level_class (fn _ => false) []
  val is_object_level_fm0 : Truth.Expression -> bool = level_fm (fn _ => false) []
  (* [WHY] Fm_0+ (PLAN_9 section 1.4, #8239; mktd1_model.tex, "Schematic formulas"): the only
     reflective nodes are [[v]] with v free: no binder around it has the name v, whatever its sort.
     Then the value of the quotation at an R-assignment is a formula of Fm_0. With v bound inside,
     as in forall (psi : Fm). [[psi]], the value would keep the reflective node. The first
     argument says which v are admitted at the place where the formula is spliced (04_subst.ML). *)
  fun is_schematic_level_fm0 (code_ok: Variable -> bool) : Truth.Expression -> bool = level_fm code_ok []
  fun is_schematic_level_class0 (code_ok: Variable -> bool) : Class.Expression -> bool = level_class code_ok []

  (* [WHY] SOUNDNESS (#8260, closes the obligation of #8161; docs/reference/models/mktd1_model.tex,
     "Restriction R and the fragment L_R"): the valuation V(e, rho) is defined only on L_R. The
     walk below accepts an expression only when
     (1) every syntax-valued expression is a variable, a literal quotation, a literal context, a
         conditional or a let/substitution of these, and every antiquotation is [[v]] for a
         variable v or the quotation of an object-level tree;
     (2) a let or explicit substitution of a syntax variable binds it to a certified code, which
         denotes an object-level tree under every R-assignment (a variable, the quotation of a
         tree of Fm_0+ or Class_0+, or a conditional or let of certified codes), and an
         explicit substitution of x does not cross a quotation in which x occurs free.
     Binder type annotations are not walked: V never evaluates them. sv lists the variables
     bound by an explicit substitution around the current place. *)
  local
    fun lr_refuse why = raise PedestalDefinitionError ("outside the fragment L_R: " ^ why ^ " (#8260)")
    fun local_var (x, va) = TyVariable_id (x, typeof va)
    (* a binder hides the variables of its own sort only (free_at above); the test of a crossing compares names *)
    fun drop w sv = List.filter (fn v => v <> w) sv
    fun no_cross sv fvs =
      if List.exists (fn TyVariable_id (v, _) => mem_var v fvs) sv
      then lr_refuse "an explicit substitution crosses a quotation in which its variable occurs free"
      else ()
    fun splice_f (EVar _) = ()
      | splice_f (EInject (HQuote f)) =
          if is_object_level_fm0 f then () else lr_refuse "an antiquotation splices a reflective formula"
      | splice_f _ = lr_refuse "a computed antiquotation"
    fun splice_c (EVar _) = ()
      | splice_c (EInject (HQuote t)) =
          if is_object_level_class0 t then () else lr_refuse "an antiquotation splices a reflective class term"
      | splice_c _ = lr_refuse "a computed antiquotation"
    fun theory (EVar _) = ()
      | theory (EInject (HI _)) = ()
      | theory _ = lr_refuse "a computed theory"
  in
    fun lr_fm_in sv (f: Truth.Expression) : unit =
      case f of
        EVar _ => ()
      | EInject (HP hp) =>
          (case hp of
             TpBot => ()
           | TpTop => ()
           | TpNeg p => lr_fm_in sv p
           | TpImpl (p, q) => (lr_fm_in sv p; lr_fm_in sv q)
           | TpIff (p, q) => (lr_fm_in sv p; lr_fm_in sv q)
           | TpConj ps => List.app (lr_fm_in sv) ps
           | TpDisj ps => List.app (lr_fm_in sv) ps
           | TpFora b => lr_binder sv b
           | TpExis b => lr_binder sv b
           | TpBinder (_, b) => lr_binder sv b
           | TpIn (a, b) => (lr_cl_in sv a; lr_cl_in sv b)
           | TpSymbol (_, _, vals) => List.app (lr_lo_in sv) vals
           | TpHolds st => lr_stmt sv st
           | TpFFI (t1, t2, _) => (lr_term sv t1; lr_term sv t2)
           | TpIFV (_, t) => lr_term sv t
           | TpCtxIFV (_, va) => lr_lo_in sv va)
      | EIf (p, q, r) => (lr_fm_in sv p; lr_fm_in sv q; lr_fm_in sv r)
      | ESubst (p, va, x) => (lr_bind sv va; lr_fm_in (local_var (x, va) :: sv) p)
      | ELet (p, va, x) => (lr_bind sv va; lr_fm_in (drop (local_var (x, va)) sv) p)
      | EAnti u => splice_f u
      | _ => lr_refuse "a formula of an unknown form"
    and lr_cl_in sv (t: Class.Expression) : unit =
      case t of
        EVar _ => ()
      | EInject (HC hc) =>
          (case hc of
             CpKappa b => lr_binder sv b
           | CpEps b => lr_binder sv b
           | CpEpsClass b => lr_binder sv b
           | CpBinder (_, b) => lr_binder sv b
           | CpSymbol (_, _, vals) => List.app (lr_lo_in sv) vals
           | CpEnc va => lr_lo_in sv va
           | CpFV t' => lr_term sv t'
           | CpCtxFV c => lr_ctx_in sv c)
      | EIf (p, a, b) => (lr_fm_in sv p; lr_cl_in sv a; lr_cl_in sv b)
      | ESubst (c, va, x) => (lr_bind sv va; lr_cl_in (local_var (x, va) :: sv) c)
      | ELet (c, va, x) => (lr_bind sv va; lr_cl_in (drop (local_var (x, va)) sv) c)
      | EAnti u => splice_c u
      | _ => lr_refuse "a class term of an unknown form"
    and lr_binder sv (Fm_TyBound_id (TyBound_id (w, p))) = lr_fm_in (drop w sv) p
    (* item (1): syntax-valued formula and class codes *)
    and lr_fcode sv (u: Truth.Expression expression) : unit =
      case u of
        EVar _ => ()
      | EInject (HQuote f) => (no_cross sv (free_vars_fm f); lr_fm_in [] f)
      | EIf (p, a, b) => (lr_fm_in sv p; lr_fcode sv a; lr_fcode sv b)
      | ESubst (a, va, x) => (lr_bind sv va; lr_fcode (local_var (x, va) :: sv) a)
      | ELet (a, va, x) => (lr_bind sv va; lr_fcode (drop (local_var (x, va)) sv) a)
      | EAnti _ => lr_refuse "a computed antiquotation"
      | _ => lr_refuse "a formula code of an unknown form"
    and lr_ccode sv (u: Class.Expression expression) : unit =
      case u of
        EVar _ => ()
      | EInject (HQuote t) => (no_cross sv (free_vars_cl t); lr_cl_in [] t)
      | EIf (p, a, b) => (lr_fm_in sv p; lr_ccode sv a; lr_ccode sv b)
      | ESubst (a, va, x) => (lr_bind sv va; lr_ccode (local_var (x, va) :: sv) a)
      | ELet (a, va, x) => (lr_bind sv va; lr_ccode (drop (local_var (x, va)) sv) a)
      | EAnti _ => lr_refuse "a computed antiquotation"
      | _ => lr_refuse "a class code of an unknown form"
    (* item (2): certified codes denote object-level trees under R-assignments *)
    and lr_cert_f sv (u: Truth.Expression expression) : unit =
      case u of
        EVar _ => ()
      | EInject (HQuote f) =>
          if is_schematic_level_fm0 (fn _ => true) f then no_cross sv (free_vars_fm f)
          else lr_refuse "a syntax binding takes the quotation of a reflective formula"
      | EIf (p, a, b) => (lr_fm_in sv p; lr_cert_f sv a; lr_cert_f sv b)
      | ESubst (a, va, x) => (lr_bind sv va; lr_cert_f (local_var (x, va) :: sv) a)
      | ELet (a, va, x) => (lr_bind sv va; lr_cert_f (drop (local_var (x, va)) sv) a)
      | _ => lr_refuse "a syntax binding takes a formula code that is not certified object-level"
    and lr_cert_c sv (u: Class.Expression expression) : unit =
      case u of
        EVar _ => ()
      | EInject (HQuote t) =>
          if is_schematic_level_class0 (fn _ => true) t then no_cross sv (free_vars_cl t)
          else lr_refuse "a syntax binding takes the quotation of a reflective class term"
      | EIf (p, a, b) => (lr_fm_in sv p; lr_cert_c sv a; lr_cert_c sv b)
      | ESubst (a, va, x) => (lr_bind sv va; lr_cert_c (local_var (x, va) :: sv) a)
      | ELet (a, va, x) => (lr_bind sv va; lr_cert_c (drop (local_var (x, va)) sv) a)
      | _ => lr_refuse "a syntax binding takes a class code that is not certified object-level"
    and lr_cert_ctx sv (c: Ctx.Expression) : unit =
      case c of
        EVar _ => ()
      | EInject (HX (XCtx l)) => List.app (lr_cert_f sv) l
      | _ => lr_refuse "a syntax binding takes a computed context"
    (* the value of a let or explicit substitution *)
    and lr_bind sv (va: Large.Obj.Expression) : unit =
      case va of
        EInject (HLO (VClass c)) => lr_cl_in sv c
      | EInject (HLO (VTruth p)) => lr_fm_in sv p
      | EInject (HLO (VClass_Expression ce)) => lr_cert_c sv ce
      | EInject (HLO (VTruth_Expression fe)) => lr_cert_f sv fe
      | EInject (HLO (VSmall_Obj (EInject (HSO (SDpCtx c))))) => lr_cert_ctx sv c
      | EInject (HLO (VTheory th)) => theory th
      | _ => lr_refuse "a let or substitution binds a value of an unknown sort"
    and lr_lo_in sv (va: Large.Obj.Expression) : unit =
      case va of
        EVar _ => ()
      | EInject (HLO (VClass c)) => lr_cl_in sv c
      | EInject (HLO (VTruth p)) => lr_fm_in sv p
      | EInject (HLO (VClass_Expression ce)) => lr_ccode sv ce
      | EInject (HLO (VTruth_Expression fe)) => lr_fcode sv fe
      | EInject (HLO (VSmall_Obj (EInject (HSO (SDpCtx c))))) => lr_ctx_in sv c
      | EInject (HLO (VTheory th)) => theory th
      | _ => lr_refuse "an object of an unknown sort"
    and lr_term sv (t: Large.Term.Expression) : unit =
      case t of
        EVar _ => ()
      | EInject (HLT (VTruth fe)) => lr_fcode sv fe
      | EInject (HLT (VClass ce)) => lr_ccode sv ce
      | _ => lr_refuse "a syntactic argument of an unknown form"
    and lr_ctx_in sv (c: Ctx.Expression) : unit =
      case c of
        EVar _ => ()
      | EInject (HX (XCtx l)) => List.app (lr_fcode sv) l
      | _ => lr_refuse "a computed context"
    and lr_stmt sv (st: Stmt.Expression) : unit =
      case st of
        EVar _ => ()
      | EInject (HA (ApStmt (th, c, u))) => (theory th; lr_ctx_in sv c; lr_fcode sv u)
      | _ => lr_refuse "a computed statement"
  end
  val lr_fm : Truth.Expression -> unit = lr_fm_in []
  val lr_cl : Class.Expression -> unit = lr_cl_in []
  val lr_lo : Large.Obj.Expression -> unit = lr_lo_in []
  val lr_ctx : Ctx.Expression -> unit = lr_ctx_in []
  val lr_fcode : Truth.Expression expression -> unit = lr_fcode []

  fun same_class_head (lhs_sample: Class.Expression) (t: Class.Expression) : bool =
    case (lhs_sample, t) of
        (EInject (HC hc1), EInject (HC hc2)) =>
          (case (hc1, hc2) of
               (CpSymbol (s1, _, _), CpSymbol (s2, _, _)) => s1 = s2
             | _ => lhs_sample = t)
      | _ => lhs_sample = t

  (* [WHY] Definition identity is the head constructor, not the choice of formal
     parameters. In particular renamed equality parameters cannot define Eq twice. *)
  fun same_pred_head (lhs_sample: Truth.Expression) (f: Truth.Expression) : bool =
    case (lhs_sample, f) of
        (EInject (HP hp1), EInject (HP hp2)) =>
          (case (hp1, hp2) of
               (TpSymbol (s1, _, _), TpSymbol (s2, _, _)) => s1 = s2
             | _ => lhs_sample = f)
      | _ => lhs_sample = f

  fun all_lo_bare_vars (vals: Large.Obj.Expression list) : bool =
    List.all (fn EInject (HLO (VClass (EVar _))) => true | _ => false) vals

  (* only a symbol has a definition (see enter), so another expression is the head of none *)
  fun is_pred_head_registered (lhs_sample: Truth.Expression) : bool =
    case lhs_sample of
        EInject (HP (TpSymbol (sym, _, _))) =>
          List.exists
            (fn (_, c) => case #kind c of
               PredDef {lhs, ...} => same_pred_head lhs_sample lhs
             | _ => false) (entries_at by_pred_symbol sym)
      | _ => false

  fun is_class_head_registered (lhs_sample: Class.Expression) : bool =
    case lhs_sample of
        EInject (HC (CpSymbol (sym, _, _))) =>
          List.exists
            (fn (_, c) => case #kind c of
               ClassDef {lhs, ...} => same_class_head lhs_sample lhs
             | MembershipClassDef {lhs_class, ...} => same_class_head lhs_sample lhs_class
             | _ => false) (entries_at by_class_symbol sym)
      | _ => false

  fun is_user_pred_symbol_registered (sym: string) : bool =
    is_pred_head_registered (EInject (HP (TpSymbol (sym, false, []))))

  fun is_user_class_symbol_registered (sym: string) : bool =
    is_class_head_registered (EInject (HC (CpSymbol (sym, false, []))))

  (* Does this very symbol have a definition, with its display flag and its number of arguments?
     [WHY] They belong to the term: isSet with the other flag is printed in the same way, and it is another symbol that no
     definition describes (GitHub #350). The two functions above go by the name alone, so that no second definition is made. *)
  fun is_defined_pred (sym, flag, vals) : bool =
    List.exists (fn (_, c) => case #kind c of
        PredDef {lhs = EInject (HP (TpSymbol (s, f, vs))), ...} => s = sym andalso f = flag andalso length vs = length vals
      | _ => false) (entries_at by_pred_symbol sym)
  fun is_defined_class (sym, flag, vals) : bool =
    let fun is (EInject (HC (CpSymbol (s, f, vs)))) = s = sym andalso f = flag andalso length vs = length vals
          | is _ = false
    in List.exists (fn (_, c) => case #kind c of
           ClassDef {lhs, ...} => is lhs
         | MembershipClassDef {lhs_class, ...} => is lhs_class
         | _ => false) (entries_at by_class_symbol sym) end

  (* Every symbol of an expression has a definition; err gets the first one that has none. The right-hand sides are
     object-level, so the forms without a case here are variables.
     [WHY] SOUNDNESS (#8565): a definition may use earlier symbols only. When a symbol without a definition was allowed,
     P <-> ~Q and then Q <-> P were both accepted, and they prove False. A symbol gets its definition after this check,
     so the check also refuses a definition that uses itself. *)
  fun defined_class err (t: Class.Expression) : unit =
    case t of
        EInject (HC hc) =>
          (case hc of
               CpKappa b => defined_bound err b
             | CpEps b => defined_bound err b
             | CpEpsClass b => defined_bound err b
             | CpBinder (_, b) => defined_bound err b
             | CpSymbol (sym, flag, vals) =>
                 (if is_defined_class (sym, flag, vals) then () else err sym; List.app (defined_value err) vals)
             | _ => ())
      | EIf (p, a, b) => (defined_truth err p; defined_class err a; defined_class err b)
      | ESubst (c, value, _) => (defined_value err value; defined_class err c)
      | ELet (c, value, _) => (defined_value err value; defined_class err c)
      | _ => ()
  and defined_truth err (f: Truth.Expression) : unit =
    case f of
        EInject (HP hp) =>
          (case hp of
               TpNeg p => defined_truth err p
             | TpImpl (p, q) => (defined_truth err p; defined_truth err q)
             | TpIff (p, q) => (defined_truth err p; defined_truth err q)
             | TpConj ps => List.app (defined_truth err) ps
             | TpDisj ps => List.app (defined_truth err) ps
             | TpFora b => defined_bound err b
             | TpExis b => defined_bound err b
             | TpBinder (_, b) => defined_bound err b
             | TpIn (a, b) => (defined_class err a; defined_class err b)
             | TpSymbol (sym, flag, vals) =>
                 (if is_defined_pred (sym, flag, vals) then () else err sym; List.app (defined_value err) vals)
             | _ => ())
      | EIf (p, q, r) => (defined_truth err p; defined_truth err q; defined_truth err r)
      | ESubst (p, value, _) => (defined_value err value; defined_truth err p)
      | ELet (p, value, _) => (defined_value err value; defined_truth err p)
      | _ => ()
  and defined_bound err (Fm_TyBound_id (TyBound_id (_, phi))) = defined_truth err phi
  and defined_value err (EInject (HLO (VClass c))) = defined_class err c
    | defined_value err (EInject (HLO (VTruth p))) = defined_truth err p
    | defined_value _ _ = ()

  fun undefined_symbol (name: string) (sym: string) : unit =
    raise PedestalDefinitionError ("Definition '" ^ name ^ "' uses the symbol '" ^ sym ^ "', which has no definition yet.")
  (* the definition of a class term t says  c = t,  so it uses the symbol of equality as well *)
  fun defined_class_side err (t: Class.Expression) : unit = defined_truth err (Eq t t)

  fun validate_pred_lhs_head (name: string) (lhs_expr: Truth.Expression) : unit =
    case lhs_expr of
        EInject (HP hp) =>
          (case hp of
               TpSymbol (sym, _, vals) =>
                 if String.size sym = 0 then
                   raise PedestalDefinitionError ("Predicate definition '" ^ name ^ "' has empty symbol name.")
                 else if is_user_pred_symbol_registered sym then
                   raise PedestalDefinitionError ("Predicate symbol '" ^ sym ^ "' is already defined.")
                 else if all_lo_bare_vars vals then ()
                 else raise PedestalDefinitionError ("Predicate definition '" ^ name ^ "' LHS arguments must be variables.")
             | _ =>
                 raise PedestalDefinitionError ("Predicate definition '" ^ name ^ "' LHS must be a definable predicate head, not a logical connective or primitive membership.")
          )
      | _ =>
          raise PedestalDefinitionError ("Predicate definition '" ^ name ^ "' LHS must be an atomic predicate head.")

  fun validate_class_lhs_head (name: string) (lhs_expr: Class.Expression) : unit =
    case lhs_expr of
        EInject (HC hc) =>
          (case hc of
               CpSymbol (sym, _, vals) =>
                 if String.size sym = 0 then
                   raise PedestalDefinitionError ("Class definition '" ^ name ^ "' has empty symbol name.")
                 else if is_user_class_symbol_registered sym then
                   raise PedestalDefinitionError ("Class symbol '" ^ sym ^ "' is already defined.")
                 else if all_lo_bare_vars vals then ()
                 else raise PedestalDefinitionError ("Class definition '" ^ name ^ "' LHS arguments must be variables.")
             | _ =>
                 raise PedestalDefinitionError ("Class definition '" ^ name ^ "' LHS must be a class constant/operator head, not a binder or conditional.")
          )
      | _ =>
          raise PedestalDefinitionError ("Class definition '" ^ name ^ "' LHS must be a class constant/operator head, not a bare variable.")

  fun lookup_raw (name: string) : def_cert option =
    Option.map #2 (List.find (fn (nm, _) => nm = name) (entries_at by_name name))

  fun is_registered (name: string) : bool =
    Option.isSome (lookup_raw name)

  fun list_registered_names () : string list =
    List.rev (List.map #1 (!registry))

  fun validate_name_and_vars (name: string) (all_lvars: Variable list) : unit =
    if String.size name = 0 then
      raise PedestalDefinitionError "Definition name must not be empty."
    else if is_registered name then
      raise PedestalDefinitionError ("Symbol/definition '" ^ name ^ "' is already registered.")
    else if has_dup_lvars all_lvars then
      raise PedestalDefinitionError ("Definition '" ^ name ^ "' has duplicate parameter or bound variables.")
    else ()

  fun validate_lhs_and_rhs_vars (name: string) (param_vars: Variable list) (lhs_fvs: TyVariable list) (rhs_fvs: TyVariable list) : unit =
    let
      val params = List.map (fn v => TyVariable_id (v, TClass)) param_vars
      fun member w = List.exists (fn u => u = w)
      val missing_on_lhs = List.filter (fn w => not (member w lhs_fvs)) params
      val extra_on_lhs = List.filter (fn w => not (member w params)) lhs_fvs
      val extra_on_rhs = List.filter (fn w => not (member w params)) rhs_fvs
    in
      if not (List.null missing_on_lhs) then
        raise PedestalDefinitionError ("Definition '" ^ name ^ "' has formal parameter not occurring free on LHS.")
      else if not (List.null extra_on_lhs) then
        raise PedestalDefinitionError ("Definition '" ^ name ^ "' has undeclared free variable on LHS.")
      else if not (List.null extra_on_rhs) then
        raise PedestalDefinitionError ("Definition '" ^ name ^ "' is not closed: RHS contains free variable not present in LHS parameters.")
      else ()
    end

  fun new_pred_definition {name, params, extra_bound, lhs, rhs} : def_cert =
    let
      val _ = validate_name_and_vars name (params @ extra_bound)
      val param_vars = List.map lvar_to_var params
      val param_terms = List.map (fn v => CEVar v) param_vars
      val lhs_expr = lhs param_terms
      val _ =
        if is_pred_head_registered lhs_expr then
          raise PedestalDefinitionError ("Predicate head in '" ^ name ^ "' is already defined.")
        else ()
      val _ = validate_pred_lhs_head name lhs_expr
      val rhs_expr = rhs param_terms extra_bound
      val _ =
        if not (is_object_level_fm0 lhs_expr andalso is_object_level_fm0 rhs_expr) then
          raise PedestalDefinitionError ("Object-level predicate definition '" ^ name ^ "' must belong to Fm_0 (no reflective TpHolds/FFI/IFV).")
        else ()
      val lhs_fvs = free_vars_truth [] lhs_expr
      val rhs_fvs = free_vars_truth [] rhs_expr
      val _ = validate_lhs_and_rhs_vars name param_vars lhs_fvs rhs_fvs
      val _ = defined_truth (undefined_symbol name) rhs_expr
      val cert : def_cert = {
        name = name,
        unchecked_assumption = NONE,
        kind = PredDef {params = params, extra_bound = extra_bound, lhs = lhs_expr, rhs = rhs_expr}
      }
      val _ = enter {alias = false} (name, cert)
    in
      cert
    end

  fun new_class_definition {name, params, extra_bound, lhs, rhs} : def_cert =
    let
      val _ = validate_name_and_vars name (params @ extra_bound)
      val param_vars = List.map lvar_to_var params
      val param_terms = List.map (fn v => CEVar v) param_vars
      val lhs_expr = lhs param_terms
      val _ =
        if is_class_head_registered lhs_expr then
          raise PedestalDefinitionError ("Class head in '" ^ name ^ "' is already defined.")
        else ()
      val _ = validate_class_lhs_head name lhs_expr
      val rhs_expr = rhs param_terms extra_bound
      val _ =
        if not (is_object_level_class0 lhs_expr andalso is_object_level_class0 rhs_expr) then
          raise PedestalDefinitionError ("Object-level class definition '" ^ name ^ "' must belong to Class_0/Fm_0 (no reflective TpHolds/FFI/IFV).")
        else ()
      val lhs_fvs = free_vars_class [] lhs_expr
      val rhs_fvs = free_vars_class [] rhs_expr
      val _ = validate_lhs_and_rhs_vars name param_vars lhs_fvs rhs_fvs
      val _ = defined_class_side (undefined_symbol name) rhs_expr
      val cert : def_cert = {
        name = name,
        unchecked_assumption = NONE,
        kind = ClassDef {params = params, extra_bound = extra_bound, lhs = lhs_expr, rhs = rhs_expr}
      }
      val _ = enter {alias = false} (name, cert)
    in
      cert
    end

  fun new_membership_class_definition {name, params, elem_var, extra_bound, lhs_class, rhs} : def_cert =
    let
      val _ = validate_name_and_vars name (params @ [elem_var] @ extra_bound)
      val param_vars = List.map lvar_to_var params
      val elem_v = lvar_to_var elem_var
      val param_terms = List.map (fn v => CEVar v) param_vars
      val elem_term = CEVar elem_v
      val lhs_c = lhs_class param_terms
      val _ =
        if is_class_head_registered lhs_c then
          raise PedestalDefinitionError ("Class head in '" ^ name ^ "' is already defined.")
        else ()
      val _ = validate_class_lhs_head name lhs_c
      val rhs_expr = rhs param_terms elem_term extra_bound
      val _ =
        if not (is_object_level_class0 lhs_c andalso is_object_level_fm0 rhs_expr) then
          raise PedestalDefinitionError ("Object-level membership class definition '" ^ name ^ "' must belong to Class_0/Fm_0 (no reflective TpHolds/FFI/IFV).")
        else ()
      (* [WHY] Closure and nonrecursion alone admit forall x. x in C <-> Top,
         including proper classes. User membership definitions must expose the
         sethood restriction of class comprehension. Preserve only the exact
         built-in omega formula, whose existence is part of the trusted theory. *)
      (* [WHY] equality, not destHPSet, which ignores the display flag: is_defined_pred *)
      fun is_member_guard f = f = EInject (HPSet elem_term)
      val has_member_guard =
        case rhs_expr of
            EInject (HP (TpConj ps)) => List.exists is_member_guard ps
          | _ => false
      val is_core_omega = name = "def_omega" andalso List.null params andalso
        lhs_c = EInject (CHOmega) andalso
        (case extra_bound of
            [q] => rhs_expr = Fora (TyVariable_id (q, TClass))
              (Impl (EInject (HPInd (EVar q))) (In elem_term (EVar q)))
          | _ => false)
      val _ = if has_member_guard orelse is_core_omega then ()
              else raise PedestalDefinitionError
                ("Membership definition '" ^ name ^ "' requires isSet(element) as a top-level conjunct.")
      val lhs_fvs = free_vars_class [] lhs_c
      val rhs_fvs = free_vars_truth [] rhs_expr
      val _ = validate_lhs_and_rhs_vars name param_vars lhs_fvs (List.filter (fn w => w <> TyVariable_id (elem_v, TClass)) rhs_fvs)
      val _ = defined_truth (undefined_symbol name) rhs_expr
      val cert : def_cert = {
        name = name,
        unchecked_assumption = NONE,
        kind = MembershipClassDef {
          params = params,
          elem_var = elem_var,
          extra_bound = extra_bound,
          lhs_class = lhs_c,
          rhs = rhs_expr
        }
      }
      val _ = enter {alias = false} (name, cert)
    in
      cert
    end

  (* [WHY] A GeneralDef is not checked for conservativity: its closed body is emitted
     as a theorem by PPedestalDef_prf, so it is an axiom schema in all but name (a body
     FBot would make the pedestal inconsistent).  The names allowed to use it are therefore
     fixed here, inside the pedestal: adding one is a reviewed pedestal change, never a side
     effect of loading a theory file.  Every name below is an UNCHECKED POSTULATE of the
     MKTD1A-theory; reports must not call the corresponding entries "verified". *)
  val general_definition_allowlist : string list =
    [ (* conditional def_class_conditional; the conditionals over types left this list on 2026-12-05 (#8183): they are theorems
         derived from rule IfDef (mktd1/theories/type_conditionals.mktd1) *)
      "def_class_conditional",
      (* thm_sigma_model left this list on 2026-11-28: it is an object-level theorem (mktd1/theories/family_models.mktd1). *)
      (* a reflective principle. The one for class comprehension left this list on 2026-12-13 (#8241) and the one for instantiation
         on 2026-12-29 (#3): their contents are the theorems thm_class_comprehension_at_class and thm_forall_at_class
         (mktd1/library/epsilon_quantifiers.ML). The one for generalisation left it on 2026-12-29 too: its content is the rule ForaR. *)
      "axm_meta_conecessitation"
      (* the definitions of the binders AtMostOne and ExistsUnique are instances of the rule BinderDef *)
      (* thm_loeb and thm_second_incompleteness left this list on 2026-12-28: they are theorems of T about codes (mktd1/library/syntax_code_loeb.ML) *) ]

  fun new_general_definition {name, bound_vars, body} : def_cert =
    let
      val _ =
        if List.exists (fn n => n = name) general_definition_allowlist then ()
        else raise PedestalDefinitionError
          ("General definition '" ^ name ^ "' is not in the pedestal allowlist: an unchecked closed body is an axiom (06_definitions.ML).")
      val _ = validate_name_and_vars name bound_vars
      val b_vars = List.map lvar_to_var bound_vars
      val fm = body bound_vars
      (* [WHY] #8112: the body must be closed by its own quantifiers; counting the names in
         bound_vars as bound accepted a body in which a listed variable was never bound *)
      val fvs = free_vars_truth [] fm
      val _ =
        if not (List.null fvs) then
          raise PedestalDefinitionError ("General definition '" ^ name ^ "' is not closed: free variables remain.")
        else ()
      val cert : def_cert = {
        name = name,
        unchecked_assumption = SOME name,
        kind = GeneralDef {bound_vars = bound_vars, body = body}
      }
      val _ = enter {alias = false} (name, cert)
    in
      cert
    end

  (* [WHY] Generators that run over every registered name (mktd1/library/def_generators_apply.ML) must
     skip aliases: an alias is the same definition, and its generated lemma was proved again and
     shown under the alias name (outline_mktd1). *)
  val alias_names : (string * string) list ref = ref []  (* alias, canonical name *)
  fun canonical_name (n: string) : string =
    case List.find (fn (a, _) => a = n) (!alias_names) of SOME (_, c) => c | NONE => n
  fun is_alias (n: string) : bool = List.exists (fn (a, _) => a = n) (!alias_names)

  fun register_alias (alias_name: string) (c: def_cert) : def_cert =
    let
      val _ =
        if String.size alias_name = 0 then
          raise PedestalDefinitionError "Alias name must not be empty."
        else if is_registered alias_name then
          raise PedestalDefinitionError ("Symbol/definition '" ^ alias_name ^ "' is already registered.")
        else ()
      (* [WHY] Aliases must preserve the canonical postulate dependency, even
         through multiple aliases; a new display name is not a checked proof. *)
      val cert : def_cert = {name = alias_name, kind = #kind c,
                            unchecked_assumption = #unchecked_assumption c}
      val _ = enter {alias = true} (alias_name, cert)
      val _ = alone (fn () => alias_names := (alias_name, canonical_name (#name c)) :: !alias_names)
    in
      cert
    end

  fun lookup_cert (name: string) : def_cert =
    case lookup_raw name of
        SOME c => c
      | NONE => raise PedestalDefinitionError ("Unregistered pedestal definition: " ^ name)

  fun def_unchecked_assumption (c: def_cert) = #unchecked_assumption c

  fun def_name (c: def_cert) : string = #name c

  (* Read the stored, validated left side; never invoke a registration callback. *)
  fun def_named_head (cert:def_cert) =
    let fun operator (EInject (HC (CpSymbol (s,_,args)))) =
              SOME (PrintOccurrence.Operator,s,length args)
          | operator _ = NONE
    in case #kind cert of
        PredDef {lhs=EInject (HP (TpSymbol (s,_,args))),...} =>
          SOME (PrintOccurrence.Predicate,s,length args)
      | ClassDef {lhs,...} => operator lhs
      | MembershipClassDef {lhs_class,...} => operator lhs_class
      | _ => NONE
    end

  fun def_arity (c: def_cert) : int =
    case #kind c of
        PredDef r => List.length (#params r)
      | ClassDef r => List.length (#params r)
      | MembershipClassDef r => List.length (#params r)
      | GeneralDef r => List.length (#bound_vars r)

  (* [WHY] The stored left side fixes the style flag and the arity, so the symbol name determines the whole head. *)
  fun def_symbol_at (c: def_cert) (args: Class.Expression list) : string * Large.Obj.Expression =
    let
      fun at vals =
        if List.length vals = List.length args then List.map (fn t => EInject (HLO (VClass t))) args
        else raise PedestalDefinitionError ("Wrong number of arguments for the symbol of '" ^ #name c ^ "'.")
      fun operator (EInject (HC (CpSymbol (s, flag, vals)))) =
            (s, EInject (HLO (VClass (EInject (HC (CpSymbol (s, flag, at vals)))))))
        | operator _ = raise PedestalDefinitionError ("'" ^ #name c ^ "' defines no symbol.")
    in
      case #kind c of
          PredDef {lhs = EInject (HP (TpSymbol (s, flag, vals))), ...} =>
            (s, EInject (HLO (VTruth (EInject (HP (TpSymbol (s, flag, at vals)))))))
        | ClassDef {lhs, ...} => operator lhs
        | MembershipClassDef {lhs_class, ...} => operator lhs_class
        | _ => raise PedestalDefinitionError ("'" ^ #name c ^ "' defines no symbol.")
    end

  fun def_total_bound (c: def_cert) : int =
    case #kind c of
        PredDef r => List.length (#params r) + List.length (#extra_bound r)
      | ClassDef r => List.length (#params r) + List.length (#extra_bound r)
      | MembershipClassDef r => List.length (#params r) + 1 + List.length (#extra_bound r)
      | GeneralDef r => List.length (#bound_vars r)

  fun def_is_predicate (c: def_cert) : bool =
    case #kind c of
        PredDef _ => true
      | _ => false

  fun wrap_foralls ([] : Variable list) (body: Truth.Expression) : Truth.Expression = body
    | wrap_foralls (v :: rest) (body: Truth.Expression) =
        Fora (TyVariable_id (v, TClass)) (wrap_foralls rest body)

  (* [WHY] Ordinary definition callbacks are evaluated exactly once, before
     validation. Certificates retain only those checked ASTs. Instantiation is
     an injective simultaneous renaming of all occurrences and binders, never
     another invocation of caller code. A target colliding with an unlisted
     internal name is refused rather than captured. *)
  fun definition_renaming from_vars to_vars =
    let
      val pairs = ListPair.zip (List.map lvar_to_var from_vars, List.map lvar_to_var to_vars)
      val targets = List.map #2 pairs
    in
      fn v => case List.find (fn (old, _) => Variable_eq old v) pairs of
          SOME (_, replacement) => replacement
        | NONE => if mem_var v targets then
            raise PedestalDefinitionError "Definition instantiation would capture an internal variable."
          else v
    end

  fun rename_class (rv: Variable -> Variable) (t: Class.Expression) : Class.Expression =
    case t of
        EVar v => EVar (rv v)
      | EInject (HC hc) => EInject (HC
          (case hc of
               CpKappa (Fm_TyBound_id (TyBound_id (TyVariable_id (v, bty), phi))) =>
                 CpKappa (Fm_TyBound_id (TyBound_id (TyVariable_id (rv v, bty), rename_truth rv phi)))
             | CpEps (Fm_TyBound_id (TyBound_id (TyVariable_id (v, bty), phi))) =>
                 CpEps (Fm_TyBound_id (TyBound_id (TyVariable_id (rv v, bty), rename_truth rv phi)))
             | CpEpsClass (Fm_TyBound_id (TyBound_id (TyVariable_id (v, bty), phi))) =>
                 CpEpsClass (Fm_TyBound_id (TyBound_id (TyVariable_id (rv v, bty), rename_truth rv phi)))
             | CpSymbol (name, flag, args) => CpSymbol (name, flag, List.map (rename_value rv) args)
             | CpBinder (name, bound) => CpBinder (name, rename_bound rv bound)
             | _ => raise PedestalDefinitionError "Unsupported class syntax in definition instantiation."))
      | EIf (p, a, b) => EIf (rename_truth rv p, rename_class rv a, rename_class rv b)
      | ESubst (body, value, v) => ESubst (rename_class rv body, rename_value rv value, rv v)
      | ELet (body, value, v) => ELet (rename_class rv body, rename_value rv value, rv v)
      | _ => raise PedestalDefinitionError "Unsupported class expression in definition instantiation."

  and rename_truth rv (f: Truth.Expression) : Truth.Expression =
    case f of
        EVar v => EVar (rv v)
      | EInject (HP hp) => EInject (HP
          (case hp of
               TpBot => TpBot
             | TpTop => TpTop
             | TpNeg p => TpNeg (rename_truth rv p)
             | TpImpl (p, q) => TpImpl (rename_truth rv p, rename_truth rv q)
             | TpIff (p, q) => TpIff (rename_truth rv p, rename_truth rv q)
             | TpConj ps => TpConj (List.map (rename_truth rv) ps)
             | TpDisj ps => TpDisj (List.map (rename_truth rv) ps)
             | TpFora bound => TpFora (rename_bound rv bound)
             | TpExis bound => TpExis (rename_bound rv bound)
             | TpBinder (name, bound) => TpBinder (name, rename_bound rv bound)
             | TpIn (a, b) => TpIn (rename_class rv a, rename_class rv b)
             | TpSymbol (name, flag, args) => TpSymbol (name, flag, List.map (rename_value rv) args)
             | _ => raise PedestalDefinitionError "Unsupported formula syntax in definition instantiation."))
      | EIf (p, q, r) => EIf (rename_truth rv p, rename_truth rv q, rename_truth rv r)
      | ESubst (body, value, v) => ESubst (rename_truth rv body, rename_value rv value, rv v)
      | ELet (body, value, v) => ELet (rename_truth rv body, rename_value rv value, rv v)
      | _ => raise PedestalDefinitionError "Unsupported formula expression in definition instantiation."

  and rename_value rv value =
    case value of
        EInject (HLO (VClass c)) => EInject (HLO (VClass (rename_class rv c)))
      | EInject (HLO (VTruth p)) => EInject (HLO (VTruth (rename_truth rv p)))
      | _ => raise PedestalDefinitionError "Unsupported definition argument in instantiation."

  and rename_bound rv (Fm_TyBound_id (TyBound_id (TyVariable_id (v, ty), body))) =
    (* Ordinary definitions quantify over classes. Reflective type annotations
       need a separate traversal; never pretend they contain no variable names. *)
    if ty = TClass then
      Fm_TyBound_id (TyBound_id (TyVariable_id (rv v, ty), rename_truth rv body))
    else raise PedestalDefinitionError "Definition renaming requires Class-sorted quantifiers."

  fun def_used_vars (c: def_cert) : Variable list =
    let
      val seen = ref ([] : Variable list)
      fun collect v = (seen := v :: !seen; v)
      val _ = case #kind c of
          PredDef {lhs, rhs, ...} =>
            (ignore (rename_truth collect lhs); ignore (rename_truth collect rhs))
        | ClassDef {lhs, rhs, ...} =>
            (ignore (rename_class collect lhs); ignore (rename_class collect rhs))
        | MembershipClassDef {lhs_class, rhs, ...} =>
            (ignore (rename_class collect lhs_class); ignore (rename_truth collect rhs))
        | GeneralDef _ => raise PedestalDefinitionError
            "Variable enumeration is supported only for ordinary definitions."
    in dedup_vars (!seen) end

  fun build_formula_with_vars (c: def_cert) (vars: Variable list) : Truth.Expression =
    let
      val _ =
        if has_dup_lvars vars then
          raise PedestalDefinitionError ("Instantiation of definition '" ^ #name c ^ "' has colliding bound variables.")
        else ()
    in
      case #kind c of
          PredDef {params, extra_bound, lhs, rhs} =>
            let
              val np = List.length params
              val ne = List.length extra_bound
              val _ =
                if List.length vars <> np + ne then
                  raise PedestalDefinitionError ("Arity mismatch instantiating predicate definition '" ^ #name c ^ "'.")
                else ()
              val p_lvars = List.take (vars, np)
              val rv = definition_renaming (params @ extra_bound) vars
              val core = if params @ extra_bound = vars then Iff lhs rhs
                         else Iff (rename_truth rv lhs) (rename_truth rv rhs)
            in
              wrap_foralls p_lvars core
            end
        | ClassDef {params, extra_bound, lhs, rhs} =>
            let
              val np = List.length params
              val ne = List.length extra_bound
              val _ =
                if List.length vars <> np + ne then
                  raise PedestalDefinitionError ("Arity mismatch instantiating class definition '" ^ #name c ^ "'.")
                else ()
              val p_lvars = List.take (vars, np)
              val rv = definition_renaming (params @ extra_bound) vars
              val core = if params @ extra_bound = vars then Eq lhs rhs
                         else Eq (rename_class rv lhs) (rename_class rv rhs)
            in
              wrap_foralls p_lvars core
            end
        | MembershipClassDef {params, elem_var, extra_bound, lhs_class, rhs} =>
            let
              val np = List.length params
              val ne = List.length extra_bound
              val _ =
                if List.length vars <> np + 1 + ne then
                  raise PedestalDefinitionError ("Arity mismatch instantiating membership class definition '" ^ #name c ^ "'.")
                else ()
              val p_lvars = List.take (vars, np)
              val elem_lvar = List.nth (vars, np)
              val elem_term = CEVar (lvar_to_var elem_lvar)
              val canonical = params @ [elem_var] @ extra_bound
              val rv = definition_renaming canonical vars
              val core = if canonical = vars then Iff (In elem_term lhs_class) rhs
                         else Iff (In elem_term (rename_class rv lhs_class)) (rename_truth rv rhs)
            in
              wrap_foralls (p_lvars @ [elem_lvar]) core
            end
        | GeneralDef {bound_vars, body} =>
            let
              val use_vars = if List.null vars then bound_vars else vars
              val _ =
                if List.length use_vars <> List.length bound_vars then
                  raise PedestalDefinitionError ("Arity mismatch instantiating general definition '" ^ #name c ^ "'.")
                else ()
            in
              body use_vars
            end
    end

  fun def_formula (c: def_cert) : Truth.Expression =
    case #kind c of
        PredDef {params, extra_bound, ...} =>
          build_formula_with_vars c (params @ extra_bound)
      | ClassDef {params, extra_bound, ...} =>
          build_formula_with_vars c (params @ extra_bound)
      | MembershipClassDef {params, elem_var, extra_bound, ...} =>
          build_formula_with_vars c (params @ [elem_var] @ extra_bound)
      | GeneralDef {bound_vars, ...} =>
          build_formula_with_vars c bound_vars

  fun def_vars (c: def_cert) : Variable list =
    case #kind c of
        PredDef {params, extra_bound, ...} => params @ extra_bound
      | ClassDef {params, extra_bound, ...} => params @ extra_bound
      | MembershipClassDef {params, elem_var, extra_bound, ...} => params @ [elem_var] @ extra_bound
      | GeneralDef {bound_vars, ...} => bound_vars

  fun def_stmt (c: def_cert) (vars: Variable list) : Stmt.Expression =
    Stmt_Expression Fau (Ctx_EQuote (XCtx [])) ((build_formula_with_vars c vars))

  fun lookup_vars (name: string) : Variable list =
    def_vars (lookup_cert name)

  fun lookup_formula (name: string) : Truth.Expression =
    def_formula (lookup_cert name)

  fun lookup_stmt (name: string) (vars: Variable list) : Stmt.Expression =
    case lookup_raw name of
        SOME c => def_stmt c vars
      | NONE => raise PedestalDefinitionError ("Unregistered pedestal definition: " ^ name)

  fun def_count () : int =
    List.length (!registry)

  (** Binder definitions (D11 option 2). **)

  fun binder_lookup (name : string) : binder_cert =
    case List.find (fn (n, _) => n = name) (!binder_registry) of
        SOME (_, c) => c
      | NONE => raise PedestalDefinitionError ("Unregistered binder: " ^ name)

  (* [WHY] delta[phi/P] is a second-order substitution: P stands for the body at the x bound at
     its place, so the x of phi is meant to be captured there, and no other variable of phi may be.
     The traversal records the variables bound on the path (bnd).  A plain P needs x in bnd and
     no other free variable of phi in bnd; P[t/x] becomes phi[t/x], the capture-avoiding
     substitution, with the same condition.  Any other use of P is refused, as is a binder of P. *)
  fun binder_instance (x : Variable) (pv : Variable) (phi : Truth.Expression) =
    let
      fun err msg = raise PedestalDefinitionError ("Binder definition: " ^ msg)
      val phi_free = names_of (List.filter (fn w => w <> TyVariable_id (x, TClass)) (free_vars_truth [] phi))
      fun no_capture bnd =
        if List.exists (fn w => mem_var w bnd) phi_free
        then err "a free variable of the body would be captured; rename the auxiliary variables"
        else ()
      fun bind_var bnd b = if Variable_eq b pv then err "the body variable must not be bound" else b :: bnd
      fun ibound bnd (Fm_TyBound_id (TyBound_id (TyVariable_id (b, ty), body))) =
        Fm_TyBound_id (TyBound_id (TyVariable_id (b, ty), itruth (bind_var bnd b) body))
      and iclass bnd (t : Class.Expression) : Class.Expression =
        case t of
            EVar v => if Variable_eq v pv then err "the body variable occurs as a class" else t
          | EInject (HC hc) => EInject (HC
              (case hc of
                   CpKappa b => CpKappa (ibound bnd b)
                 | CpEps b => CpEps (ibound bnd b)
                 | CpEpsClass b => CpEpsClass (ibound bnd b)
                 | CpBinder (n, b) => CpBinder (n, ibound bnd b)
                 | CpSymbol (n, flag, args) => CpSymbol (n, flag, List.map (ivalue bnd) args)
                 | _ => err "unsupported class syntax"))
          | EIf (p, a, b) => EIf (itruth bnd p, iclass bnd a, iclass bnd b)
          | ESubst (body, value, b) => ESubst (iclass (bind_var bnd b) body, ivalue bnd value, b)
          | ELet (body, value, b) => ELet (iclass (bind_var bnd b) body, ivalue bnd value, b)
          | _ => err "unsupported class expression"
      and itruth bnd (f : Truth.Expression) : Truth.Expression =
        case f of
            EVar v =>
              if Variable_eq v pv then
                (if mem_var x bnd then () else err "the body occurs outside a binder of the bound variable";
                 no_capture bnd; phi)
              else f
          | ESubst (EVar v, EInject (HLO (VClass t)), b) =>
              if not (Variable_eq v pv) then ESubst (f_var v, EInject (HLO (VClass (iclass bnd t))), b)
              else if not (Variable_eq b x) then err "the body may be substituted only for the bound variable"
              else
                (no_capture bnd;
                 case Truth_Expression_subst (EInject (HLO (VClass (iclass bnd t)))) Nat.zero x phi of
                     SOME r => r
                   | NONE => err "the substitution into the body would capture a variable; rename the bound variables of the body")
          | EInject (HP hp) => EInject (HP
              (case hp of
                   TpBot => TpBot
                 | TpTop => TpTop
                 | TpNeg p => TpNeg (itruth bnd p)
                 | TpImpl (p, q) => TpImpl (itruth bnd p, itruth bnd q)
                 | TpIff (p, q) => TpIff (itruth bnd p, itruth bnd q)
                 | TpConj ps => TpConj (List.map (itruth bnd) ps)
                 | TpDisj ps => TpDisj (List.map (itruth bnd) ps)
                 | TpFora b => TpFora (ibound bnd b)
                 | TpExis b => TpExis (ibound bnd b)
                 | TpBinder (n, b) => TpBinder (n, ibound bnd b)
                 | TpIn (a, b) => TpIn (iclass bnd a, iclass bnd b)
                 | TpSymbol (n, flag, args) => TpSymbol (n, flag, List.map (ivalue bnd) args)
                 | _ => err "unsupported formula syntax"))
          | EIf (p, q, r) => EIf (itruth bnd p, itruth bnd q, itruth bnd r)
          | ESubst (body, value, b) => ESubst (itruth (bind_var bnd b) body, ivalue bnd value, b)
          | ELet (body, value, b) => ELet (itruth (bind_var bnd b) body, ivalue bnd value, b)
          | _ => err "unsupported formula expression"
      and ivalue bnd value =
        case value of
            EInject (HLO (VClass c)) => EInject (HLO (VClass (iclass bnd c)))
          | EInject (HLO (VTruth p)) => EInject (HLO (VTruth (itruth bnd p)))
          | _ => err "unsupported argument"
      and f_var v = EVar v
    in
      (itruth [], iclass [])
    end

  fun rhs_used_vars (r : binder_rhs) : Variable list =
    let
      val seen = ref ([] : Variable list)
      fun collect v = (seen := v :: !seen; v)
      val _ = case r of
          BinderFormula f => ignore (rename_truth collect f)
        | BinderClass c => ignore (rename_class collect c)
    in dedup_vars (!seen) end

  fun new_binder_definition (name, symbol, var, body_var, aux_bound, rhs) : binder_cert =
    let
      fun err msg = raise PedestalDefinitionError ("Binder definition '" ^ name ^ "': " ^ msg)
      val _ = if String.size name = 0 then err "empty name" else ()
      val _ = if is_binder_definition name orelse is_registered name then err "the name is already defined" else ()
      val _ = if String.size symbol = 0 then err "empty symbol" else ()
      val _ = if is_binder_symbol symbol then err "the symbol is already defined" else ()
      val vars = var :: body_var :: aux_bound
      val _ = if has_dup_vars vars then err "the bound, body and auxiliary variables must be distinct" else ()
      val ok = case rhs of BinderFormula f => is_object_level_fm0 f | BinderClass c => is_object_level_class0 c
      val _ = if ok then () else err "the right-hand side must be object-level (Fm_0 / Class_0) and use only registered binders"
      val _ = case rhs of
                  BinderFormula f => defined_truth (undefined_symbol name) f
                | BinderClass c => defined_class_side (undefined_symbol name) c
      val free = case rhs of BinderFormula f => free_vars_truth [] f | BinderClass c => free_vars_class [] c
      val _ = if List.all (fn w => w = TyVariable_id (body_var, TTruth)) free then ()
              else err "the right-hand side may have no free variable other than the body variable"
      val _ = if List.all (fn v => mem_var v vars) (rhs_used_vars rhs) then ()
              else err "every variable of the right-hand side must be the bound, body or an auxiliary variable"
      (* [WHY] the sample body x in x has only x free: its instance must be closed, which holds
         exactly when every plain occurrence of the body lies under a binder of x *)
      val sample = EInject (HP (TpIn (EVar var, EVar var)))
      val (itruth, iclass) = binder_instance var body_var sample
      val inst_free = case rhs of
          BinderFormula f => free_vars_truth [] (itruth f)
        | BinderClass c => free_vars_class [] (iclass c)
      val _ = if List.null inst_free then () else err "the body occurs outside a binder of the bound variable"
      val cert : binder_cert = {name = name, symbol = symbol, var = var, body_var = body_var, aux_bound = aux_bound, rhs = rhs}
      val _ = alone (fn () =>
        if is_binder_definition name orelse is_registered name orelse is_binder_symbol symbol then err "the name or the symbol is already defined"
        else binder_registry := (!binder_registry) @ [(name, cert)])
    in cert end

  fun new_formula_binder_definition {name, symbol, var, body_var, aux_bound, rhs} =
    new_binder_definition (name, symbol, var, body_var, aux_bound, BinderFormula rhs)
  fun new_class_binder_definition {name, symbol, var, body_var, aux_bound, rhs} =
    new_binder_definition (name, symbol, var, body_var, aux_bound, BinderClass rhs)
  fun binder_symbol name = #symbol (binder_lookup name)
  fun binder_definition_of_symbol sym =
    Option.map #1 (List.find (fn (_, c : binder_cert) => #symbol c = sym) (!binder_registry))
  fun binder_canonical_formula name =
    let
      val c = binder_lookup name
      val bnd = Fm_TyBound_id (TyBound_id (TyVariable_id (#var c, TClass), EVar (#body_var c)))
    in
      case #rhs c of
          BinderFormula f => Iff (EInject (HP (TpBinder (#symbol c, bnd)))) f
        | BinderClass t => Eq (EInject (HC (CpBinder (#symbol c, bnd)))) t
    end

  fun binder_is_class name = case #rhs (binder_lookup name) of BinderClass _ => true | _ => false
  fun binder_vars name = let val c = binder_lookup name in (#var c, #aux_bound c) end
  fun binder_body_var name = #body_var (binder_lookup name)
  fun binder_rhs_formula name = case #rhs (binder_lookup name) of BinderFormula f => SOME f | _ => NONE
  fun binder_rhs_class name = case #rhs (binder_lookup name) of BinderClass c => SOME c | _ => NONE
  fun list_binder_names () = List.map #1 (!binder_registry)

  fun binder_formula (name : string) (x : Variable) (phi : Truth.Expression) (aux : Variable list) : Truth.Expression =
    let
      val c = binder_lookup name
      fun err msg = raise PedestalDefinitionError ("BinderDef '" ^ name ^ "': " ^ msg)
      val _ = if List.length aux = List.length (#aux_bound c) then () else err "wrong number of auxiliary variables"
      val _ = if has_dup_vars (x :: aux) then err "the bound and auxiliary variables must be distinct" else ()
      val _ = if is_object_level_fm0 phi then () else err "the body must be object-level (Fm_0)"
      val rv = definition_renaming ((#var c :: #aux_bound c)) ((x :: aux))
      val pv = #body_var c
      val _ = if mem_var pv (x :: aux) then err "a variable equals the internal body variable" else ()
      val (itruth, iclass) = binder_instance x pv phi
      val bnd = Fm_TyBound_id (TyBound_id (TyVariable_id (x, TClass), phi))
    in
      case #rhs c of
          BinderFormula f => Iff (EInject (HP (TpBinder (#symbol c, bnd)))) (itruth (rename_truth rv f))
        | BinderClass t => Eq (EInject (HC (CpBinder (#symbol c, bnd)))) (iclass (rename_class rv t))
    end
end;

(* [WHY] PLAN_9 step 3 (#8236): 04_subst.ML splices only quotations of object-level formulas
   and class terms. *)
val _ = set_fm_code_splice_ok PedestalDefinitions.is_schematic_level_fm0;
val _ = set_class_code_splice_ok PedestalDefinitions.is_object_level_class0;

(* Core foundational certificates registered at pedestal load time so SetDef, SubDef, EqDef, and PowClassDef
   work immediately via PPedestalDef_prf in 07_theorems.ML and 09_entries.ML before types/ is loaded: *)
val def_set_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_pred_definition {
      name = "def_is_set",
      params = [vX],
      extra_bound = [vY],
      lhs = fn [X] => EInject (HPSet X)
             | _ => raise (excErr "def_is_set: arity mismatch"),
      rhs = fn [X] => (fn [Y] =>
        Exis (TyVariable_id (Y, TClass))
          (EInject (HP (TpIn (X, EVar Y))))
       | _ => raise (excErr "def_is_set: extra_bound mismatch"))
       | _ => raise (excErr "def_is_set: params mismatch")
    }
  end;

val def_subclass_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_pred_definition {
      name = "def_subclass",
      params = [vX, vY],
      extra_bound = [va],
      lhs = fn [X, Y] => EInject (HPSub (X, Y))
             | _ => raise (excErr "def_subclass: arity mismatch"),
      rhs = fn [X, Y] => (fn [a] =>
        Fora (TyVariable_id (a, TClass))
          (EInject (HP (TpImpl (
            EInject (HP (TpIn (EVar a, X))),
            EInject (HP (TpIn (EVar a, Y)))
          ))))
       | _ => raise (excErr "def_subclass: extra_bound mismatch"))
       | _ => raise (excErr "def_subclass: params mismatch")
    }
  end;

val def_classeq_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_pred_definition {
      name = "def_class_eq",
      params = [vA, vB],
      extra_bound = [],
      lhs = fn [A, B] => EInject (HPEq (A, B))
             | _ => raise (excErr "def_class_eq: arity mismatch"),
      rhs = fn [A, B] => (fn _ =>
        EInject (HP (TpConj [
          EInject (HPSub (A, B)),
          EInject (HPSub (B, A))
        ]))
       | _ => raise (excErr "def_class_eq: extra_bound mismatch"))
       | _ => raise (excErr "def_class_eq: params mismatch")
    }
  end;

(* [WHY] D11 option 2: the defined binders of the pedestal.  P is the body,
   P[y/x] its substitution instance; the statements are those of the retired rules UniqDef,
   ExisUniqDef (ticket #8094) and IotaDef (def_description_binder, Quine's definite description: the unique class
   satisfying the body, proper classes included, otherwise the empty class; no choice used).
     def_at_most_one_binder    at-most-one x.P  <->  forall x y ((P /\ P[y/x]) --> x = y)
     def_exists_unique_binder  exists! x.P      <->  (exists x.P) /\ at-most-one x.P
     def_description_binder    iota x.P         =    {z | exists! x.P /\ exists x (P /\ z in x)} *)
val def_binder_at_most_one : PedestalDefinitions.binder_cert =
  let
    open GlobVar
    fun hp p = EInject (HP p)
    val P = EVar vP
    val P_y = ESubst (P, EInject (HLO (VClass (EVar vy))), vx)
  in
    PedestalDefinitions.new_formula_binder_definition {
      name = "def_at_most_one_binder", symbol = "AtMostOne", var = vx, body_var = vP, aux_bound = [vy],
      rhs = Fora (TyVariable_id (vx, TClass)) (Fora (TyVariable_id (vy, TClass))
              (hp (TpImpl (hp (TpConj [P, P_y]), EInject (HPEq (EVar vx, EVar vy))))))
    }
  end;

val def_binder_exists_unique : PedestalDefinitions.binder_cert =
  let
    open GlobVar
    fun hp p = EInject (HP p)
    val vtx = TyVariable_id (vx, TClass)
    val P = EVar vP
  in
    PedestalDefinitions.new_formula_binder_definition {
      name = "def_exists_unique_binder", symbol = "ExistsUnique", var = vx, body_var = vP, aux_bound = [],
      rhs = hp (TpConj [Exis vtx P, hp (TpBinder ("AtMostOne", Fm_TyBound_id (TyBound_id (vtx, P))))])
    }
  end;

val def_binder_description : PedestalDefinitions.binder_cert =
  let
    open GlobVar
    fun hp p = EInject (HP p)
    val vtx = TyVariable_id (vx, TClass)
    val P = EVar vP
    val body = hp (TpConj [hp (TpBinder ("ExistsUnique", Fm_TyBound_id (TyBound_id (vtx, P)))),
                          Exis vtx (hp (TpConj [P, hp (TpIn (EVar vz, EVar vx))]))])
  in
    PedestalDefinitions.new_class_binder_definition {
      name = "def_description_binder", symbol = "Description", var = vx, body_var = vP, aux_bound = [vz],
      rhs = EInject (HC (CpKappa (Fm_TyBound_id (TyBound_id (TyVariable_id (vz, TClass), body)))))
    }
  end;

val def_power_class_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_class_definition {
      name = "def_power_class",
      params = [vK],
      extra_bound = [vx],
      lhs = fn [K] => EInject (CHPower K)
             | _ => raise (excErr "def_power_class: arity mismatch"),
      rhs = fn [K] => (fn [x] =>
        EInject (HC (CpKappa (ClassBound x (EInject (HPSub (EVar x, K))))))
       | _ => raise (excErr "def_power_class: extra_bound mismatch"))
       | _ => raise (excErr "def_power_class: params mismatch")
    }
  end;

(* ------------------------------------------------------------------------------------------
   Symbols mentioned by the primitive axioms, and everything their definitions use (TKT-8105).
   [WHY] OmegaSetAx speaks about omega, PairSetAx about {a, b}, SizeLimElimAx about
   |.| and <, TarskiAx about "universe", EpsIndAx about V.  The meaning of
   such an axiom is fixed by the definition of the symbol, so that definition is part of the
   trusted theory: it is registered here, at pedestal load time, and the "already defined" check in
   PedestalDefinitions refuses any later definition of the same head (e.g. omega := V).  The list is
   the dependency closure of those heads; the library refers to these certificates by name.
   ------------------------------------------------------------------------------------------ *)

(* the binder of the comprehension {vx | cofo} *)
fun mkka (vx : Variable) (cofo : Truth.Expression) = (ClassBound vx cofo);

val eOmega : Class.Expression = EInject (CHOmega);
val eOn : Class.Expression = EInject (CHOn);
val eSets : Class.Expression = EInject (CHSets);
val eEmptySet : Class.Expression = EInject (CHEmptySet);

(* def_is_proper_class:
   forall (K:Class), (K proper) <-> ~(K set) *)
val def_proper_class_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_pred_definition {
      name = "def_is_proper_class",
      params = [vK],
      extra_bound = [],
      lhs = fn [K] => EInject (HPProper K)
             | _ => raise (excErr "def_is_proper_class: arity mismatch"),
      rhs = fn [K] => (fn _ =>
        EInject (HP (TpNeg (EInject (HPSet K)))))
       | _ => raise (excErr "def_is_proper_class: params mismatch")
    }
  end;

(* def_empty_set:
   emptyset = {x | Bot} *)
val def_empty_set_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_class_definition {
      name = "def_empty_set",
      params = [],
      extra_bound = [vx],
      lhs = fn _ => EInject (CHEmptySet),
      rhs = fn _ => (fn [x0] =>
        EInject (HC (CpKappa (ClassBound x0 (EInject (HP TpBot)))))
       | _ => raise (excErr "def_empty_set: extra_bound mismatch"))
    }
  end;

(* def_universal_class:
   V = {x | Top} *)
val def_universal_class_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_class_definition {
      name = "def_universal_class",
      params = [],
      extra_bound = [vx],
      lhs = fn _ => EInject (CHSets),
      rhs = fn _ => fn [x0] =>
        EInject (HC (CpKappa (ClassBound x0 (EInject (HP TpTop)))))
       | _ => raise (excErr "def_universal_class: arity mismatch")
    }
  end;

(* def_transitive_class:
   forall (A:Class), (A transitive) <-> forall (B:Class), ((B in A) -> (B c= A)) *)
val def_transitive_class_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_pred_definition {
      name = "def_transitive_class",
      params = [vA],
      extra_bound = [vB],
      lhs = fn [A] => EInject (HPTrans A)
             | _ => raise (excErr "def_transitive_class: arity mismatch"),
      rhs = fn [A] => (fn [B] =>
        Fora (TyVariable_id (B, TClass))
          (EInject (HP (TpImpl (
            EInject (HP (TpIn (EVar B, A))),
            EInject (HPSub (EVar B, A))
          ))))
       | _ => raise (excErr "def_transitive_class: extra_bound mismatch"))
       | _ => raise (excErr "def_transitive_class: params mismatch")
    }
  end;

(* def_ordinal_class:
   forall (A:Class), (A ordinal) <-> ((A transitive) /\ forall (B:Class), ((B in A) -> (B transitive))) *)
val def_ordinal_class_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_pred_definition {
      name = "def_ordinal_class",
      params = [vA],
      extra_bound = [vB],
      lhs = fn [A] => EInject (HPOrd A)
             | _ => raise (excErr "def_ordinal_class: arity mismatch"),
      rhs = fn [A] => (fn [B] =>
        EInject (HP (TpConj [
          EInject (HPTrans A),
          Fora (TyVariable_id (B, TClass))
            (EInject (HP (TpImpl (
              EInject (HP (TpIn (EVar B, A))),
              EInject (HPTrans (EVar B))
            ))))
        ]))
       | _ => raise (excErr "def_ordinal_class: extra_bound mismatch"))
       | _ => raise (excErr "def_ordinal_class: params mismatch")
    }
  end;

(* def_class_of_ordinals:
   ON = {w | (w ordinal)} *)
val def_class_of_ordinals_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_class_definition {
      name = "def_class_of_ordinals",
      params = [],
      extra_bound = [vw],
      lhs = fn _ => EInject (CHOn),
      rhs = fn _ => (fn [w] =>
        EInject (HC (CpKappa (ClassBound w (EInject (HPOrd (EVar w))))))
       | _ => raise (excErr "def_class_of_ordinals: extra_bound mismatch"))
    }
  end;

(* def_unary_union:
   forall (K:Class), U(K) = {x | exists (y:Class), ((y in K) /\ (x in y))} *)
val def_unary_union_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_class_definition {
      name = "def_unary_union",
      params = [vK],
      extra_bound = [vx, vy],
      lhs = fn [K] => EInject (CHUnion K)
             | _ => raise (excErr "def_unary_union: arity mismatch"),
      rhs = fn [K] => (fn [x, y] =>
        EInject (HC (CpKappa (ClassBound x (EInject (HP (TpExis (Fm_TyBound_id (TyBound_id (
            TyVariable_id (y, TClass),
            EInject (HP (TpConj [
              EInject (HP (TpIn (EVar y, K))),
              EInject (HP (TpIn (EVar x, EVar y)))
            ]))
          )))))))))
       | _ => raise (excErr "def_unary_union: extra_bound mismatch"))
       | _ => raise (excErr "def_unary_union: params mismatch")
    }
  end;

(* def_unary_intersection:
   forall (K:Class), Inter(K) = {x | forall (y:Class), ((y in K) -> (x in y))} *)
val def_unary_intersection_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_class_definition {
      name = "def_unary_intersection",
      params = [vK],
      extra_bound = [vx, vy],
      lhs = fn [K] => EInject (CHInter K)
             | _ => raise (excErr "def_unary_intersection: arity mismatch"),
      rhs = fn [K] => (fn [x, y] =>
        EInject (HC (CpKappa (ClassBound x (EInject (HP (TpFora (Fm_TyBound_id (TyBound_id (
            TyVariable_id (y, TClass),
            EInject (HP (TpImpl (
              EInject (HP (TpIn (EVar y, K))),
              EInject (HP (TpIn (EVar x, EVar y)))
            )))
          )))))))))
       | _ => raise (excErr "def_unary_intersection: extra_bound mismatch"))
       | _ => raise (excErr "def_unary_intersection: params mismatch")
    }
  end;

(* def_singleton_set (with backward-compatible alias "def_singleton"):
   forall (a:Class), {a} = {x | x = a} *)
val def_singleton_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_class_definition {
      name = "def_singleton_set",
      params = [va],
      extra_bound = [vx],
      lhs = fn [a] => EInject (CHSingleton a)
             | _ => raise (excErr "def_singleton_set: arity mismatch"),
      rhs = fn [a] => (fn [x] =>
        EInject (HC (CpKappa (ClassBound x (EInject (HPEq (EVar x, a))))))
       | _ => raise (excErr "def_singleton_set: extra_bound mismatch"))
       | _ => raise (excErr "def_singleton_set: params mismatch")
    }
  end;

(* def_unordered_pair:
   forall (a:Class) (b:Class), {a, b} = {x | (x = a) \/ (x = b)} *)
val def_upair_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_class_definition {
      name = "def_unordered_pair",
      params = [va, vb],
      extra_bound = [vx],
      lhs = fn [a, b] => EInject (CHUPair (a, b))
             | _ => raise (excErr "def_unordered_pair: arity mismatch"),
      rhs = fn [a, b] => (fn [x] =>
        EInject (HC (CpKappa (mkka x (EInject (HP (TpDisj [
          EInject (HPEq (EVar x, a)),
          EInject (HPEq (EVar x, b))
        ]))))))
       | _ => raise (excErr "def_unordered_pair: extra_bound mismatch"))
       | _ => raise (excErr "def_unordered_pair: params mismatch")
    }
  end;

(* def_binary_union:
   forall (A:Class) (B:Class), (A u B) = {x | (x in A) \/ (x in B)} *)
val def_binunion_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_class_definition {
      name = "def_binary_union",
      params = [vA, vB],
      extra_bound = [vx],
      lhs = fn [A, B] => EInject (CHBinUnion (A, B))
             | _ => raise (excErr "def_binary_union: arity mismatch"),
      rhs = fn [A, B] => (fn [x] =>
        EInject (HC (CpKappa (ClassBound x (EInject (HP (TpDisj [
            EInject (HP (TpIn (EVar x, A))),
            EInject (HP (TpIn (EVar x, B)))
          ]))))))
       | _ => raise (excErr "def_binary_union: extra_bound mismatch"))
       | _ => raise (excErr "def_binary_union: params mismatch")
    }
  end;

(* def_binary_intersection (with backward-compatible alias "def_binary_inter"):
   forall (A:Class) (B:Class), (A n B) = {x | (x in A) /\ (x in B)} *)
val def_bininter_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_class_definition {
      name = "def_binary_intersection",
      params = [vA, vB],
      extra_bound = [vx],
      lhs = fn [A, B] => EInject (CHBinInter (A, B))
             | _ => raise (excErr "def_binary_intersection: arity mismatch"),
      rhs = fn [A, B] => (fn [x] =>
        EInject (HC (CpKappa (ClassBound x (EInject (HP (TpConj [
            EInject (HP (TpIn (EVar x, A))),
            EInject (HP (TpIn (EVar x, B)))
          ]))))))
       | _ => raise (excErr "def_binary_intersection: extra_bound mismatch"))
       | _ => raise (excErr "def_binary_intersection: params mismatch")
    }
  end;

(* def_successor:  forall (a:Class), Succ(a) = (a u {a})
   [WHY] Defined before isIndClass: isIndClass, isNatModel, isLimitOrd, isVStageSequence and
   SetRankLaws say Succ(a) instead of repeating a in a u {a}. *)
fun ord_succ_of (a: Class.Expression) : Class.Expression =
  EInject (HC (CpSymbol ("Succ", false, [EInject (HLO (VClass a))])));

val def_successor_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_class_definition {
      name = "def_successor",
      params = [va],
      extra_bound = [],
      lhs = fn [a] => ord_succ_of a
             | _ => raise (excErr "def_successor: arity mismatch"),
      rhs = fn [a] => (fn _ =>
        EInject (CHBinUnion (a, EInject (CHSingleton a))))
       | _ => raise (excErr "def_successor: params mismatch")
    }
  end;

(* def_set0, ..., def_set26:  set0 = emptyset,  set1 = Succ(set0),  set2 = Succ(set1), ...
   [WHY] Where only distinctness matters (the tags of the Dunaev pair, of mark and of the codes of EncAx),
   statements say set0, set1, set2, ... instead of spelling the von Neumann numerals (#8536). *)
fun set_numeral (k: IntInf.int) : Class.Expression =
  EInject (HC (CpSymbol ("set" ^ IntInf.toString k, false, [])));

fun numeral_definition (k: IntInf.int) (rhs_term: Class.Expression) : PedestalDefinitions.def_cert =
  PedestalDefinitions.new_class_definition {
    name = "def_set" ^ IntInf.toString k,
    params = [],
    extra_bound = [],
    lhs = fn _ => set_numeral k,
    rhs = fn _ => (fn _ => rhs_term)
  };

(* the definition of setk is at the place k: one for each tag of EncAx *)
val numeral_certs : PedestalDefinitions.def_cert list =
  List.tabulate (27, fn place =>
    let val k = IntInf.fromInt place
    in numeral_definition k (if k = 0 then EInject CHEmptySet else ord_succ_of (set_numeral (k - 1))) end);
val def_set0_cert : PedestalDefinitions.def_cert = List.nth (numeral_certs, 0);
val def_set1_cert : PedestalDefinitions.def_cert = List.nth (numeral_certs, 1);
val def_set2_cert : PedestalDefinitions.def_cert = List.nth (numeral_certs, 2);

(* Tags and the Dunaev pair, up to def_dunaev_opair_cert: explained in mktd1/library/ordered_pairs.ML.
   def_tagged_element is one element with its tag n; mark(A,n) has a header beside these. *)
fun tagged_element (a, n) =
  EInject (HC (CpSymbol ("TaggedElement", false,
    List.map (fn t => EInject (HLO (VClass t))) [a, n])));

val def_tagged_element_cert = let open GlobVar in
  PedestalDefinitions.new_class_definition {
    name = "def_tagged_element", params = [va, vn], extra_bound = [],
    lhs = fn [a, n] => tagged_element (a, n) | _ => raise Fail "TaggedElement arity",
    rhs = fn [a, n] => (fn [] =>
      let fun singleton x = EInject (CHSingleton x)
      in EInject (CHUPair (singleton (singleton (singleton a)), n)) end
      | _ => raise Fail "TaggedElement binders") | _ => raise Fail "TaggedElement arguments"
  }
end;

(* def_mark:  mark(A, n) = {{set0, n}} u {x | exists a. (a in A) /\ (x = {{{a}}, n})} *)
fun mark_of (A: Class.Expression, n: Class.Expression) : Class.Expression =
  EInject (HC (CpSymbol ("mark", false, [EInject (HLO (VClass A)), EInject (HLO (VClass n))])));

val def_mark_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_class_definition {
      name = "def_mark",
      params = [vA, vn],
      extra_bound = [vx, va],
      lhs = fn [A, n] => mark_of (A, n)
             | _ => raise (excErr "def_mark: arity mismatch"),
      rhs = fn [A, n] => (fn [x, a] =>
        let
          fun sng t = EInject (CHSingleton t)
          fun up (t1, t2) = EInject (CHUPair (t1, t2))
          val hdr = sng (up (set_numeral 0, n))
          val tagged_elem = tagged_element (EVar a, n)
          val cofo =
            Exis (TyVariable_id (a, TClass))
              (EInject (HP (TpConj [
                EInject (HP (TpIn (EVar a, A))),
                EInject (HPEq (EVar x, tagged_elem))
              ])))
        in
          EInject (CHBinUnion (hdr, EInject (HC (CpKappa (mkka x cofo)))))
        end
       | _ => raise (excErr "def_mark: extra_bound mismatch"))
       | _ => raise (excErr "def_mark: params mismatch")
    }
  end;

(* def_dunaev_ordered_pair:  (A, B) = mark(A, set1) u mark(B, set2) *)
val def_dunaev_opair_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_class_definition {
      name = "def_dunaev_ordered_pair",
      params = [vA, vB],
      extra_bound = [],
      lhs = fn [A, B] => EInject (CHOPair (A, B))
             | _ => raise (excErr "def_dunaev_ordered_pair: arity mismatch"),
      rhs = fn [A, B] => (fn _ =>
        EInject (CHBinUnion (mark_of (A, set_numeral 1), mark_of (B, set_numeral 2))))
       | _ => raise (excErr "def_dunaev_ordered_pair: params mismatch")
    }
  end;

(* The bits in front of a list n, by definitions that each use the ones before:
     def_bit_0, def_bit_1                  Bit0(n) = (set0, n)
     def_bits_00, ..., def_bits_11         Bits01(n) = Bit0(Bit1(n))
     def_bits_0000, ..., def_bits_1111     Bits0111(n) = Bits01(Bits11(n))
   [WHY] EncAx writes the name of a variable or symbol as its bits; two of the last functions write one character, so
   that the axioms stay short (#8536). *)
fun digits (0: int) (_: int) : int list = []
  | digits count k = digits (count - 1) (k div 2) @ [k mod 2];
val four_bits : int -> int list = digits 4;
fun bits_digits (count: int) (k: int) : string = String.concat (List.map Int.toString (digits count k));
(* the last count bits of k in front of n *)
fun bits_before (count: int) (k: int) (n: Class.Expression) : Class.Expression =
  EInject (HC (CpSymbol ((if count = 1 then "Bit" else "Bits") ^ bits_digits count k, false,
    [EInject (HLO (VClass n))])));
val bits_in_front : int -> Class.Expression -> Class.Expression = bits_before 4;

fun bits_definition (count: int) (rhs_term: int -> Class.Expression -> Class.Expression) (k: int) : PedestalDefinitions.def_cert =
  PedestalDefinitions.new_class_definition {
    name = (if count = 1 then "def_bit_" else "def_bits_") ^ bits_digits count k,
    params = [GlobVar.vn],
    extra_bound = [],
    lhs = fn [n] => bits_before count k n
           | _ => raise (excErr "def_bits: arity mismatch"),
    rhs = fn [n] => (fn _ => rhs_term k n)
     | _ => raise (excErr "def_bits: params mismatch")
  };
(* the definition of the bits of k is at the place k *)
val bit_certs : PedestalDefinitions.def_cert list =
  List.tabulate (2, bits_definition 1 (fn k => fn n => EInject (CHOPair (set_numeral (IntInf.fromInt k), n))));
val two_bits_certs : PedestalDefinitions.def_cert list =
  List.tabulate (4, bits_definition 2 (fn k => fn n => bits_before 1 (k div 2) (bits_before 1 (k mod 2) n)));
val bits_certs : PedestalDefinitions.def_cert list =
  List.tabulate (16, bits_definition 4 (fn k => fn n => bits_before 2 (k div 4) (bits_before 2 (k mod 4) n)));

(* def_big_domain:
   forall (F:Class), Dom(F) = {x | exists (b:Class), ((x, b) in F)} *)
val def_big_domain_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_class_definition {
      name = "def_big_domain",
      params = [vF],
      extra_bound = [vx, vb],
      lhs = fn [F] => EInject (CHDom F)
             | _ => raise (excErr "def_big_domain: arity mismatch"),
      rhs = fn [F] => (fn [x, b] =>
        EInject (HC (CpKappa (ClassBound x (EInject (HP (TpExis (Fm_TyBound_id (TyBound_id (
            TyVariable_id (b, TClass),
            EInject (HP (TpIn (EInject (CHOPair (EVar x, EVar b)), F)))
          )))))))))
       | _ => raise (excErr "def_big_domain: extra_bound mismatch"))
       | _ => raise (excErr "def_big_domain: params mismatch")
    }
  end;

(* def_value_at_arg:
   forall (F:Class) (a:Class),
     F(a) = (if exists (s:Class), ((a, s) in F) then U {s | (a, s) in F} else V fi) *)
val def_value_at_arg_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_class_definition {
      name = "def_value_at_arg",
      params = [vF, va],
      extra_bound = [vs],
      lhs = fn [F, a] => EInject (CHValOf (F, a))
             | _ => raise (excErr "def_value_at_arg: arity mismatch"),
      rhs = fn [F, a] => (fn [s] =>
        let
          val con =
            Exis (TyVariable_id (s, TClass))
              (EInject (HP (TpIn (EInject (CHOPair (a, EVar s)), F))))
          val valu =
            EInject (CHUnion (
              EInject (HC (CpKappa (ClassBound s (EInject (HP (TpIn (EInject (CHOPair (a, EVar s)), F)))))))
            ))
        in
          EIf (con, valu, eSets)
        end
       | _ => raise (excErr "def_value_at_arg: extra_bound mismatch"))
       | _ => raise (excErr "def_value_at_arg: params mismatch")
    }
  end;

(* def_relational_image:
   forall (f:Class) (A:Class), f[A] = {b | exists (a:Class), ((a in A) /\ (f(a) = b))} *)
val def_relational_image_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_class_definition {
      name = "def_relational_image",
      params = [vF, vA],
      extra_bound = [vb, va],
      lhs = fn [f, A] => EInject (CHImage (f, A))
             | _ => raise (excErr "def_relational_image: arity mismatch"),
      rhs = fn [f, A] => (fn [b, a] =>
        EInject (HC (CpKappa (ClassBound b (Exis (TyVariable_id (a, TClass))
            (EInject (HP (TpConj [
              EInject (HP (TpIn (EVar a, A))),
              EInject (HPEq (EInject (CHValOf (f, EVar a)), EVar b))
            ])))))))
       | _ => raise (excErr "def_relational_image: extra_bound mismatch"))
       | _ => raise (excErr "def_relational_image: params mismatch")
    }
  end;

(* def_set_valued_domain:
   forall (F:Class), dom(F) = {x | F(x) set} *)
val def_set_valued_domain_cert : PedestalDefinitions.def_cert =
  let open GlobVar in
    PedestalDefinitions.new_class_definition {
      name = "def_set_valued_domain", params = [vF], extra_bound = [vx],
      lhs = fn [F] => EInject (CHSetDom F) | _ => raise (excErr "def_set_valued_domain: arity mismatch"),
      rhs = fn [F] => (fn [x] => EInject (HC (CpKappa (ClassBound x (Set (EInject (CHValOf (F, EVar x)))))))
                       | _ => raise (excErr "def_set_valued_domain: extra_bound mismatch"))
             | _ => raise (excErr "def_set_valued_domain: params mismatch")
    }
  end;

(* def_set_valued_range:
   forall (F:Class), ran(F) = F[dom(F)] *)
val def_set_valued_range_cert : PedestalDefinitions.def_cert =
  let open GlobVar in
    PedestalDefinitions.new_class_definition {
      name = "def_set_valued_range", params = [vF], extra_bound = [],
      lhs = fn [F] => EInject (CHSetRan F) | _ => raise (excErr "def_set_valued_range: arity mismatch"),
      rhs = fn [F] => (fn [] => EInject (CHImage (F, EInject (CHSetDom F)))
                       | _ => raise (excErr "def_set_valued_range: extra_bound mismatch"))
             | _ => raise (excErr "def_set_valued_range: params mismatch")
    }
  end;

(* def_is_singleton:
   forall (s:Class), (s singleton) <-> exists! (x:Class), (x in s) *)
val def_is_singleton_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_pred_definition {
      name = "def_is_singleton",
      params = [vs],
      extra_bound = [vx],
      lhs = fn [s] => EInject (HPSingleton s)
             | _ => raise (excErr "def_is_singleton: arity mismatch"),
      rhs = fn [s] => (fn [x] =>
        EInject (HP (TpBinder ("ExistsUnique", Fm_TyBound_id (TyBound_id (
          TyVariable_id (x, TClass),
          EInject (HP (TpIn (EVar x, s)))
        )))))
       | _ => raise (excErr "def_is_singleton: extra_bound mismatch"))
       | _ => raise (excErr "def_is_singleton: params mismatch")
    }
  end;

(* def_is_set_valued (with backward-compatible alias "def_set_valued"):
   forall (F:Class), (F set-valued) <-> forall (x:Class), ((x in Dom(F)) -> (F(x) set)) *)
val def_set_valued_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_pred_definition {
      name = "def_is_set_valued",
      params = [vF],
      extra_bound = [vx],
      lhs = fn [F] => EInject (HPSetValued F)
             | _ => raise (excErr "def_is_set_valued: arity mismatch"),
      rhs = fn [F] => (fn [x] =>
        Fora (TyVariable_id (x, TClass))
          (EInject (HP (TpImpl (
            EInject (HP (TpIn (EVar x, EInject (CHDom F)))),
            EInject (HPSet (EInject (CHValOf (F, EVar x))))
          ))))
       | _ => raise (excErr "def_is_set_valued: extra_bound mismatch"))
       | _ => raise (excErr "def_is_set_valued: params mismatch")
    }
  end;

(* def_has_concentrated_values:
   forall (F:Class), (F concentrated set values) <->
     forall (x:Class), ((x in Dom(F)) -> ((F(x) set) -> exists! (y:Class), ((x, y) in F))) *)
val def_has_concentrated_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_pred_definition {
      name = "def_has_concentrated_values",
      params = [vF],
      extra_bound = [vx, vy],
      lhs = fn [F] => EInject (HPConcentrated F)
             | _ => raise (excErr "def_has_concentrated_values: arity mismatch"),
      rhs = fn [F] => (fn [x, y] =>
        Fora (TyVariable_id (x, TClass))
          (EInject (HP (TpImpl (
            EInject (HP (TpIn (EVar x, EInject (CHDom F)))),
            EInject (HP (TpImpl (
              EInject (HPSet (EInject (CHValOf (F, EVar x)))),
              EInject (HP (TpBinder ("ExistsUnique", Fm_TyBound_id (TyBound_id (
                TyVariable_id (y, TClass),
                EInject (HP (TpIn (EInject (CHOPair (EVar x, EVar y)), F)))
              )))))
            )))
          ))))
       | _ => raise (excErr "def_has_concentrated_values: extra_bound mismatch"))
       | _ => raise (excErr "def_has_concentrated_values: params mismatch")
    }
  end;

(* def_flat_values (with backward-compatible alias "def_flat"):
   forall (F:Class), (F flat proper values) <->
     forall (x:Class), ((x in Dom(F)) -> ((F(x) proper) -> forall (b:Class), (((x, b) in F) -> (b singleton)))) *)
val def_flat_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_pred_definition {
      name = "def_flat_values",
      params = [vF],
      extra_bound = [vx, vb],
      lhs = fn [F] => EInject (HPFlat F)
             | _ => raise (excErr "def_flat_values: arity mismatch"),
      rhs = fn [F] => (fn [x, b] =>
        Fora (TyVariable_id (x, TClass))
          (EInject (HP (TpImpl (
            EInject (HP (TpIn (EVar x, EInject (CHDom F)))),
            EInject (HP (TpImpl (
              EInject (HPProper (EInject (CHValOf (F, EVar x)))),
              Fora (TyVariable_id (b, TClass))
                (EInject (HP (TpImpl (
                  EInject (HP (TpIn (EInject (CHOPair (EVar x, EVar b)), F))),
                  EInject (HPSingleton (EVar b))
                ))))
            )))
          ))))
       | _ => raise (excErr "def_flat_values: extra_bound mismatch"))
       | _ => raise (excErr "def_flat_values: params mismatch")
    }
  end;

(* def_pure_graph (#8158): forall (G:Class), isPureGraph(G) <->
     forall z. z in G -> exists a b. Set a /\ Set b /\ z = (a, b)
   [WHY] Concentration and flatness speak only about the pairs of a class; without purity a
   family could hold members that are no pairs ({{0}} is then a family with no pairs, different
   from the empty family with the same domain and values). Pedestal level because def_family uses it. *)
val def_pure_graph_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
    fun hp p = EInject (HP p)
    fun ex v f = Exis (TyVariable_id (v, TClass)) f
  in
    PedestalDefinitions.new_pred_definition {
      name = "def_pure_graph",
      params = [vG],
      extra_bound = [vz, va, vb],
      lhs = fn [G] => hp (TpSymbol ("isPureGraph", false, [EInject (HLO (VClass G))]))
             | _ => raise (excErr "def_pure_graph: arity mismatch"),
      rhs = fn [G] => (fn [z, a, b] =>
                         Fora (TyVariable_id (z, TClass))
                           (hp (TpImpl (hp (TpIn (EVar z, G)),
                             ex a (ex b (hp (TpConj [EInject (HPSet (EVar a)),
                                           hp (TpConj [EInject (HPSet (EVar b)),
                                             EInject (HPEq (EVar z, EInject (CHOPair (EVar a, EVar b))))])]))))))
                        | _ => raise (excErr "def_pure_graph: extra_bound mismatch"))
             | _ => raise (excErr "def_pure_graph: params mismatch")
    }
  end;

(* def_family:
   forall (F:Class), (F family) <->
     ((F concentrated set values) /\ ((F flat proper values) /\ isPureGraph(F)))
   [WHY] isPureGraph added: with it, a family is determined by its domain
   and its values (thm_family_ext). *)
val def_family_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_pred_definition {
      name = "def_family",
      params = [vF],
      extra_bound = [],
      lhs = fn [F] => EInject (HPFamily F)
             | _ => raise (excErr "def_family: arity mismatch"),
      rhs = fn [F] => (fn _ =>
        EInject (HP (TpConj [
          EInject (HPConcentrated F),
          EInject (HP (TpConj [
            EInject (HPFlat F),
            EInject (HP (TpSymbol ("isPureGraph", false, [EInject (HLO (VClass F))])))
          ]))
        ])))
       | _ => raise (excErr "def_family: params mismatch")
    }
  end;

(* def_class_function:
   forall (F:Class), (F class-function) <-> ((F family) /\ (F set-valued)) *)
val def_class_function_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_pred_definition {
      name = "def_class_function",
      params = [vF],
      extra_bound = [],
      lhs = fn [F] => EInject (HPClassFunc F)
             | _ => raise (excErr "def_class_function: arity mismatch"),
      rhs = fn [F] => (fn _ =>
        EInject (HP (TpConj [
          EInject (HPFamily F),
          EInject (HPSetValued F)
        ])))
       | _ => raise (excErr "def_class_function: params mismatch")
    }
  end;

(* def_injective (defined with the at-most-one quantifier):
   forall (F:Class), (F injective) <-> forall (y:Class), !(x:Class). ((x in Dom(F)) /\ (F(x) = y))
   Every value has at most one argument in the domain; F need not be a class-function. *)
val def_injective_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_pred_definition {
      name = "def_injective",
      params = [vF],
      extra_bound = [vx, vy],
      lhs = fn [F] => EInject (HPInjective F)
             | _ => raise (excErr "def_injective: arity mismatch"),
      rhs = fn [F] => (fn [x, y] =>
        let
          val preimage =
            EInject (HP (TpConj [
              EInject (HP (TpIn (EVar x, EInject (CHDom F)))),
              EInject (HPEq (EInject (CHValOf (F, EVar x)), EVar y))]))
        in
          Fora (TyVariable_id (y, TClass))
            (EInject (HP (TpBinder ("AtMostOne",
               Fm_TyBound_id (TyBound_id (TyVariable_id (x, TClass), preimage))))))
        end
       | _ => raise (excErr "def_injective: extra_bound mismatch"))
       | _ => raise (excErr "def_injective: params mismatch")
    }
  end;

(* def_class_injection: forall (F:Class), (F class-injection) <-> ((F class-function) /\ (F injective)) *)
val def_class_injection_cert : PedestalDefinitions.def_cert =
  let open GlobVar in
    PedestalDefinitions.new_pred_definition {
      name = "def_class_injection", params = [vF], extra_bound = [],
      lhs = fn [F] => EInject (HPClassInjection F) | _ => raise Fail "def_class_injection: arity",
      rhs = fn [F] => (fn [] => And (EInject (HPClassFunc F)) (EInject (HPInjective F))
                         | _ => raise Fail "def_class_injection: binders")
             | _ => raise Fail "def_class_injection: arguments"
    }
  end;

(* A class map has precisely the displayed domain. The codomain bounds its range. *)
fun fmClassMap (g, a, b) =
  EInject (HP (TpSymbol ("ClassMap", false,
    List.map (fn t => EInject (HLO (VClass t))) [g,a,b])));

val def_class_map_cert = let open GlobVar in
  PedestalDefinitions.new_pred_definition {
    name = "def_class_map", params = [vG,vA,vB], extra_bound = [],
    lhs = fn [g,a,b] => fmClassMap (g,a,b) | _ => raise Fail "ClassMap arity",
    rhs = fn [g,a,b] => (fn [] =>
      And (EInject (HPClassFunc g))
          (And (Eq (EInject (CHSetDom g)) a) (Sub (EInject (CHSetRan g)) b))
      | _ => raise Fail "ClassMap binders") | _ => raise Fail "ClassMap arguments"
  }
end;

val def_card_lesseq_cert = let open GlobVar in
  PedestalDefinitions.new_pred_definition {
    name = "def_card_less_eq", params = [vA,vB], extra_bound = [vG],
    lhs = fn [a,b] => EInject (HPLessEq (a,b)) | _ => raise Fail "cardinal comparison arity",
    rhs = fn [a,b] => (fn [g] => Exis (TyVariable_id (g,TClass))
      (And (fmClassMap (EVar g,a,b)) (EInject (HPInjective (EVar g))))
      | _ => raise Fail "cardinal comparison binder") | _ => raise Fail "cardinal comparison arguments"
  }
end;

(* def_cardinality:
   forall (K:Class), |K| = (ON n Inter({a | (a in ON) /\ (K <= a)})) *)
val def_cardinality_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_class_definition {
      name = "def_cardinality",
      params = [vK],
      extra_bound = [va],
      lhs = fn [K] => EInject (CHCard K)
             | _ => raise (excErr "def_cardinality: arity mismatch"),
      rhs = fn [K] => (fn [a] =>
        EInject (CHBinInter (
          EInject (CHOn),
          EInject (CHInter (
            EInject (HC (CpKappa (ClassBound a (EInject (HP (TpConj [
                EInject (HP (TpIn (EVar a, EInject (CHOn)))),
                EInject (HPLessEq (K, EVar a))
              ]))))))
          ))
        ))
       | _ => raise (excErr "def_cardinality: extra_bound mismatch"))
       | _ => raise (excErr "def_cardinality: params mismatch")
    }
  end;

(* def_card_less:
   forall (A:Class) (B:Class), (A < B) <-> ~(B <= A) *)
val def_card_less_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_pred_definition {
      name = "def_card_less",
      params = [vA, vB],
      extra_bound = [],
      lhs = fn [A, B] => EInject (HPLess (A, B))
             | _ => raise (excErr "def_card_less: arity mismatch"),
      rhs = fn [A, B] => (fn _ =>
        EInject (HP (TpNeg (EInject (HPLessEq (B, A))))))
       | _ => raise (excErr "def_card_less: params mismatch")
    }
  end;

(* def_hereditary_class:
   forall (A:Class), isHereditary(A) <-> forall (B:Class), ((B in A) -> forall (X:Class), ((X c= B) -> (X in A))) *)
val def_hereditary_class_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_pred_definition {
      name = "def_hereditary_class",
      params = [vA],
      extra_bound = [vB, vX],
      lhs = fn [A] => EInject (HPHereditary A)
             | _ => raise (excErr "def_hereditary_class: arity mismatch"),
      rhs = fn [A] => (fn [B, X] =>
        Fora (TyVariable_id (B, TClass))
          (EInject (HP (TpImpl (
            EInject (HP (TpIn (EVar B, A))),
            Fora (TyVariable_id (X, TClass))
              (EInject (HP (TpImpl (
                EInject (HPSub (EVar X, EVar B)),
                EInject (HP (TpIn (EVar X, A)))
              ))))
          ))))
       | _ => raise (excErr "def_hereditary_class: extra_bound mismatch"))
       | _ => raise (excErr "def_hereditary_class: params mismatch")
    }
  end;

(* def_powerful_class:
   forall (U:Class), isPowerful(U) <-> forall (B:Class), ((B in U) -> (Pow(B) in U)) *)
val def_powerful_class_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_pred_definition {
      name = "def_powerful_class",
      params = [vU],
      extra_bound = [vB],
      lhs = fn [U] => EInject (HPPowerful U)
             | _ => raise (excErr "def_powerful_class: arity mismatch"),
      rhs = fn [U] => (fn [B] =>
        Fora (TyVariable_id (B, TClass))
          (EInject (HP (TpImpl (
            EInject (HP (TpIn (EVar B, U))),
            EInject (HP (TpIn (EInject (CHPower (EVar B)), U)))
          ))))
       | _ => raise (excErr "def_powerful_class: extra_bound mismatch"))
       | _ => raise (excErr "def_powerful_class: params mismatch")
    }
  end;

(* def_pairful_class:
   forall (U:Class), isPairful(U) <-> forall (A:Class) (B:Class), (((A in U) /\ (B in U)) -> ({A,B} in U)) *)
val def_pairful_class_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_pred_definition {
      name = "def_pairful_class",
      params = [vU],
      extra_bound = [vA, vB],
      lhs = fn [U] => EInject (HPPairful U)
             | _ => raise (excErr "def_pairful_class: arity mismatch"),
      rhs = fn [U] => (fn [A, B] =>
        Fora (TyVariable_id (A, TClass))
          (Fora (TyVariable_id (B, TClass))
            (EInject (HP (TpImpl (
              EInject (HP (TpConj [
                EInject (HP (TpIn (EVar A, U))),
                EInject (HP (TpIn (EVar B, U)))
              ])),
              EInject (HP (TpIn (EInject (CHUPair (EVar A, EVar B)), U)))
            )))))
       | _ => raise (excErr "def_pairful_class: extra_bound mismatch"))
       | _ => raise (excErr "def_pairful_class: params mismatch")
    }
  end;

(* def_tight_class:
   forall (U:Class), isTight(U) <-> forall (B:Class), ((B c= U) -> ((B < U) <-> (B in U))) *)
val def_tight_class_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_pred_definition {
      name = "def_tight_class",
      params = [vU],
      extra_bound = [vB],
      lhs = fn [U] => EInject (HPTight U)
             | _ => raise (excErr "def_tight_class: arity mismatch"),
      rhs = fn [U] => (fn [B] =>
        Fora (TyVariable_id (B, TClass))
          (EInject (HP (TpImpl (
            EInject (HPSub (EVar B, U)),
            EInject (HP (TpIff (
              EInject (HPLess (EVar B, U)),
              EInject (HP (TpIn (EVar B, U)))
            )))
          ))))
       | _ => raise (excErr "def_tight_class: extra_bound mismatch"))
       | _ => raise (excErr "def_tight_class: params mismatch")
    }
  end;

(* def_inductive_class:
   forall (X:Class), isIndClass(X) <-> ((emptyset in X) /\ forall (a:Class), ((a in X) -> (Succ(a) in X))) *)
val def_inductive_class_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_pred_definition {
      name = "def_inductive_class",
      params = [vX],
      extra_bound = [va],
      lhs = fn [X] => EInject (HPInd X)
             | _ => raise (excErr "def_inductive_class: arity mismatch"),
      rhs = fn [X] => (fn [a] =>
        EInject (HP (TpConj [
          EInject (HP (TpIn (eEmptySet, X))),
          Fora (TyVariable_id (a, TClass))
            (EInject (HP (TpImpl (
              EInject (HP (TpIn (EVar a, X))),
              EInject (HP (TpIn (ord_succ_of (EVar a), X)))
            ))))
        ]))
       | _ => raise (excErr "def_inductive_class: extra_bound mismatch"))
       | _ => raise (excErr "def_inductive_class: params mismatch")
    }
  end;

(* def_omega:
   forall (x:Class), ((x in omega) <-> forall (Q:Class), (isIndClass(Q) -> (x in Q))) *)
val def_omega_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_membership_class_definition {
      name = "def_omega",
      params = [],
      elem_var = vx,
      extra_bound = [vQ],
      lhs_class = fn _ => eOmega,
      rhs = fn _ => fn elem_term => (fn [Q] =>
        Fora (TyVariable_id (Q, TClass))
          (EInject (HP (TpImpl (
            EInject (HPInd (EVar Q)),
            EInject (HP (TpIn (elem_term, EVar Q)))
          ))))
       | _ => raise (excErr "def_omega: extra_bound mismatch"))
    }
  end;

(* def_class_preuniverse:
   forall (U:Class), (U class-preuniverse) <->
     ((((U transitive) /\ isHereditary(U)) /\ (isPowerful(U) /\ isTight(U))) /\ isPairful(U)) *)
val def_class_preuniverse_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_pred_definition {
      name = "def_class_preuniverse",
      params = [vU],
      extra_bound = [],
      lhs = fn [U] => EInject (HPClassPreuniverse U)
             | _ => raise (excErr "def_class_preuniverse: arity mismatch"),
      rhs = fn [U] => (fn _ =>
        EInject (HP (TpConj [
          EInject (HP (TpConj [
            EInject (HP (TpConj [
              EInject (HPTrans U),
              EInject (HPHereditary U)
            ])),
            EInject (HP (TpConj [
              EInject (HPPowerful U),
              EInject (HPTight U)
            ]))
          ])),
          EInject (HPPairful U)
        ])))
       | _ => raise (excErr "def_class_preuniverse: params mismatch")
    }
  end;

(* def_class_universe:
   forall (U:Class), (U class-universe) <->
     ((omega in U) /\ (U class-preuniverse)) *)
val def_class_universe_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_pred_definition {
      name = "def_class_universe",
      params = [vU],
      extra_bound = [],
      lhs = fn [U] => EInject (HPClassUniverse U)
             | _ => raise (excErr "def_class_universe: arity mismatch"),
      rhs = fn [U] => (fn _ =>
        EInject (HP (TpConj [
          EInject (HP (TpIn (eOmega, U))),
          EInject (HPClassPreuniverse U)
        ])))
       | _ => raise (excErr "def_class_universe: params mismatch")
    }
  end;

val def_universe_cert : PedestalDefinitions.def_cert =
  let open GlobVar in
    PedestalDefinitions.new_pred_definition {
      name = "def_universe", params = [vU], extra_bound = [],
      lhs = fn [U] => EInject (HPUniverse U)
             | _ => raise (excErr "def_universe: arity mismatch"),
      rhs = fn [U] => (fn _ => EInject (HP (TpConj [EInject (HPClassUniverse U), EInject (HPSet U)])))
             | _ => raise (excErr "def_universe: arity mismatch")
    }
  end;

(* A marker list records the values of a family on a finite ordinal domain.
   Quantifying over the family permits proper classes as list entries. *)
val def_class_lists_cert = let open GlobVar in
  PedestalDefinitions.new_pred_definition {
    name = "def_class_lists", params = [vL],
    extra_bound = [vF,vp,vi],
    lhs = fn [l] => EInject (HP (TpSymbol ("isClassList", false, [EInject (HLO (VClass l))])))
          | _ => raise Fail "isClassList arity",
    rhs = fn [l] => (fn [f,p,i] =>
      let val family = EVar f and item = EVar p and index = EVar i
          val domain = EInject (CHDom family)
          val tagged = mark_of (EInject (CHValOf (family,index)), ord_succ_of index)
          val atIndex = Exis (TyVariable_id (i,TClass)) (And (In index domain) (In item tagged))
          val contents = Fora (TyVariable_id (p,TClass)) (Iff (In item l) atIndex)
      in Exis (TyVariable_id (f,TClass))
           (And (EInject (HPFamily family)) (And (In domain (EInject CHOmega)) contents)) end
      | _ => raise Fail "isClassList binders") | _ => raise Fail "isClassList argument"
  }
end;

(* ---------------- end of the definitions of axiom symbols (TKT-8105) ---------------- *)


(** Rule: EqElemAx (axm_equal_elements: forall X Y W, (X = Y) -> ((X in W) -> (Y in W))).
    The equivalence and the law for the right side of "in" (equal classes have the same elements) are
    derived from def_class_eq and def_subclass: RightInSound and LeftInSound in 08_tactics.ML. **)
val EqElemAx_Stmt_Expression : Stmt.Expression =
  let val (X, Y, W) = (CEVar GlobVar.vX, CEVar GlobVar.vY, CEVar GlobVar.vW)
  in closed_class_axiom [GlobVar.vX, GlobVar.vY, GlobVar.vW]
       (Impl (Eq X Y) (Impl (In X W) (In Y W))) end;

(** Rule: HeredityAx (axm_heredity: forall A B, ((A c= B) /\ (B set)) -> (A set)) **)
val HeredityAx_Stmt_Expression : Stmt.Expression =
  let val (A, B) = (CEVar GlobVar.vA, CEVar GlobVar.vB)
  in closed_class_axiom [GlobVar.vA, GlobVar.vB] (Impl (And (Sub A B) (Set B)) (Set A)) end;

(** Rules: limitation of size, one axiom for each direction
      SizeLimElimAx  (axm_size_limitation_elim):  forall X, (X in V) -> (|X| < |V|)
      SizeLimIntroAx (axm_size_limitation_intro): forall X, (|X| < |V|) -> (X in V)
    The equivalence is derived (SizeLimIff, 08_tactics.ML). **)
local
  val X = CEVar GlobVar.vX
  val (is_set, is_small) = (In X Sets, EInject (HPLess (CCard X, CCard Sets)))
in
val SizeLimElimAx_Stmt_Expression : Stmt.Expression = closed_class_axiom [GlobVar.vX] (Impl is_set is_small)
val SizeLimIntroAx_Stmt_Expression : Stmt.Expression = closed_class_axiom [GlobVar.vX] (Impl is_small is_set)
end;

(** Rule: PairSetAx (axm_pair_set: forall A B, ((A set) /\ (B set)) -> ({A,B} set)) **)
val PairSetAx_Stmt_Expression : Stmt.Expression =
  let val (A, B) = (CEVar GlobVar.vA, CEVar GlobVar.vB)
  in closed_class_axiom [GlobVar.vA, GlobVar.vB]
       (Impl (And (Set A) (Set B)) (Set (EInject (CHUPair (A, B))))) end;

(** Rule: OmegaSetAx (axm_omega_is_set: (omega set)) **)
fun OmegaSetAx_Stmt_Expression () : Stmt.Expression =
  Stmt_Expression Fau (Ctx_EQuote (XCtx [])) ((Set (EInject (CHOmega))));

(** Guard of the class conditional (rule IfDef below): phi, A, B must be object-level
    (Fm_0 / Class_0), as for ComprElimAx, so no reflection (TpHolds, FFI, IFV, Enc, ...) can enter
    through the conditional. **)
fun if_ax_guard (rule: string) (phi: Truth.Expression) (A: Class.Expression) (B: Class.Expression) : unit =
  if PedestalDefinitions.is_object_level_fm0 phi
     andalso PedestalDefinitions.is_object_level_class0 A
     andalso PedestalDefinitions.is_object_level_class0 B
  then ()
  else ERROR (rule ^ ": phi, A, B must be object-level (Fm_0 / Class_0)");

(** Rule: TarskiAx (axm_tarski_universes, part of MKTD1A by definition, FACTBOOK section 1):
    forall (x:Class), (x set) --> exists (u:Class), ((u universe) /\ (x in u)) **)
fun TarskiAx_Stmt_Expression () : Stmt.Expression =
  let
    val vx = GlobVar.vx
    val vu = GlobVar.vu
    fun hp t = EInject (HP t)
    val x = EVar vx
    val u = EVar vu
    val body =
      hp (TpImpl (EInject (HPSet x),
        Exis (TyVariable_id (vu, TClass))
          (hp (TpConj [EInject (HPUniverse u), hp (TpIn (x, u))]))))
  in
    Stmt_Expression Fau (Ctx_EQuote (XCtx [])) ((Fora (TyVariable_id (vx, TClass)) body))
  end;


(** Rule: EpsChoiceAx (axm_global_choice), closed over the formula phi (PLAN_9 section 2.5):
      forall (phi : Fm), (exists (x:Class), (x set) /\ [[phi]]) --> (eps x. [[phi]]) in {x | [[phi]]}
    [WHY] (by docs/decided/decisions.txt, "global-choice") eps is a primitive binder (D3)
    and had no axiom, so nothing could be proved about it. This axiom makes eps a global choice
    operator on sets: if some set satisfies phi, eps x. phi is such a set (a member of {x | phi}
    is a set satisfying phi, by ComprIff). Nothing is said when no set satisfies phi. Stating it
    through comprehension avoids a substitution phi[eps x.phi / x] in the pedestal. It is true in
    the structure of mktd1_model.tex (a choice function on the nonempty subsets of V_kappa). **)
fun EpsChoiceAx_Stmt_Expression (x : Variable) : Stmt.Expression =
  formula_below_binder "EpsChoiceAx" x (fn bphi => fn phi =>
    Impl (Exis (TyVariable_id (x, TClass)) (And (Set (CEVar x)) phi)) (In (CEps bphi) (CKappa bphi)));

(** Rule: EpsClassAx (axm_class_epsilon), closed over the formula phi (PLAN_9 section 2.5):
      forall (phi : Fm), (exists (x:Class), [[phi]]) --> [[phi]](|epsC x. [[phi]] / x|)
    [WHY] epsC (glyph s_eps_class) chooses among all classes, with no
    sethood condition. It is a symbol of the language, not an operation of class theory: its
    "domain" is the conglomerate of all classes. The statement uses the explicit substitution
    node (ESubst), which SigmaAx turns into phi[epsC x. phi / x], so the rule needs no
    substitution of its own. True in the structure of mktd1_model.tex with epsC read as a
    choice function on the nonempty collections of classes of the metatheory; comprehension
    stays true for formulas containing epsC there, since every subclass of V_kappa is a class. **)
fun EpsClassAx_Stmt_Expression (x : Variable) : Stmt.Expression =
  formula_below_binder "EpsClassAx" x (fn bphi => fn phi =>
    Impl (Exis (TyVariable_id (x, TClass)) phi)
         (ESubst (phi, EInject (HLO (VClass (CEpsClass bphi))), x)));

(** Rules EncAx (axm_enc_<former>), PLAN 10 step 1 (#8262, docs/want/plans/PLAN_10_ARITHMETISED_PROVABILITY.md):
      forall (alpha beta : Fm), Enc(<[[alpha]] -> [[beta]]>) = (set3, (Enc(alpha), Enc(beta)))
      forall (phi : Fm), Enc(<forall x. [[phi]]>) = (set10, (Enc(<x>), Enc(phi)))             (and so on)
    one closed axiom of F for each former of Fm_0 and Class_0. A code is a Dunaev pair
    (tag, arguments) of sets whose tag is the named von Neumann numeral setk of the former. The arguments of the rule:
      former   a name of enc_formers;
      name     the definition of the symbol or of the binder symbol ("def_power_class"), the sort of the
               value ("class", "formula") for let and explicit substitution, "" otherwise;
      vars     the bound variable, or the variable itself, for the formers that have one.
    [WHY] The code of a name is the list of its bits, 8 for each character, highest first, as nested pairs
    ending in the empty set, written with Bits0000, ..., Bits1111 (def_bits_0000, ...): <x> is (set8, Bits0111(Bits1000(0))).
    One numeral for a whole name would be a tower of Succ as long as its value.
    [WHY] SOUNDNESS: in the structure of mktd1_model.tex Enc is the coding function cod of
    object-level trees into V_omega defined by these equations. Tags, names and argument lists can be read off
    a code, so cod is well defined and injective, and each equation is true. The letters are syntax
    variables, so under restriction R they denote object-level trees. A code variable below the binder of x
    is spliced with capture, which is the tree that cod reads: x must differ from the letters.
    <forall x. phi> and <forall y. phi[y/x]> have different codes; no rule identifies them inside a quotation.
    Enc is reflective, so the axioms are statements of F and never of T.
    [WHY] Two kinds of trees of Fm_0 have no equation: a quantifier whose variable has a type other than
    Class (the type is an expression of its own sort, for which there is no code), and a symbol or binder without a
    definition (it has no arity, no style and no meaning). cod gives them other tags. **)
local
  (* [WHY] SOUNDNESS: only a numeral that has its definition is a tag; a symbol without one could be defined
     later as any class, and two tags could become equal. *)
  fun tag (k: IntInf.int) : Class.Expression =
    if 0 <= k andalso k < IntInf.fromInt (List.length numeral_certs) then set_numeral k
    else raise (excErr "EncAx: the tag has no definition (#8536)")
  fun pair (a, b) = EInject (CHOPair (a, b))
  fun code k arg = pair (tag k, arg)
  fun codes (ts: Class.Expression list) : Class.Expression = List.foldr pair CEmptySet ts
  fun name_code (s: string) : Class.Expression =
    List.foldr (fn (c, rest) => bits_in_front (ord c div 16) (bits_in_front (ord c mod 16) rest)) CEmptySet (String.explode s)
  fun enc_quote (f: Truth.Expression) : Class.Expression = CEnc (EInject (HLO (VTruth_Expression (Fm_EQuote f))))
  fun enc_quote_cl (t: Class.Expression) : Class.Expression = CEnc (EInject (HLO (VClass_Expression (mk_quote t))))
  (* the letter v of sort Fm or Class.Expression, as a part of a quoted tree; Enc(<[[v]]>) is Enc(v) *)
  fun fm v : Truth.Expression = EAnti (EVar v)
  fun cl v : Class.Expression = EAnti (EVar v)
  fun enc_fm v = enc_quote (fm v)
  fun enc_cl v = enc_quote_cl (cl v)
  val (alpha, beta, gamma) = (GlobVar.valpha, GlobVar.vbeta, GlobVar.vgamma)
  fun closed (vs: (Variable * Huge.Col.Expression) list) (lhs: Class.Expression) (rhs: Class.Expression) : Stmt.Expression =
    Stmt_Expression Fau (Ctx_EQuote (XCtx []))
      (List.foldr (fn ((v, ty), g) => Fora (TyVariable_id (v, ty)) g) (Eq lhs rhs) vs)
  val (aF, bF, gF) = ((alpha, TTruth_Expression), (beta, TTruth_Expression), (gamma, TTruth_Expression))
  val (aC, bC, gC) = ((alpha, TClass_Expression), (beta, TClass_Expression), (gamma, TClass_Expression))
  fun hp p : Truth.Expression = EInject (HP p)
  fun binary k mk =
    closed [aF, bF] (enc_quote (hp (mk (fm alpha, fm beta)))) (code k (pair (enc_fm alpha, enc_fm beta)))
  fun refuse why = raise (excErr ("EncAx: " ^ why ^ " (#8262)"))
  fun literal (v: Variable) : string =
    case v of
      IVariable_t (EInject (IName_Expre (HS s))) =>
        if List.exists (fn w => Variable_eq v w) [alpha, beta, gamma]
        then refuse "the variable has the name of a letter of the axiom" else s
    | _ => refuse "the variable name must be literal"
  fun enc_var x = enc_quote_cl (EVar x)
  (* a binder of x (type Class) with the body [[alpha]] *)
  fun binder k quoted x = closed [aF] (quoted (ClassBound x (fm alpha))) (code k (pair (enc_var x, enc_fm alpha)))
  fun named_binder k quoted def is_class x =
    if not (PedestalDefinitions.is_binder_definition def) then refuse ("no binder is defined by " ^ def)
    else if PedestalDefinitions.binder_is_class def <> is_class then refuse ("the binder of " ^ def ^ " has the other sort")
    else
      let val sym = PedestalDefinitions.binder_symbol def
      in closed [aF] (quoted (sym, ClassBound x (fm alpha)))
           (code k (pair (name_code sym, pair (enc_var x, enc_fm alpha)))) end
  fun letters 0 = []
    | letters n = letters (n - 1) @ [vari (salpha ^ Int.toString n)]
  (* A list of n >= 1 formulas: the first member, then the rest of the list, which is a formula with the same connective.
     [WHY] SOUNDNESS: the second part of such a code is always the code of the rest, down to the empty list with its
     own tag, so the code determines the members and their number: /\ [A, B] and /\ [A, /\ [B]] have different codes. *)
  fun members k mk count =
    case Int.fromString count of
      SOME n =>
        if n < 1 orelse Int.toString n <> count then refuse "the number of members must be a numeral from 1 on"
        else
          let val vs = letters n
          in closed (List.map (fn v => (v, TTruth_Expression)) vs) (enc_quote (hp (mk (List.map fm vs))))
               (code k (pair (enc_fm (hd vs), enc_quote (hp (mk (List.map fm (tl vs))))))) end
    | NONE => refuse "the number of members must be a numeral from 1 on"
  (* symbols take class arguments only (validate_pred_lhs_head, validate_class_lhs_head) *)
  fun symbol k def is_class =
    let
      val cert = PedestalDefinitions.lookup_cert def
                 handle PedestalDefinitions.PedestalDefinitionError why => refuse why
      val vs = letters (PedestalDefinitions.def_arity cert)
      val (name, head) = PedestalDefinitions.def_symbol_at cert (List.map cl vs)
                         handle PedestalDefinitions.PedestalDefinitionError why => refuse why
      val lhs =
        case (is_class, head) of
          (true, EInject (HLO (VClass t))) => enc_quote_cl t
        | (false, EInject (HLO (VTruth p))) => enc_quote p
        | _ => refuse ("the symbol of " ^ def ^ " has the other sort")
    in closed (List.map (fn v => (v, TClass_Expression)) vs) lhs (code k (pair (name_code name, codes (List.map enc_cl vs)))) end
  (* let and explicit substitution: the value [[beta]] is outside the scope of x *)
  fun local_binding k mk sort body body_ty enc_body x =
    let
      val (value, value_ty, enc_value) =
        case sort of
          "class" => (VClass (cl beta), TClass_Expression, enc_cl beta)
        | "formula" => (VTruth (fm beta), TTruth_Expression, enc_fm beta)
        | _ => refuse "the sort of the value must be class or formula"
    in closed [(alpha, body_ty), (beta, value_ty)] (mk (body, EInject (HLO value), x))
         (code k (pair (enc_var x, pair (enc_value, enc_body)))) end
  fun in_formula k node sort x =
    local_binding k (enc_quote o node) sort (fm alpha) TTruth_Expression (enc_fm alpha) x
  fun in_class k node sort x =
    local_binding k (enc_quote_cl o node) sort (cl alpha) TClass_Expression (enc_cl alpha) x
  fun statement (former: string, name: string, vars: Variable list) : Stmt.Expression =
    case (former, name, vars) of
      ("bot", "", []) => closed [] (enc_quote (hp TpBot)) (code 0 CEmptySet)
    | ("top", "", []) => closed [] (enc_quote (hp TpTop)) (code 1 CEmptySet)
    | ("neg", "", []) => closed [aF] (enc_quote (hp (TpNeg (fm alpha)))) (code 2 (enc_fm alpha))
    | ("impl", "", []) => binary 3 TpImpl
    | ("and", n, []) => members 4 TpConj n
    | ("or", n, []) => members 5 TpDisj n
    | ("iff", "", []) => binary 6 TpIff
    | ("in", "", []) => closed [aC, bC] (enc_quote (hp (TpIn (cl alpha, cl beta)))) (code 7 (pair (enc_cl alpha, enc_cl beta)))
    | ("variable", "", [x]) => closed [] (enc_var x) (code 8 (name_code (literal x)))
    | ("formula_variable", "", [x]) => closed [] (enc_quote (EVar x)) (code 9 (name_code (literal x)))
    | ("forall", "", [x]) => binder 10 (enc_quote o hp o TpFora) x
    | ("exists", "", [x]) => binder 11 (enc_quote o hp o TpExis) x
    | ("comprehension", "", [x]) => binder 12 (enc_quote_cl o CKappa) x
    | ("set_epsilon", "", [x]) => binder 13 (enc_quote_cl o CEps) x
    | ("class_epsilon", "", [x]) => binder 14 (enc_quote_cl o CEpsClass) x
    | ("operator", def, []) => symbol 15 def true
    | ("predicate", def, []) => symbol 16 def false
    | ("class_binder", def, [x]) => named_binder 17 (enc_quote_cl o EInject o HC o CpBinder) def true x
    | ("formula_binder", def, [x]) => named_binder 18 (enc_quote o hp o TpBinder) def false x
    | ("class_conditional", "", []) =>
        closed [aF, bC, gC] (enc_quote_cl (EIf (fm alpha, cl beta, cl gamma)))
          (code 19 (pair (enc_fm alpha, pair (enc_cl beta, enc_cl gamma))))
    | ("formula_conditional", "", []) =>
        closed [aF, bF, gF] (enc_quote (EIf (fm alpha, fm beta, fm gamma)))
          (code 20 (pair (enc_fm alpha, pair (enc_fm beta, enc_fm gamma))))
    | ("class_substitution", sort, [x]) => in_class 21 ESubst sort x
    | ("formula_substitution", sort, [x]) => in_formula 22 ESubst sort x
    | ("class_let", sort, [x]) => in_class 23 ELet sort x
    | ("formula_let", sort, [x]) => in_formula 24 ELet sort x
    | ("and_empty", "", []) => closed [] (enc_quote (hp (TpConj []))) (code 25 CEmptySet)
    | ("or_empty", "", []) => closed [] (enc_quote (hp (TpDisj []))) (code 26 CEmptySet)
    | _ => refuse ("no axiom for the former " ^ former ^ " with these arguments")
in
  (* in the order of their tags *)
  val enc_formers : string list =
    ["bot", "top", "neg", "impl", "and", "or", "iff", "in", "variable", "formula_variable", "forall", "exists",
     "comprehension", "set_epsilon", "class_epsilon", "operator", "predicate", "class_binder", "formula_binder",
     "class_conditional", "formula_conditional", "class_substitution", "formula_substitution", "class_let", "formula_let",
     "and_empty", "or_empty"]
  fun EncAx_Stmt_Expression (former: string) (name: string) (vars: Variable list) : Stmt.Expression =
    (List.app (ignore o literal) vars; statement (former, name, vars))
end;

(** Rules for the explicit substitution e(|t/x|) (ESubst) and the explicit let-binder
    (let x = t in e) (ELet), operator decision 2026-11-26 (four constructs: explicit/implicit
    let, explicit/implicit substitution; FACTBOOK section 4).
      SigmaAx      |- phi(|t/x|) <-> phi[t/x]
      SigmaClassAx |- A(|t/x|) = A[t/x]
      ZetaAx       |- forall (phi:Fm) (t:Class), (let x = t in [[phi]]) <-> exists (x:Class), ((x = t) /\ [[phi]])
      ZetaClassAx  |- (let x = t in A) = {z | exists (x:Class), ((x = t) /\ (z in A))}
                                              x not free in t; z <> x; z not free in A, t
    Here phi[t/x], A[t/x] is the pedestal's implicit capture-avoiding substitution (04_subst.ML);
    the rule is refused when it would capture or reach into a quotation (it returns NONE).
    [WHY] Soundness: sigma only names the implicit substitution; zeta is the semantic clause of
    let (evaluate the body with x bound to the value of t), and x not free in t keeps t outside
    the scope of the new binder. Formula and class arguments must be object-level (Fm_0 / Class_0);
    ZetaAx has none, its instances are made by ForaL. **)
fun let_subst_guard (rule: string) (body_ok: bool) (t: Class.Expression) : unit =
  if body_ok andalso PedestalDefinitions.is_object_level_class0 t then ()
  else ERROR (rule ^ ": body and t must be object-level (Fm_0 / Class_0)");

fun var_free_in_class (v: Variable) (t: Class.Expression) : bool =
  Class.Expression.isFree (isFree_cons [] (TyVariable_id (v, TClass)) Nat.zero) t;

fun var_free_in_truth (v: Variable) (p: Truth.Expression) : bool =
  Truth.Expression.isFree (isFree_cons [] (TyVariable_id (v, TClass)) Nat.zero) p;

fun lo_of_class (t: Class.Expression) : Large.Obj.Expression = EInject (HLO (VClass t));

fun SigmaAx_Stmt_Expression (phi: Truth.Expression) (t: Class.Expression) (x: Variable) : Stmt.Expression =
  (let_subst_guard "SigmaAx" (PedestalDefinitions.is_object_level_fm0 phi) t;
   case Truth_Expression_subst (lo_of_class t) Nat.zero x phi of
     NONE => ERROR "SigmaAx: the substitution would capture a variable or enter a quotation"
   | SOME phi' =>
       Stmt_Expression Fau (Ctx_EQuote (XCtx []))
         ((EInject (HP (TpIff (ESubst (phi, lo_of_class t, x), phi'))))));

fun SigmaClassAx_Stmt_Expression (A: Class.Expression) (t: Class.Expression) (x: Variable) : Stmt.Expression =
  (let_subst_guard "SigmaClassAx" (PedestalDefinitions.is_object_level_class0 A) t;
   case Class.Expression.simSubst (ssz_cons [] [RSubst (x, lo_of_class t)] Nat.zero) A of
     NONE => ERROR "SigmaClassAx: the substitution would capture a variable or enter a quotation"
   | SOME A' =>
       Stmt_Expression Fau (Ctx_EQuote (XCtx []))
         ((EInject (HPEq (ESubst (A, lo_of_class t, x), A')))));

(* [WHY] Closed over phi and t (#8239); the bound names x and t are arguments, as for ComprElimAx.
   "x not free in t" needs no check: t is put for a variable below the binder of x, and the
   substitution refuses a capture. *)
fun ZetaAx_Stmt_Expression (x: Variable) (t: Variable) : Stmt.Expression =
  if x = t orelse t = GlobVar.vphi then ERROR "ZetaAx: the bound variables x, t, phi must be distinct" else
  formula_below_binder "ZetaAx" x (fn _ => fn phi =>
    Fora (TyVariable_id (t, TClass))
      (Iff (ELet (phi, lo_of_class (EVar t), x))
           (Exis (TyVariable_id (x, TClass)) (And (Eq (EVar x) (EVar t)) phi))));

fun ZetaClassAx_Stmt_Expression (A: Class.Expression) (t: Class.Expression) (x: Variable) (z: Variable) : Stmt.Expression =
  (let_subst_guard "ZetaClassAx" (PedestalDefinitions.is_object_level_class0 A) t;
   if var_free_in_class x t then ERROR "ZetaClassAx: the let-variable must not occur free in t"
   else if Variable_eq z x orelse var_free_in_class z A orelse var_free_in_class z t
   then ERROR "ZetaClassAx: the member variable z must be fresh (z <> x, not free in A or t)"
   else
     let
       fun hp p = EInject (HP p)
       val body = Exis (TyVariable_id (x, TClass))
                    (hp (TpConj [EInject (HPEq (EVar x, t)), hp (TpIn (EVar z, A))]))
       val rhs = EInject (HC (CpKappa (ClassBound z body)))
     in
       Stmt_Expression Fau (Ctx_EQuote (XCtx []))
         ((EInject (HPEq (ELet (A, lo_of_class t, x), rhs))))
     end);

(* [WHY] RETIRED 2026-12-03 (D11 option 2): the defining-axiom rules
   UniqDef (at most one, ticket #8094), ExisUniqDef (exists unique, #8094) and IotaDef (def_description_binder,
   Quine's definite description) are replaced by the binder definitions def_at_most_one_binder,
   def_exists_unique_binder and def_description_binder below and the one rule BinderDef; the statements are the same. *)

(** Rule: BinderDef (D11 option 2), the defining axiom of a registered
    binder symbol B, instantiated at the bound variable x, the body phi and the auxiliary bound
    variables aux:   B x.phi <-> delta[phi/P]   (formula binder)  or  B x.phi = delta[phi/P]
    (class binder); all checks are made by PedestalDefinitions.binder_formula. **)
fun BinderDef_Stmt_Expression (name: string) (x: Variable) (phi: Truth.Expression) (aux: Variable list) : Stmt.Expression =
  Stmt_Expression Fau (Ctx_EQuote (XCtx []))
    (PedestalDefinitions.binder_formula name x phi aux
     handle PedestalDefinitions.PedestalDefinitionError msg => ERROR msg);

(** Rule: IfDef (D12), the definition of the class conditional:
      |- (CIF phi THEN A ELSE B FI) = {z | (phi /\ z in A) \/ (~phi /\ z in B)}
    for object-level phi, A, B and a variable z that is not free in phi, A or B.
    [WHY] A definition (core): the conditional is a name for this comprehension class,
    so replacing it by the class removes it (eliminable, mktd1_model.tex "Conditionals are
    eliminable").  The two laws CIF phi THEN A ELSE B FI = A (under phi) and = B (under ~phi)
    follow from it by comprehension and extensionality (mktd1/library/conditional_from_comprehension.ML). **)
fun IfDef_Stmt_Expression (phi: Truth.Expression) (A: Class.Expression) (B: Class.Expression) (z: Variable) : Stmt.Expression =
  (if_ax_guard "IfDef" phi A B;
   if var_free_in_truth z phi orelse var_free_in_class z A orelse var_free_in_class z B
   then ERROR "IfDef: the member variable z must not occur free in phi, A or B"
   else
     let
       val zz = EVar z
       val body = Or (And phi (In zz A)) (And (Neg phi) (In zz B))
       val rhs = EInject (HC (CpKappa (ClassBound z body)))
     in
       Stmt_Expression Fau (Ctx_EQuote (XCtx [])) ((Eq (EIf (phi, A, B)) rhs))
     end);

(** Rule: ReflDec (PLAN_9 section 2.6, #8238), a syntactic judgement on literal codes:
      |- p  or  |- ~p,  for p one of IFV(v, <e>), CtxIFV(v, [<f1>, ..., <fn>]), FFI (<e>, <t>, x)
    where v, x are literal names and e, t, f1.. are object-level.  The pedestal computes the sign with
    isFree and simSubst (04_subst.ML); an argument that is not literal is refused.
    [WHY] FV and CtxFV are class terms, not formulas, so they have no truth value to decide.
    [WHY] isFree reports an occurrence too many below a binder whose type is not Class (it compares
    name and type there), so its answer can be wrong: such codes are refused. **)
fun class_binders_fm (f: Truth.Expression) : bool =
  case f of
      EInject (HP hp) =>
        (case hp of
             TpNeg p => class_binders_fm p
           | TpImpl (p, q) => class_binders_fm p andalso class_binders_fm q
           | TpIff (p, q) => class_binders_fm p andalso class_binders_fm q
           | TpConj ps => List.all class_binders_fm ps
           | TpDisj ps => List.all class_binders_fm ps
           | TpFora b => class_binder b
           | TpExis b => class_binder b
           | TpBinder (_, b) => class_binder b
           | TpIn (a, b) => class_binders_cl a andalso class_binders_cl b
           | TpSymbol (_, _, vals) => List.all class_binders_obj vals
           | _ => true)
    | EIf (p, q, r) => class_binders_fm p andalso class_binders_fm q andalso class_binders_fm r
    | ESubst (p, va, _) => class_binders_fm p andalso class_binders_obj va
    | ELet (p, va, _) => class_binders_fm p andalso class_binders_obj va
    | _ => true

and class_binders_cl (t: Class.Expression) : bool =
  case t of
      EInject (HC hc) =>
        (case hc of
             CpKappa b => class_binder b
           | CpEps b => class_binder b
           | CpEpsClass b => class_binder b
           | CpBinder (_, b) => class_binder b
           | CpSymbol (_, _, vals) => List.all class_binders_obj vals
           | _ => true)
    | EIf (p, a, b) => class_binders_fm p andalso class_binders_cl a andalso class_binders_cl b
    | ESubst (a, va, _) => class_binders_cl a andalso class_binders_obj va
    | ELet (a, va, _) => class_binders_cl a andalso class_binders_obj va
    | _ => true

and class_binder (Fm_TyBound_id (TyBound_id (TyVariable_id (_, ty), p)) : Fm_TyBound_t) : bool =
  ty = TClass andalso class_binders_fm p

and class_binders_obj (va: Large.Obj.Expression) : bool =
  case va of
      EInject (HLO (VClass t)) => class_binders_cl t
    | EInject (HLO (VTruth p)) => class_binders_fm p
    | _ => false;

fun ReflDec_Stmt_Expression (p: Truth.Expression) : Stmt.Expression =
  let
    fun refuse why = ERROR ("ReflDec: " ^ why)
    fun literal_name (ve: Variable.Expression) : Variable =
      case ve of
          EInject (IVariable_Expre (HQuote (ne as EInject (IName_Expre (HS _))))) => IVariable_t ne
        | _ => refuse "the variable name must be literal"
    fun literal_fm (f: Truth.Expression) : Truth.Expression =
      if PedestalDefinitions.is_object_level_fm0 f andalso class_binders_fm f then f
      else refuse "a quoted formula must be object-level, with binders of type Class"
    fun literal_cl (t: Class.Expression) : Class.Expression =
      if PedestalDefinitions.is_object_level_class0 t andalso class_binders_cl t then t
      else refuse "a quoted class term must be object-level, with binders of type Class"
    fun at_name (v: Variable) = isFree_cons [] (TyVariable_id (v, TClass)) Nat.zero
    fun literal_hyp u =
      case u of
          EInject (HQuote f) => literal_fm f
        | _ => refuse "every formula of the context must be a quoted formula"
    (* where[t/x], defined when t is free for x in where *)
    fun defined_for (subst: simSubst.state -> bool) (x: Variable) (t: Class.Expression) : bool =
      subst (ssz_cons [] [RSubst (x, EInject (HLO (VClass t)))] Nat.zero)
    fun free_for subst x t =
      if defined_for subst x t then true
      (* A closed class term is captured by no binder. If it cannot be substituted either, the
         refusal has another cause (x is a formula variable there), which decides nothing. *)
      else if defined_for subst x (EInject (HC (CpKappa (ClassBound x Top)))) then false
      else refuse "the substituted variable is not a class variable"
    val holds : bool =
      case p of
          EInject (HP (TpIFV (ve, EInject (HLT (VTruth (EInject (HQuote f))))))) =>
            Truth.Expression.isFree (at_name (literal_name ve)) (literal_fm f)
        | EInject (HP (TpIFV (ve, EInject (HLT (VClass (EInject (HQuote t))))))) =>
            Class.Expression.isFree (at_name (literal_name ve)) (literal_cl t)
        | EInject (HP (TpCtxIFV (ve,
            EInject (HLO (VSmall_Obj (EInject (HSO (SDpCtx (EInject (HX (XCtx l))))))))))) =>
            let
              val ifz = at_name (literal_name ve)
              val hyps = List.map literal_hyp l
            in
              List.exists (Truth.Expression.isFree ifz) hyps
            end
        | EInject (HP (TpFFI (EInject (HLT (VTruth (EInject (HQuote f)))),
                              EInject (HLT (VClass (EInject (HQuote t)))), ve))) =>
            let val f' = literal_fm f in
              free_for (fn ssz => Option.isSome (Truth.Expression.simSubst ssz f'))
                (literal_name ve) (literal_cl t)
            end
        | EInject (HP (TpFFI (EInject (HLT (VClass (EInject (HQuote a)))),
                              EInject (HLT (VClass (EInject (HQuote t)))), ve))) =>
            let val a' = literal_cl a in
              free_for (fn ssz => Option.isSome (Class.Expression.simSubst ssz a'))
                (literal_name ve) (literal_cl t)
            end
        | _ => refuse "the formula must be IFV, CtxIFV or FFI with quoted arguments"
  in
    Stmt_Expression Fau (Ctx_EQuote (XCtx [])) (if holds then p else Neg p)
  end;

(*** END OF RULES ***)


