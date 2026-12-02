(**
  set_theory_prover/program/hol_definitions.ML
  HOL-Inspired Opaque Definitional Extension Mechanism for Obelisk.

  MOTIVATION (User Item #13 & typetheory.ML lines 504-539 / 673-700):
    In `typetheory.ML`, defined class operators (`CpEmptySet`, `CpSets`,
    `CpBinUnion`, etc.) and defined predicates (`TpSet`, `TpProper`, `TpSub`,
    `TpTrans`, `TpOrd`, etc.) were historically marked:
      (**===========TEMPORARY:==============**)
    because they were hardcoded directly into the kernel AST datatypes rather
    than stored in an extensible, conservative definition table.

    Inspired by HOL-family proof assistants (HOL4 `Definition.new_definition`,
    HOL Light `new_basic_definition`, and Isabelle/HOL `Specification.definition`),
    this module provides an opaque structure:
      `structure HOLDefinitions :> HOL_DEFINITIONS`
    where:
      1. The core AST contains ONLY primitive constructors (`PVar`, `PCompr`,
         `PFIn`, `PFEq`, logical connectives, quantifiers `(x:Class)`) plus
         generic symbol application nodes (`PDefTerm` and `PFDefPred`, matching
         `TpSymbol` in `typetheory.ML`).
      2. `def_thm` and `theory_store` are abstract (opaque) types sealed by the
         signature `HOL_DEFINITIONS`. A `def_thm` certificate can ONLY be created
         by `new_term_definition` or `new_pred_definition`.
      3. Every new definition is mechanically checked for HOL conservative
         extension side conditions before admission:
           (a) Non-empty identifier name.
           (b) Freshness: symbol is not already declared in `theory_store`.
           (c) Distinctness: formal parameter names `(x1:Class)...(xn:Class)` are
               pairwise distinct.
           (d) Closedness: `FV(rhs) <= {x1, ..., xn}` (no extra free variables on RHS).
           (e) Acyclicity / Well-foundedness: every defined symbol referenced inside
               `rhs` is already present in `theory_store` (preventing circular or
               self-referential definitions).
      4. Definitions can be unfolded step-by-step (`unfold_formula_once`) or
         completely normalized to primitive NBG/MK syntax (`unfold_all_formula`)
         with capture-avoiding substitution, and folded/verified for definitional
         equivalence (`definitional_eq_formula`).
      5. Includes 8 foundational Obelisk definitions (`set`, `proper`, `EmptySet`,
         `V`, `Subclass`, `BinUnion`, `Tr`, `Ord`) and a comprehensive self-test suite.
**)

signature HOL_DEFINITIONS =
sig
  datatype PrimTerm =
      PVar of string
    | PCompr of string * PrimFormula
    | PDefTerm of string * PrimTerm list

  and PrimFormula =
      PFBot
    | PFTop
    | PFIn of PrimTerm * PrimTerm
    | PFEq of PrimTerm * PrimTerm
    | PFNot of PrimFormula
    | PFAnd of PrimFormula * PrimFormula
    | PFOr of PrimFormula * PrimFormula
    | PFImp of PrimFormula * PrimFormula
    | PFIff of PrimFormula * PrimFormula
    | PFForall of string * PrimFormula
    | PFExists of string * PrimFormula
    | PFDefPred of string * bool * PrimTerm list

  (* Opaque LCF-style definitional theorem and theory store *)
  type def_thm
  type theory_store

  exception DefinitionError of string

  (* Store lifecycle *)
  val empty_store : unit -> theory_store
  val def_count : theory_store -> int
  val list_definitions : theory_store -> def_thm list
  val lookup_definition : theory_store -> string -> def_thm option

  (* HOL-style conservative definition introduction rules *)
  val new_term_definition :
      theory_store ->
      {name: string, params: string list, rhs: PrimTerm, description: string} ->
      theory_store * def_thm

  val new_pred_definition :
      theory_store ->
      {name: string, is_infix: bool, params: string list, rhs: PrimFormula, description: string} ->
      theory_store * def_thm

  (* Inspectors on opaque def_thm certificates *)
  val def_name : def_thm -> string
  val def_params : def_thm -> string list
  val def_arity : def_thm -> int
  val def_is_predicate : def_thm -> bool
  val def_description : def_thm -> string
  val def_axiom_formula : def_thm -> PrimFormula
  val def_to_string : def_thm -> string

  (* Arity-checked application constructors *)
  val mk_const_term : theory_store -> string -> PrimTerm list -> PrimTerm
  val mk_pred_formula : theory_store -> string -> PrimTerm list -> PrimFormula

  (* Default type ("Class") and Bound (Bounded) Quantifier constructors *)
  val default_type : string
  val mk_default_forall : string * PrimFormula -> PrimFormula
  val mk_default_exists : string * PrimFormula -> PrimFormula
  val mk_bounded_forall : string * PrimTerm * PrimFormula -> PrimFormula
  val mk_bounded_exists : string * PrimTerm * PrimFormula -> PrimFormula

  (* Free variables and capture-avoiding substitution *)
  val free_vars_term : PrimTerm -> string list
  val free_vars_formula : PrimFormula -> string list
  val subst_term : (string * PrimTerm) list -> PrimTerm -> PrimTerm
  val subst_formula : (string * PrimTerm) list -> PrimFormula -> PrimFormula

  (* Definitional unfolding (delta-reduction) and equivalence *)
  val unfold_term_once : theory_store -> string -> PrimTerm -> PrimTerm
  val unfold_formula_once : theory_store -> string -> PrimFormula -> PrimFormula
  val unfold_all_term : theory_store -> PrimTerm -> PrimTerm
  val unfold_all_formula : theory_store -> PrimFormula -> PrimFormula
  val alpha_eq_term : PrimTerm -> PrimTerm -> bool
  val alpha_eq_formula : PrimFormula -> PrimFormula -> bool
  val definitional_eq_term : theory_store -> PrimTerm -> PrimTerm -> bool
  val definitional_eq_formula : theory_store -> PrimFormula -> PrimFormula -> bool

  (* Pretty-printing with standard (x:Class) typing notation *)
  val term_to_string : PrimTerm -> string
  val formula_to_string : PrimFormula -> string

  (* Pre-populated store with 8 existing Obelisk set/class definitions *)
  val standard_store : theory_store
  val standard_definitions : def_thm list

  (* Self-test runner *)
  val runSelfTests : unit -> bool
end;

structure HOLDefinitions :> HOL_DEFINITIONS =
struct

  datatype PrimTerm =
      PVar of string
    | PCompr of string * PrimFormula
    | PDefTerm of string * PrimTerm list

  and PrimFormula =
      PFBot
    | PFTop
    | PFIn of PrimTerm * PrimTerm
    | PFEq of PrimTerm * PrimTerm
    | PFNot of PrimFormula
    | PFAnd of PrimFormula * PrimFormula
    | PFOr of PrimFormula * PrimFormula
    | PFImp of PrimFormula * PrimFormula
    | PFIff of PrimFormula * PrimFormula
    | PFForall of string * PrimFormula
    | PFExists of string * PrimFormula
    | PFDefPred of string * bool * PrimTerm list

  datatype def_body =
      TermBody of PrimTerm
    | PredBody of bool * PrimFormula

  type def_thm = {
    name: string,
    params: string list,
    body: def_body,
    description: string
  }

  (* Stored in chronological registration order *)
  type theory_store = def_thm list

  exception DefinitionError of string

  fun empty_store () : theory_store = []

  fun def_count (store: theory_store) : int = List.length store

  fun list_definitions (store: theory_store) : def_thm list = store

  fun lookup_definition (store: theory_store) (target: string) : def_thm option =
    List.find (fn d => #name d = target) store

  fun mem (x: string) (xs: string list) : bool =
    List.exists (fn y => x = y) xs

  fun dedup ([] : string list) : string list = []
    | dedup (x :: xs) =
        if mem x xs then dedup xs else x :: dedup xs

  fun has_duplicates ([] : string list) : bool = false
    | has_duplicates (x :: xs) =
        mem x xs orelse has_duplicates xs

  fun remove_var (v: string) (xs: string list) : string list =
    List.filter (fn y => y <> v) xs

  fun free_vars_term (t: PrimTerm) : string list =
    case t of
        PVar x => [x]
      | PCompr (x, phi) => remove_var x (free_vars_formula phi)
      | PDefTerm (_, args) =>
          dedup (List.concat (List.map free_vars_term args))

  and free_vars_formula (f: PrimFormula) : string list =
    case f of
        PFBot => []
      | PFTop => []
      | PFIn (a, b) => dedup (free_vars_term a @ free_vars_term b)
      | PFEq (a, b) => dedup (free_vars_term a @ free_vars_term b)
      | PFNot p => free_vars_formula p
      | PFAnd (p, q) => dedup (free_vars_formula p @ free_vars_formula q)
      | PFOr (p, q) => dedup (free_vars_formula p @ free_vars_formula q)
      | PFImp (p, q) => dedup (free_vars_formula p @ free_vars_formula q)
      | PFIff (p, q) => dedup (free_vars_formula p @ free_vars_formula q)
      | PFForall (x, p) => remove_var x (free_vars_formula p)
      | PFExists (x, p) => remove_var x (free_vars_formula p)
      | PFDefPred (_, _, args) =>
          dedup (List.concat (List.map free_vars_term args))

  fun referenced_symbols_term (t: PrimTerm) : (string * int * bool) list =
    case t of
        PVar _ => []
      | PCompr (_, phi) => referenced_symbols_formula phi
      | PDefTerm (nm, args) =>
          (nm, List.length args, false) ::
          List.concat (List.map referenced_symbols_term args)

  and referenced_symbols_formula (f: PrimFormula) : (string * int * bool) list =
    case f of
        PFBot => []
      | PFTop => []
      | PFIn (a, b) => referenced_symbols_term a @ referenced_symbols_term b
      | PFEq (a, b) => referenced_symbols_term a @ referenced_symbols_term b
      | PFNot p => referenced_symbols_formula p
      | PFAnd (p, q) => referenced_symbols_formula p @ referenced_symbols_formula q
      | PFOr (p, q) => referenced_symbols_formula p @ referenced_symbols_formula q
      | PFImp (p, q) => referenced_symbols_formula p @ referenced_symbols_formula q
      | PFIff (p, q) => referenced_symbols_formula p @ referenced_symbols_formula q
      | PFForall (_, p) => referenced_symbols_formula p
      | PFExists (_, p) => referenced_symbols_formula p
      | PFDefPred (nm, _, args) =>
          (nm, List.length args, true) ::
          List.concat (List.map referenced_symbols_term args)

  fun fresh_var (base: string) (avoid: string list) : string =
    let
      fun loop i =
        let val cand = base ^ "_" ^ Int.toString i
        in
          if mem cand avoid then loop (i + 1) else cand
        end
    in
      if mem base avoid then loop 1 else base
    end

  fun lookup_subst (sigma: (string * PrimTerm) list) (x: string) : PrimTerm option =
    case List.find (fn (k, _) => k = x) sigma of
        SOME (_, v) => SOME v
      | NONE => NONE

  fun subst_term (sigma: (string * PrimTerm) list) (t: PrimTerm) : PrimTerm =
    case t of
        PVar x =>
          (case lookup_subst sigma x of
               SOME replacement => replacement
             | NONE => PVar x)
      | PCompr (x, phi) =>
          let
            val sigma' = List.filter (fn (k, _) => k <> x) sigma
            val repl_fvs = List.concat (List.map (fn (_, v) => free_vars_term v) sigma')
          in
            if mem x repl_fvs then
              let
                val x' = fresh_var x (repl_fvs @ free_vars_formula phi @ List.map #1 sigma')
                val phi_renamed = subst_formula [(x, PVar x')] phi
              in
                PCompr (x', subst_formula sigma' phi_renamed)
              end
            else
              PCompr (x, subst_formula sigma' phi)
          end
      | PDefTerm (nm, args) =>
          PDefTerm (nm, List.map (subst_term sigma) args)

  and subst_formula (sigma: (string * PrimTerm) list) (f: PrimFormula) : PrimFormula =
    case f of
        PFBot => PFBot
      | PFTop => PFTop
      | PFIn (a, b) => PFIn (subst_term sigma a, subst_term sigma b)
      | PFEq (a, b) => PFEq (subst_term sigma a, subst_term sigma b)
      | PFNot p => PFNot (subst_formula sigma p)
      | PFAnd (p, q) => PFAnd (subst_formula sigma p, subst_formula sigma q)
      | PFOr (p, q) => PFOr (subst_formula sigma p, subst_formula sigma q)
      | PFImp (p, q) => PFImp (subst_formula sigma p, subst_formula sigma q)
      | PFIff (p, q) => PFIff (subst_formula sigma p, subst_formula sigma q)
      | PFForall (x, p) =>
          let
            val sigma' = List.filter (fn (k, _) => k <> x) sigma
            val repl_fvs = List.concat (List.map (fn (_, v) => free_vars_term v) sigma')
          in
            if mem x repl_fvs then
              let
                val x' = fresh_var x (repl_fvs @ free_vars_formula p @ List.map #1 sigma')
                val p_renamed = subst_formula [(x, PVar x')] p
              in
                PFForall (x', subst_formula sigma' p_renamed)
              end
            else
              PFForall (x, subst_formula sigma' p)
          end
      | PFExists (x, p) =>
          let
            val sigma' = List.filter (fn (k, _) => k <> x) sigma
            val repl_fvs = List.concat (List.map (fn (_, v) => free_vars_term v) sigma')
          in
            if mem x repl_fvs then
              let
                val x' = fresh_var x (repl_fvs @ free_vars_formula p @ List.map #1 sigma')
                val p_renamed = subst_formula [(x, PVar x')] p
              in
                PFExists (x', subst_formula sigma' p_renamed)
              end
            else
              PFExists (x, subst_formula sigma' p)
          end
      | PFDefPred (nm, isInfix, args) =>
          PFDefPred (nm, isInfix, List.map (subst_term sigma) args)

  fun validate_common
      (store: theory_store)
      (name: string)
      (params: string list)
      (rhs_fvs: string list)
      (refs: (string * int * bool) list) : unit =
    let
      val _ =
        if String.size name = 0 then
          raise DefinitionError "Definition name must not be empty."
        else ()
      val _ =
        case lookup_definition store name of
            SOME _ =>
              raise DefinitionError ("Symbol '" ^ name ^ "' is already defined in the theory store.")
          | NONE => ()
      val _ =
        if has_duplicates params then
          raise DefinitionError ("Definition of '" ^ name ^ "' has duplicate formal parameters.")
        else ()
      val _ =
        if List.exists (fn p => String.size p = 0) params then
          raise DefinitionError ("Definition of '" ^ name ^ "' has an empty parameter name.")
        else ()
      val unbound = List.filter (fn fv => not (mem fv params)) rhs_fvs
      val _ =
        case unbound of
            v :: _ =>
              raise DefinitionError
                ("Definition of '" ^ name ^ "' is not closed: free variable '" ^ v ^
                 "' occurs on RHS but is not in formal parameter list.")
          | [] => ()
      fun check_ref (ref_name, arity, is_pred) =
        if ref_name = name then
          raise DefinitionError ("Circular / recursive definition of '" ^ name ^ "' is forbidden in conservative HOL definitions.")
        else
          case lookup_definition store ref_name of
              NONE =>
                raise DefinitionError
                  ("Definition of '" ^ name ^ "' references undeclared symbol '" ^ ref_name ^ "'.")
            | SOME d =>
                let
                  val expected_arity = List.length (#params d)
                  val expected_pred =
                    case #body d of
                        PredBody _ => true
                      | TermBody _ => false
                in
                  if arity <> expected_arity then
                    raise DefinitionError
                      ("Symbol '" ^ ref_name ^ "' used with arity " ^ Int.toString arity ^
                       " but defined with arity " ^ Int.toString expected_arity ^ ".")
                  else if is_pred <> expected_pred then
                    raise DefinitionError
                      ("Symbol '" ^ ref_name ^ "' sort mismatch (term vs predicate).")
                  else ()
                end
    in
      List.app check_ref refs
    end

  fun new_term_definition
      (store: theory_store)
      {name: string, params: string list, rhs: PrimTerm, description: string}
      : theory_store * def_thm =
    let
      val _ =
        validate_common store name params
          (free_vars_term rhs)
          (referenced_symbols_term rhs)
      val d : def_thm = {
        name = name,
        params = params,
        body = TermBody rhs,
        description = description
      }
    in
      (store @ [d], d)
    end

  fun new_pred_definition
      (store: theory_store)
      {name: string, is_infix: bool, params: string list, rhs: PrimFormula, description: string}
      : theory_store * def_thm =
    let
      val _ =
        validate_common store name params
          (free_vars_formula rhs)
          (referenced_symbols_formula rhs)
      val d : def_thm = {
        name = name,
        params = params,
        body = PredBody (is_infix, rhs),
        description = description
      }
    in
      (store @ [d], d)
    end

  fun def_name (d: def_thm) : string = #name d
  fun def_params (d: def_thm) : string list = #params d
  fun def_arity (d: def_thm) : int = List.length (#params d)
  fun def_description (d: def_thm) : string = #description d

  fun def_is_predicate (d: def_thm) : bool =
    case #body d of
        PredBody _ => true
      | TermBody _ => false

  fun wrap_foralls [] (phi: PrimFormula) : PrimFormula = phi
    | wrap_foralls (x :: xs) (phi: PrimFormula) : PrimFormula =
        PFForall (x, wrap_foralls xs phi)

  fun def_axiom_formula (d: def_thm) : PrimFormula =
    let
      val pvars = List.map PVar (#params d)
      val core =
        case #body d of
            TermBody rhs =>
              PFEq (PDefTerm (#name d, pvars), rhs)
          | PredBody (isInfix, rhs) =>
              PFIff (PFDefPred (#name d, isInfix, pvars), rhs)
    in
      wrap_foralls (#params d) core
    end

  fun term_to_string (t: PrimTerm) : string =
    case t of
        PVar x => x
      | PCompr (x, phi) =>
          "{" ^ x ^ ":Class | " ^ formula_to_string phi ^ "}"
      | PDefTerm (nm, []) => nm
      | PDefTerm (nm, [a, b]) =>
          if nm = gUnion orelse nm = gIntersection then
            "(" ^ term_to_string a ^ " " ^ nm ^ " " ^ term_to_string b ^ ")"
          else
            nm ^ "(" ^ term_to_string a ^ ", " ^ term_to_string b ^ ")"
      | PDefTerm (nm, args) =>
          nm ^ "(" ^ String.concatWith ", " (List.map term_to_string args) ^ ")"

  and formula_to_string (f: PrimFormula) : string =
    case f of
        PFBot => gUpTack
      | PFTop => gDownTack
      | PFIn (a, b) =>
          "(" ^ term_to_string a ^ (" " ^ gElementOf ^ " ") ^ term_to_string b ^ ")"
      | PFEq (a, b) =>
          "(" ^ term_to_string a ^ " = " ^ term_to_string b ^ ")"
      | PFNot p =>
          gNotSign ^ formula_to_string p
      | PFAnd (p, q) =>
          "(" ^ formula_to_string p ^ (" " ^ gLogicalAnd ^ " ") ^ formula_to_string q ^ ")"
      | PFOr (p, q) =>
          "(" ^ formula_to_string p ^ (" " ^ gLogicalOr ^ " ") ^ formula_to_string q ^ ")"
      | PFImp (p, q) =>
          "(" ^ formula_to_string p ^ (" " ^ gRightwardsArrow ^ " ") ^ formula_to_string q ^ ")"
      | PFIff (p, q) =>
          "(" ^ formula_to_string p ^ (" " ^ gLongLeftRightArrow ^ " ") ^ formula_to_string q ^ ")"
      | PFForall (x, p) =>
          (gForAll ^ "(") ^ x ^ ":Class), " ^ formula_to_string p
      | PFExists (x, p) =>
          (gThereExists ^ "(") ^ x ^ ":Class), " ^ formula_to_string p
      | PFDefPred (nm, isInfix, args) =>
          (case (isInfix, args) of
               (true, [a, b]) =>
                 "(" ^ term_to_string a ^ " " ^ nm ^ " " ^ term_to_string b ^ ")"
             | (_, []) => nm
             | _ =>
                 nm ^ "(" ^ String.concatWith ", " (List.map term_to_string args) ^ ")")

  fun def_to_string (d: def_thm) : string =
    (gRightTack ^ " ") ^ formula_to_string (def_axiom_formula d)

  fun mk_const_term (store: theory_store) (name: string) (args: PrimTerm list) : PrimTerm =
    case lookup_definition store name of
        NONE => raise DefinitionError ("Unknown defined constant/operator: " ^ name)
      | SOME d =>
          (case #body d of
               PredBody _ =>
                 raise DefinitionError ("Symbol '" ^ name ^ "' is a predicate, not a class term operator.")
             | TermBody _ =>
                 if List.length args <> List.length (#params d) then
                   raise DefinitionError
                     ("Arity mismatch for '" ^ name ^ "': expected " ^
                      Int.toString (List.length (#params d)) ^ ", got " ^
                      Int.toString (List.length args) ^ ".")
                 else
                   PDefTerm (name, args))

  fun mk_pred_formula (store: theory_store) (name: string) (args: PrimTerm list) : PrimFormula =
    case lookup_definition store name of
        NONE => raise DefinitionError ("Unknown defined predicate: " ^ name)
      | SOME d =>
          (case #body d of
               TermBody _ =>
                 raise DefinitionError ("Symbol '" ^ name ^ "' is a class term operator, not a predicate.")
             | PredBody (isInfix, _) =>
                 if List.length args <> List.length (#params d) then
                   raise DefinitionError
                     ("Arity mismatch for predicate '" ^ name ^ "': expected " ^
                      Int.toString (List.length (#params d)) ^ ", got " ^
                      Int.toString (List.length args) ^ ".")
                 else
                   PFDefPred (name, isInfix, args))

  (* "Class" is the default type in Obelisk (interpreted as the universal
     conglomerate / constant-true predicate on classes \lambda(C:Class). \top). *)
  val default_type : string = "Class"

  (* Untyped quantifiers implicitly bind variables of the default type Class:
       \forall x, \varphi(x)  :\equiv  \forall (x:Class), \varphi(x)
       \exists x, \varphi(x)  :\equiv  \exists (x:Class), \varphi(x) *)
  fun mk_default_forall (x: string, phi: PrimFormula) : PrimFormula =
    PFForall (x, phi)

  fun mk_default_exists (x: string, phi: PrimFormula) : PrimFormula =
    PFExists (x, phi)

  (* Bound (bounded) quantifiers are short forms using the default type Class:
       \forall (x \in Y), \varphi(x)  :\equiv  \forall (x:Class), (x \in Y) \rightarrow \varphi(x)
       \exists (x \in Y), \varphi(x)  :\equiv  \exists (x:Class), (x \in Y) \land \varphi(x) *)
  fun mk_bounded_forall (x: string, y: PrimTerm, phi: PrimFormula) : PrimFormula =
    PFForall (x, PFImp (PFIn (PVar x, y), phi))

  fun mk_bounded_exists (x: string, y: PrimTerm, phi: PrimFormula) : PrimFormula =
    PFExists (x, PFAnd (PFIn (PVar x, y), phi))

  fun zip_params ([] : string list) ([] : PrimTerm list) : (string * PrimTerm) list = []
    | zip_params (p :: ps) (a :: as_) = (p, a) :: zip_params ps as_
    | zip_params _ _ = raise DefinitionError "Internal parameter/argument length mismatch during unfolding."

  fun unfold_term_once (store: theory_store) (target: string) (t: PrimTerm) : PrimTerm =
    case t of
        PVar x => PVar x
      | PCompr (x, phi) => PCompr (x, unfold_formula_once store target phi)
      | PDefTerm (nm, args) =>
          let
            val args' = List.map (unfold_term_once store target) args
          in
            if nm = target then
              case lookup_definition store nm of
                  SOME {params, body = TermBody rhs, ...} =>
                    subst_term (zip_params params args') rhs
                | _ => PDefTerm (nm, args')
            else
              PDefTerm (nm, args')
          end

  and unfold_formula_once (store: theory_store) (target: string) (f: PrimFormula) : PrimFormula =
    case f of
        PFBot => PFBot
      | PFTop => PFTop
      | PFIn (a, b) =>
          PFIn (unfold_term_once store target a, unfold_term_once store target b)
      | PFEq (a, b) =>
          PFEq (unfold_term_once store target a, unfold_term_once store target b)
      | PFNot p => PFNot (unfold_formula_once store target p)
      | PFAnd (p, q) =>
          PFAnd (unfold_formula_once store target p, unfold_formula_once store target q)
      | PFOr (p, q) =>
          PFOr (unfold_formula_once store target p, unfold_formula_once store target q)
      | PFImp (p, q) =>
          PFImp (unfold_formula_once store target p, unfold_formula_once store target q)
      | PFIff (p, q) =>
          PFIff (unfold_formula_once store target p, unfold_formula_once store target q)
      | PFForall (x, p) => PFForall (x, unfold_formula_once store target p)
      | PFExists (x, p) => PFExists (x, unfold_formula_once store target p)
      | PFDefPred (nm, isInfix, args) =>
          let
            val args' = List.map (unfold_term_once store target) args
          in
            if nm = target then
              case lookup_definition store nm of
                  SOME {params, body = PredBody (_, rhs), ...} =>
                    subst_formula (zip_params params args') rhs
                | _ => PFDefPred (nm, isInfix, args')
            else
              PFDefPred (nm, isInfix, args')
          end

  fun unfold_all_term (store: theory_store) (t: PrimTerm) : PrimTerm =
    case t of
        PVar x => PVar x
      | PCompr (x, phi) => PCompr (x, unfold_all_formula store phi)
      | PDefTerm (nm, args) =>
          let
            val args' = List.map (unfold_all_term store) args
          in
            case lookup_definition store nm of
                SOME {params, body = TermBody rhs, ...} =>
                  unfold_all_term store (subst_term (zip_params params args') rhs)
              | _ => PDefTerm (nm, args')
          end

  and unfold_all_formula (store: theory_store) (f: PrimFormula) : PrimFormula =
    case f of
        PFBot => PFBot
      | PFTop => PFTop
      | PFIn (a, b) => PFIn (unfold_all_term store a, unfold_all_term store b)
      | PFEq (a, b) => PFEq (unfold_all_term store a, unfold_all_term store b)
      | PFNot p => PFNot (unfold_all_formula store p)
      | PFAnd (p, q) => PFAnd (unfold_all_formula store p, unfold_all_formula store q)
      | PFOr (p, q) => PFOr (unfold_all_formula store p, unfold_all_formula store q)
      | PFImp (p, q) => PFImp (unfold_all_formula store p, unfold_all_formula store q)
      | PFIff (p, q) => PFIff (unfold_all_formula store p, unfold_all_formula store q)
      | PFForall (x, p) => PFForall (x, unfold_all_formula store p)
      | PFExists (x, p) => PFExists (x, unfold_all_formula store p)
      | PFDefPred (nm, isInfix, args) =>
          let
            val args' = List.map (unfold_all_term store) args
          in
            case lookup_definition store nm of
                SOME {params, body = PredBody (_, rhs), ...} =>
                  unfold_all_formula store (subst_formula (zip_params params args') rhs)
              | _ => PFDefPred (nm, isInfix, args')
          end

  fun alpha_eq_term_env (env: (string * string) list) (t1: PrimTerm) (t2: PrimTerm) : bool =
    case (t1, t2) of
        (PVar x, PVar y) =>
          (case List.find (fn (x', _) => x' = x) env of
               SOME (_, y') => y = y'
             | NONE =>
                 (case List.find (fn (_, y') => y' = y) env of
                      SOME _ => false
                    | NONE => x = y))
      | (PCompr (x, p1), PCompr (y, p2)) =>
          alpha_eq_formula_env ((x, y) :: env) p1 p2
      | (PDefTerm (n1, a1), PDefTerm (n2, a2)) =>
          n1 = n2 andalso List.length a1 = List.length a2 andalso
          ListPair.all (fn (u, v) => alpha_eq_term_env env u v) (a1, a2)
      | _ => false

  and alpha_eq_formula_env (env: (string * string) list) (f1: PrimFormula) (f2: PrimFormula) : bool =
    case (f1, f2) of
        (PFBot, PFBot) => true
      | (PFTop, PFTop) => true
      | (PFIn (a1, b1), PFIn (a2, b2)) =>
          alpha_eq_term_env env a1 a2 andalso alpha_eq_term_env env b1 b2
      | (PFEq (a1, b1), PFEq (a2, b2)) =>
          alpha_eq_term_env env a1 a2 andalso alpha_eq_term_env env b1 b2
      | (PFNot p1, PFNot p2) => alpha_eq_formula_env env p1 p2
      | (PFAnd (p1, q1), PFAnd (p2, q2)) =>
          alpha_eq_formula_env env p1 p2 andalso alpha_eq_formula_env env q1 q2
      | (PFOr (p1, q1), PFOr (p2, q2)) =>
          alpha_eq_formula_env env p1 p2 andalso alpha_eq_formula_env env q1 q2
      | (PFImp (p1, q1), PFImp (p2, q2)) =>
          alpha_eq_formula_env env p1 p2 andalso alpha_eq_formula_env env q1 q2
      | (PFIff (p1, q1), PFIff (p2, q2)) =>
          alpha_eq_formula_env env p1 p2 andalso alpha_eq_formula_env env q1 q2
      | (PFForall (x, p1), PFForall (y, p2)) =>
          alpha_eq_formula_env ((x, y) :: env) p1 p2
      | (PFExists (x, p1), PFExists (y, p2)) =>
          alpha_eq_formula_env ((x, y) :: env) p1 p2
      | (PFDefPred (n1, _, a1), PFDefPred (n2, _, a2)) =>
          n1 = n2 andalso List.length a1 = List.length a2 andalso
          ListPair.all (fn (u, v) => alpha_eq_term_env env u v) (a1, a2)
      | _ => false

  fun alpha_eq_term t1 t2 = alpha_eq_term_env [] t1 t2
  fun alpha_eq_formula f1 f2 = alpha_eq_formula_env [] f1 f2

  fun definitional_eq_term (store: theory_store) (t1: PrimTerm) (t2: PrimTerm) : bool =
    alpha_eq_term (unfold_all_term store t1) (unfold_all_term store t2)

  fun definitional_eq_formula (store: theory_store) (f1: PrimFormula) (f2: PrimFormula) : bool =
    alpha_eq_formula (unfold_all_formula store f1) (unfold_all_formula store f2)

  (* ======================================================================= *)
  (* Register 8 Existing Obelisk Set/Class Definitions in `standard_store`   *)
  (* ======================================================================= *)

  val (store_1, def_set) =
    new_pred_definition (empty_store ()) {
      name = "set",
      is_infix = false,
      params = ["x"],
      rhs = PFExists ("Y", PFIn (PVar "x", PVar "Y")),
      description = "3.02: Being a set (element of some class): set(x) <-> exists(Y:Class), (x in Y)"
    }

  val (store_2, def_proper) =
    new_pred_definition store_1 {
      name = "proper",
      is_infix = false,
      params = ["X"],
      rhs = PFNot (mk_pred_formula store_1 "set" [PVar "X"]),
      description = "3.03: Being a proper class: proper(X) <-> ~set(X)"
    }

  val (store_3, def_empty_set) =
    new_term_definition store_2 {
      name = gEmptySet,
      params = [],
      rhs = PCompr ("x", PFBot),
      description = "3.04: Empty set: EmptySet = {x:Class | False}"
    }

  val (store_4, def_universal_class) =
    new_term_definition store_3 {
      name = "V",
      params = [],
      rhs = PCompr ("x", PFTop),
      description = "3.05: Universal class: V = {x:Class | True}"
    }

  val (store_5, def_subclass) =
    new_pred_definition store_4 {
      name = gSubsetOfOrEqualTo,
      is_infix = true,
      params = ["A", "B"],
      rhs = PFForall ("z", PFImp (PFIn (PVar "z", PVar "A"), PFIn (PVar "z", PVar "B"))),
      description = "3.06: Subclass relation: (A <= B) <-> forall(z:Class), ((z in A) -> (z in B))"
    }

  val (store_6, def_bin_union) =
    new_term_definition store_5 {
      name = gUnion,
      params = ["A", "B"],
      rhs = PCompr ("z", PFOr (PFIn (PVar "z", PVar "A"), PFIn (PVar "z", PVar "B"))),
      description = "3.53: Binary union of classes: (A U B) = {z:Class | (z in A) \\/ (z in B)}"
    }

  val (store_7, def_transitive) =
    new_pred_definition store_6 {
      name = "Tr",
      is_infix = false,
      params = ["A"],
      rhs = PFForall ("x", PFImp (PFIn (PVar "x", PVar "A"),
                                  mk_pred_formula store_6 gSubsetOfOrEqualTo [PVar "x", PVar "A"])),
      description = "3.15: Transitive class predicate: Tr(A) <-> forall(x:Class), ((x in A) -> (x <= A))"
    }

  val (store_8, def_ordinal) =
    new_pred_definition store_7 {
      name = "Ord",
      is_infix = false,
      params = ["A"],
      rhs = PFAnd (mk_pred_formula store_7 "Tr" [PVar "A"],
                   mk_bounded_forall ("x", PVar "A",
                                      mk_pred_formula store_7 "Tr" [PVar "x"])),
      description = "3.16: Ordinal class predicate: Ord(A) <-> (Tr(A) /\\ forall(x:Class), ((x in A) -> Tr(x)))"
    }

  val (store_9, def_singleton) =
    new_term_definition store_8 {
      name = "Singleton",
      params = ["a"],
      rhs = PCompr ("x", PFEq (PVar "x", PVar "a")),
      description = "3.48: Singleton class: Singleton(a) = {x:Class | (x = a)}"
    }

  val (store_10, def_ind) =
    new_pred_definition store_9 {
      name = "Ind",
      is_infix = false,
      params = ["X"],
      rhs = PFAnd (PFIn (mk_const_term store_9 gEmptySet [], PVar "X"),
                   mk_bounded_forall ("a", PVar "X",
                     PFIn (mk_const_term store_9 gUnion
                             [PVar "a", mk_const_term store_9 "Singleton" [PVar "a"]],
                           PVar "X"))),
      description = "3.55: Is successor-inductive (Peano 0-successor-inductive) class predicate: Ind(X) <-> (EmptySet in X) /\\ forall(a:Class), ((a in X) -> ((a U Singleton(a)) in X))"
    }

  val (store_11, def_omega) =
    new_term_definition store_10 {
      name = gGreekSmallOmega,
      params = [],
      rhs = PCompr ("x",
              PFForall ("Q",
                PFImp (mk_pred_formula store_10 "Ind" [PVar "Q"],
                       PFIn (PVar "x", PVar "Q")))),
      description = "3.56: Smallest successor-inductive ordinal and subseteq-minimal successor-inductive (Peano-inductive) class: omega = {x:Class | forall(Q:Class), (Ind(Q) -> (x in Q))}"
    }

  val standard_store : theory_store = store_11

  val standard_definitions : def_thm list = list_definitions standard_store

  (* Self-verification suite for HOLDefinitions *)
  fun runSelfTests () : bool =
    let
      (* 1. Count registered definitions *)
      val ok_count = (def_count standard_store = 11) andalso (default_type = "Class")

      (* 1b. Verify bound (bounded) quantifier expansions *)
      val b_forall = mk_bounded_forall ("x", PVar "Y", PFIn (PVar "x", PVar "Z"))
      val b_exists = mk_bounded_exists ("x", PVar "Y", PFIn (PVar "x", PVar "Z"))
      val ok_bounded =
        alpha_eq_formula b_forall
          (PFForall ("x", PFImp (PFIn (PVar "x", PVar "Y"), PFIn (PVar "x", PVar "Z")))) andalso
        alpha_eq_formula b_exists
          (PFExists ("x", PFAnd (PFIn (PVar "x", PVar "Y"), PFIn (PVar "x", PVar "Z"))))

      (* 2. Check multistep unfolding of proper(V) *)
      val proper_V = mk_pred_formula standard_store "proper" [mk_const_term standard_store "V" []]
      val expected_proper_V =
        PFNot (PFExists ("Y", PFIn (PCompr ("x", PFTop), PVar "Y")))
      val ok_proper_V = definitional_eq_formula standard_store proper_V expected_proper_V

      (* 3. Check multistep unfolding of Tr(A) -> uses Subclass -> uses primitive in *)
      val tr_A = mk_pred_formula standard_store "Tr" [PVar "A"]
      val expected_tr_A =
        PFForall ("u",
          PFImp (PFIn (PVar "u", PVar "A"),
                 PFForall ("w", PFImp (PFIn (PVar "w", PVar "u"), PFIn (PVar "w", PVar "A")))))
      val ok_tr_A = definitional_eq_formula standard_store tr_A expected_tr_A

      (* 4. Check capture avoidance when unfolding (z <= A) where 'z' is the bound var of Subclass *)
      val sub_z_A = mk_pred_formula standard_store gSubsetOfOrEqualTo [PVar "z", PVar "A"]
      val unfolded_sub_z_A = unfold_all_formula standard_store sub_z_A
      val fvs_sub_z_A = free_vars_formula unfolded_sub_z_A
      val ok_capture =
        mem "z" fvs_sub_z_A andalso mem "A" fvs_sub_z_A andalso List.length fvs_sub_z_A = 2

      (* 5. Verify rejection of non-conservative / ill-formed definitions *)
      val rejects_dup_name =
        (let
           val _ = new_term_definition standard_store {
             name = "V",
             params = [],
             rhs = PCompr ("x", PFTop),
             description = "duplicate"
           }
         in false end)
        handle DefinitionError _ => true

      val rejects_unbound_fv =
        (let
           val _ = new_pred_definition standard_store {
             name = "bad_pred",
             is_infix = false,
             params = ["x"],
             rhs = PFIn (PVar "x", PVar "unbound_Y"),
             description = "unbound variable on RHS"
           }
         in false end)
        handle DefinitionError _ => true

      val rejects_dup_param =
        (let
           val _ = new_pred_definition standard_store {
             name = "bad_dup_param",
             is_infix = false,
             params = ["x", "x"],
             rhs = PFIn (PVar "x", PVar "x"),
             description = "duplicate parameter"
           }
         in false end)
        handle DefinitionError _ => true

      val rejects_self_recursion =
        (let
           val _ = new_pred_definition standard_store {
             name = "loop_pred",
             is_infix = false,
             params = ["x"],
             rhs = PFDefPred ("loop_pred", false, [PVar "x"]),
             description = "circular definition"
           }
         in false end)
        handle DefinitionError _ => true
    in
      ok_count andalso ok_bounded andalso ok_proper_V andalso ok_tr_A andalso
      ok_capture andalso rejects_dup_name andalso rejects_unbound_fv andalso
      rejects_dup_param andalso rejects_self_recursion
    end

  val _ =
    if runSelfTests () then ()
    else raise DefinitionError "HOLDefinitions self-tests failed at module load time!"

end;

val _ = PolyML.use "hol_universe_definitions.ML";

