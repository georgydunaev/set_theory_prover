(** Conditional and partial class-valued definitions, using existing pedestal rules.
    [WHY] Classes are total values. Partial definitions retain an explicit domain
    and default to V off-domain; comparing the value with V is not a domain test.
    Branch theorems retain their guard, and application requires a proof of it.
    Registration freezes syntax through PedestalDefinitions. No new axiom or proof
    constructor is introduced: branch proofs use the conditional laws derived from IfDef (D12) and derived
    equality transitivity. Load after eq_subst.ML. **)
use "mktd1/library/eq_subst.ML";
signature GUARDED_DEFINITIONS =
sig
  type conditional
  type partial
  exception GuardedDefinitionError of string
  val define_conditional : {
    name : string, params : Variable list, extra_bound : Variable list,
    lhs : Class.Expression list -> Class.Expression,
    condition : Class.Expression list -> Variable list -> Truth.Expression,
    when_true : Class.Expression list -> Variable list -> Class.Expression,
    when_false : Class.Expression list -> Variable list -> Class.Expression
  } -> conditional
  val define_partial : {
    name : string, params : Variable list, extra_bound : Variable list,
    lhs : Class.Expression list -> Class.Expression,
    domain : Class.Expression list -> Variable list -> Truth.Expression,
    value : Class.Expression list -> Variable list -> Class.Expression
  } -> partial
  val certificate : conditional -> PedestalDefinitions.def_cert
  val partial_certificate : partial -> PedestalDefinitions.def_cert
  val condition : conditional -> Class.Expression list -> Truth.Expression
  val domain : partial -> Class.Expression list -> Truth.Expression
  val unfold_true : conditional -> Class.Expression list -> Thm
  val unfold_false : conditional -> Class.Expression list -> Thm
  val unfold_partial : partial -> Class.Expression list -> Thm
  val apply_true : conditional -> Class.Expression list -> Thm -> Thm
  val apply_false : conditional -> Class.Expression list -> Thm -> Thm
  val apply_partial : partial -> Class.Expression list -> Thm -> Thm
end;

structure GuardedDefinitions :> GUARDED_DEFINITIONS =
struct
  datatype conditional = Conditional of PedestalDefinitions.def_cert
  datatype partial = Partial of conditional
  exception GuardedDefinitionError of string

  fun define_conditional {name, params, extra_bound, lhs, condition, when_true, when_false} =
    Conditional (PedestalDefinitions.new_class_definition {
      name = name, params = params, extra_bound = extra_bound, lhs = lhs,
      rhs = fn args => fn bound =>
        EIf (condition args bound, when_true args bound, when_false args bound)})

  fun define_partial {name, params, extra_bound, lhs, domain, value} =
    Partial (define_conditional {
      name = name, params = params, extra_bound = extra_bound, lhs = lhs,
      condition = domain, when_true = value,
      when_false = fn _ => fn _ => EInject (CHSets)})

  fun certificate (Conditional cert) = cert
  fun partial_certificate (Partial definition) = certificate definition

  (* Read branches from the instantiated pedestal equation, never retained callbacks. *)
  fun parts definition args =
    let
      val cert = certificate definition
      val _ = if List.length args = PedestalDefinitions.def_arity cert then ()
              else raise GuardedDefinitionError "Wrong number of definition arguments"
      val _ = if List.all PedestalDefinitions.is_object_level_class0 args then ()
              else raise GuardedDefinitionError "Arguments must be object-level class expressions"
      val canonical = PedestalDefinitions.def_vars cert
      fun attempt vars = DefGen.inst_all (Thm.PedestalDef cert vars) args
      (* [WHY] DefGen's global fresh supply changes binder spelling on each call.
         Domain extraction and later application must produce the SAME formula,
         since MP compares syntax. Select fresh names deterministically, avoiding
         every definition name (bound or free) and free names in supplied terms. *)
      fun fresh_attempt () =
        let
          val used = PedestalDefinitions.def_used_vars cert @
            List.map (fn v => v) canonical
          fun forbidden v = List.exists (fn w => Variable_eq v w) used orelse
            List.exists (Class.Expression.isFree
              (isFree_cons [] (TyVariable_id (v, TClass)) Nat.zero)) args
          fun choose 0 _ acc = List.rev acc
            | choose count index acc =
                let val v = zero_name ("guarded" ^ Int.toString index)
                     in if forbidden v then choose count (index + 1) acc
                        else choose (count - 1) (index + 1) (v :: acc)
                     end
        in attempt (choose (List.length canonical) 0 []) end
      val equation = attempt canonical handle _ => fresh_attempt ()
    in case eqParts (DefGen.concl equation) of
        SOME (lhs, EIf (guard, yes, no)) => (equation, lhs, guard, yes, no)
      | _ => raise GuardedDefinitionError "Expected a conditional class definition"
    end

  fun condition definition args = let val (_, _, guard, _, _) = parts definition args in guard end
  fun domain (Partial definition) args = condition definition args

  fun unfold_branch take_true definition args =
    let
      val (equation, _, guard, yes, no) = parts definition args
      val premise = if take_true then guard else EInject (HP (TpNeg guard))
      val env : EqSubst.env = {gl = [premise], eqs = []}
      val branch_axiom = if take_true then CondFromCompr.if_true guard yes no else CondFromCompr.if_false guard yes no
      val branch_equation = Thm.MP (Thm.Ident Fau premise) (EqSubst.weak_g env branch_axiom)
    in
      Thm.ImplR (EqSubst.eq_trans env (EqSubst.weak_g env equation) branch_equation)
    end

  fun unfold_true definition args = unfold_branch true definition args
  fun unfold_false definition args = unfold_branch false definition args
  fun unfold_partial (Partial definition) args = unfold_true definition args
  fun apply_guarded implication premise = Thm.MP premise (Thm.Weak (ctx_of premise) implication)
  fun apply_true definition args premise = apply_guarded (unfold_true definition args) premise
  fun apply_false definition args premise = apply_guarded (unfold_false definition args) premise
  fun apply_partial (Partial definition) args premise = apply_true definition args premise
end;
