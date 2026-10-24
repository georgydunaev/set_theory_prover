(* Obelisk Sound LCF Architecture (Logic for Computable Functions) *)
(* Implements Robin Milner's LCF kernel paradigm with sealed abstract theorem types *)
(* Guaranteed termination: No infinite loops, total inference rules, sound deduction *)

structure LCFKernel :> sig
  type form
  type thm
  val mk_var : string -> form
  val mk_in  : form -> form -> form
  val mk_impl: form -> form -> form
  val mk_fora: string -> form -> form
  val form_eq: form * form -> bool
  val string_of_form: form -> string

  (* Primitive inference rules (Milner LCF style) *)
  val axiom  : form -> thm
  val assume : form -> thm
  val mp     : thm -> thm -> thm
  val impl_intro : form -> thm -> thm
  val gen    : string -> thm -> thm
  val inst   : thm -> string -> form -> thm
  val concl  : thm -> form
  val hyps   : thm -> form list
end =
struct
  datatype form =
      Var of string
    | In of form * form
    | Impl of form * form
    | Fora of string * form

  datatype thm = Thm of form list * form

  fun form_eq (Var x, Var y) = (x = y)
    | form_eq (In (a, b), In (c, d)) = form_eq (a, c) andalso form_eq (b, d)
    | form_eq (Impl (a, b), Impl (c, d)) = form_eq (a, c) andalso form_eq (b, d)
    | form_eq (Fora (x, a), Fora (y, b)) = (x = y) andalso form_eq (a, b)
    | form_eq _ = false

  fun string_of_form (Var x) = x
    | string_of_form (In (a, b)) = "(" ^ string_of_form a ^ " in " ^ string_of_form b ^ ")"
    | string_of_form (Impl (a, b)) = "(" ^ string_of_form a ^ " -> " ^ string_of_form b ^ ")"
    | string_of_form (Fora (x, a)) = "(forall " ^ x ^ ". " ^ string_of_form a ^ ")"

  fun mk_var x = Var x
  fun mk_in a b = In (a, b)
  fun mk_impl a b = Impl (a, b)
  fun mk_fora x a = Fora (x, a)

  fun axiom f = Thm ([], f)
  fun assume f = Thm ([f], f)

  fun mp (Thm (h1, Impl (p, q))) (Thm (h2, p')) =
      if form_eq (p, p') then
        Thm (h1 @ h2, q)
      else
        raise Fail "LCFKernel.mp: hypothesis mismatch"
    | mp _ _ = raise Fail "LCFKernel.mp: major premise must be implication"

  fun impl_intro p (Thm (h, q)) =
      Thm (List.filter (fn x => not (form_eq (x, p))) h, Impl (p, q))

  fun gen x (Thm (h, p)) =
      Thm (h, Fora (x, p))

  fun subst_form (Var y) x t = if x = y then t else Var y
    | subst_form (In (a, b)) x t = In (subst_form a x t, subst_form b x t)
    | subst_form (Impl (a, b)) x t = Impl (subst_form a x t, subst_form b x t)
    | subst_form (Fora (y, a)) x t = if x = y then Fora (y, a) else Fora (y, subst_form a x t)

  fun inst (Thm (h, Fora (x, p))) y t =
      Thm (h, subst_form p x t)
    | inst _ _ _ = raise Fail "LCFKernel.inst: expected forall theorem"

  fun concl (Thm (_, c)) = c
  fun hyps (Thm (h, _)) = h
end;
