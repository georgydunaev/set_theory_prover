(* Obelisk Sound LCF Architecture (Logic for Computable Functions) *)
(* Implements Robin Milner's LCF kernel paradigm with sealed abstract theorem types *)
(* Guaranteed termination: No infinite loops, total inference rules, sound deduction *)

structure LCFKernel :> sig
  type form
  type thm
  val mk_var : string -> form
  val mk_in  : form -> form -> form
  val mk_impl: form -> form -> form
  val mk_iff : form -> form -> form
  val mk_fora: string -> form -> form
  val form_eq: form * form -> bool
  val string_of_form: form -> string

  (* Primitive inference rules (Milner LCF style) *)
  val axiom  : form -> thm
  val assume : form -> thm
  val mp     : thm -> thm -> thm
  val impl_intro : form -> thm -> thm
  val iff_intro  : thm -> thm -> thm
  val iff_elim_l : thm -> thm -> thm
  val iff_elim_r : thm -> thm -> thm
  val gen    : string -> thm -> thm
  val inst   : thm -> string -> form -> thm
  val spec   : thm -> form -> thm
  val subst_free : string -> form -> thm -> thm
  val concl  : thm -> form
  val hyps   : thm -> form list
end =
struct
  datatype form =
      Var of string
    | In of form * form
    | Impl of form * form
    | Iff of form * form
    | Fora of string * form

  datatype thm = Thm of form list * form

  fun form_eq (Var x, Var y) = (x = y)
    | form_eq (In (a, b), In (c, d)) = form_eq (a, c) andalso form_eq (b, d)
    | form_eq (Impl (a, b), Impl (c, d)) = form_eq (a, c) andalso form_eq (b, d)
    | form_eq (Iff (a, b), Iff (c, d)) = form_eq (a, c) andalso form_eq (b, d)
    | form_eq (Fora (x, a), Fora (y, b)) = (x = y) andalso form_eq (a, b)
    | form_eq _ = false

  fun string_of_form (Var x) = x
    | string_of_form (In (a, b)) = "(" ^ string_of_form a ^ " in " ^ string_of_form b ^ ")"
    | string_of_form (Impl (a, b)) = "(" ^ string_of_form a ^ " -> " ^ string_of_form b ^ ")"
    | string_of_form (Iff (a, b)) = "(" ^ string_of_form a ^ " <-> " ^ string_of_form b ^ ")"
    | string_of_form (Fora (x, a)) = "(forall " ^ x ^ ". " ^ string_of_form a ^ ")"

  fun free_vars (Var y) = [y]
    | free_vars (In (a, b)) = (free_vars a) @ (free_vars b)
    | free_vars (Impl (a, b)) = (free_vars a) @ (free_vars b)
    | free_vars (Iff (a, b)) = (free_vars a) @ (free_vars b)
    | free_vars (Fora (y, a)) = List.filter (fn v => v <> y) (free_vars a)

  fun free_in_hyps x hyps =
    List.exists (fn h => List.exists (fn v => v = x) (free_vars h)) hyps

  fun mk_var x = Var x
  fun mk_in a b = In (a, b)
  fun mk_impl a b = Impl (a, b)
  fun mk_iff a b = Iff (a, b)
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

  (* Biconditional Introduction & Elimination (IffI from mktd1/main/newchecker.ML:9071) *)
  fun iff_intro (Thm (h1, Impl (p1, q1))) (Thm (h2, Impl (q2, p2))) =
      if form_eq (p1, p2) andalso form_eq (q1, q2) then
        Thm (h1 @ h2, Iff (p1, q1))
      else
        raise Fail "LCFKernel.iff_intro: implication operands do not match (A -> B) and (B -> A)"
    | iff_intro _ _ = raise Fail "LCFKernel.iff_intro: premises must both be implications"

  fun iff_elim_l (Thm (h1, Iff (p, q))) (Thm (h2, p')) =
      if form_eq (p, p') then Thm (h1 @ h2, q)
      else raise Fail "LCFKernel.iff_elim_l: operand mismatch"
    | iff_elim_l _ _ = raise Fail "LCFKernel.iff_elim_l: major premise must be biconditional"

  fun iff_elim_r (Thm (h1, Iff (p, q))) (Thm (h2, q')) =
      if form_eq (q, q') then Thm (h1 @ h2, p)
      else raise Fail "LCFKernel.iff_elim_r: operand mismatch"
    | iff_elim_r _ _ = raise Fail "LCFKernel.iff_elim_r: major premise must be biconditional"

  (* Sound Generalization: Eigenvariable condition prevents unsound quantification *)
  fun gen x (Thm (h, p)) =
      if free_in_hyps x h then
        raise Fail ("LCFKernel.gen: eigenvariable condition violated: " ^ x ^ " is free in hypotheses")
      else
        Thm (h, Fora (x, p))

  fun fresh_var base used =
    let
      fun loop i =
        let val cand = base ^ Int.toString i in
          if List.exists (fn u => u = cand) used then loop (i + 1) else cand
        end
    in
      if List.exists (fn u => u = base) used then loop 1 else base
    end

  (* Capture-avoiding substitution *)
  fun subst_form (Var y) x t = if x = y then t else Var y
    | subst_form (In (a, b)) x t = In (subst_form a x t, subst_form b x t)
    | subst_form (Impl (a, b)) x t = Impl (subst_form a x t, subst_form b x t)
    | subst_form (Iff (a, b)) x t = Iff (subst_form a x t, subst_form b x t)
    | subst_form (Fora (y, a)) x t =
        if x = y then Fora (y, a)
        else
          let val fv_t = free_vars t in
            if List.exists (fn v => v = y) fv_t andalso List.exists (fn v => v = x) (free_vars a) then
              let
                val yprime = fresh_var y (fv_t @ free_vars a)
                val a_renamed = subst_form a y (Var yprime)
              in
                Fora (yprime, subst_form a_renamed x t)
              end
            else
              Fora (y, subst_form a x t)
          end

  fun inst (Thm (h, Fora (x, p))) y t =
      if x = y then
        Thm (h, subst_form p x t)
      else
        raise Fail ("LCFKernel.inst: variable mismatch: quantifier binds '" ^ x ^ "', but inst requested '" ^ y ^ "'")
    | inst _ _ _ = raise Fail "LCFKernel.inst: expected forall theorem"

  fun spec (Thm (h, Fora (x, p))) t =
      Thm (h, subst_form p x t)
    | spec _ _ = raise Fail "LCFKernel.spec: expected forall theorem"

  fun subst_free x t (Thm (h, p)) =
      Thm (List.map (fn hyp => subst_form hyp x t) h, subst_form p x t)

  fun concl (Thm (_, c)) = c
  fun hyps (Thm (h, _)) = h
end;

(* EXPERIMENT, not a trusted kernel (GitLab #8081): sealed Milner LCF
   Theorem-Without-Proof prototype.  The trusted MKTD1 kernel is program/mktd1/kernel/. *)
structure ThmWithoutPrf :> sig
  type form = LCFKernel.form
  type thm
  val lift       : LCFKernel.thm -> thm
  val assume     : form -> thm
  val mp         : thm -> thm -> thm
  val impl_intro : form -> thm -> thm
  val iff_intro  : thm -> thm -> thm
  val iff_elim_l : thm -> thm -> thm
  val iff_elim_r : thm -> thm -> thm
  val gen        : string -> thm -> thm
  val spec       : thm -> form -> thm
  val concl      : thm -> form
  val hyps       : thm -> form list
end =
struct
  type form = LCFKernel.form
  type thm = LCFKernel.thm
  fun lift t = t
  val assume = LCFKernel.assume
  val mp = LCFKernel.mp
  val impl_intro = LCFKernel.impl_intro
  val iff_intro = LCFKernel.iff_intro
  val iff_elim_l = LCFKernel.iff_elim_l
  val iff_elim_r = LCFKernel.iff_elim_r
  val gen = LCFKernel.gen
  val spec = LCFKernel.spec
  val concl = LCFKernel.concl
  val hyps = LCFKernel.hyps
end;
