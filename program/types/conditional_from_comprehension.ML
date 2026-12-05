(**
  program/types/conditional_from_comprehension.ML

  D12 (operator 2026-12-04): the two laws of the class conditional, derived in the core.

      if_true  phi A B  :  |- phi  --> ((IF phi THEN A ELSE B FI) = A)
      if_false phi A B  :  |- ~phi --> ((IF phi THEN A ELSE B FI) = B)

  [WHY] The kernel rule IfDef (newchecker/06_definitions.ML) defines the conditional as the class
  c = {z | (phi /\ z in A) \/ (~phi /\ z in B)}.  The proof is the lemma of
  docs/models/mktd1_model.tex, "Conditionals are eliminable":
    under phi, a member w of c satisfies phi /\ w in A (the other disjunct contradicts phi),
    so w in A; and a member w of A is a set (def_is_set) with phi /\ w in A, so w in c;
    hence c and A have the same members, and IF phi THEN A ELSE B FI = c = A (EqDef).
  The case ~phi is the same with B.  The statements are those of the primitive axioms IfTrueAx and
  IfFalseAx (compared below), so every library proof can use these instead; the primitives stay
  in the kernel, unused.  Loaded before types/universe_definitions.ML, so it uses only
  SeqKitBase.
**)

structure CondFromCompr =
struct
local
  open GlobVar
  open ThmWithPrf
  open SeqKitBase

  exception CondFromComprError of string
  fun err s = raise CondFromComprError s

  fun dest_iff f = case f of EInject (HP (TpIff (a, b))) => (a, b) | _ => err "dest_iff"
  fun dest_and f = case f of EInject (HP (TpAnd (a, b))) => (a, b) | _ => err "dest_and"

  (* gl |- w set   from   gl |- w in X *)
  fun in_to_set th_in =
    let
      val (w, X) = dest_in (concl th_in)
      val th_def = unf def_set_cert [w]
      val (_, rhs) = dest_iff (concl th_def)
    in
      bwd th_def (exI rhs X th_in)
    end

  (* |- (w in K) <-> ((w set) /\ body[w/z])  for the comprehension term K *)
  fun kappa_iff K w =
    case K of
        EInject (HC (CpKappa (b as Fm_TyBound_id (TyBound_id (TyVariable_id (zv, _), _))))) =>
          allE (allI zv (Thm.ComprAx b)) [w]
      | _ => err "kappa_iff: not a comprehension term"

  (* gl |- IF phi THEN A ELSE B FI = C, where C is A (take_true) or B; gl = [phi] or [~phi] *)
  fun branch take_true phi A B =
    let
      val gl = [if take_true then phi else Neg phi]
      val C = if take_true then A else B
      val z = DefGen.fresh_var ()
      val th_def = lift gl (Thm.IfDef phi A B z)
      val (E, K) = dest_eq (concl th_def)
      val th_EK = eq_sub1 th_def       (* gl |- E c= K *)
      val th_KE = eq_sub2 th_def       (* gl |- K c= E *)
      (* E c= C *)
      val w1 = DefGen.fresh_var ()
      val h1 = In (EVar w1) E
      val gl1 = h1 :: gl
      val th_w_K = subE (lift gl1 th_EK) (hyp gl1 h1)
      val th_conj = fwd (kappa_iff K (EVar w1)) th_w_K
      val th_or = andE2 th_conj
      val (d1, d2) = dest_or (concl th_or)
      val th_case1 =
        let val g = d1 :: gl1 val th = hyp g d1 in
          if take_true then andE2 th
          else botE (negE (lift g (hyp gl (Neg phi))) (andE1 th)) (In (EVar w1) C)
        end
      val th_case2 =
        let val g = d2 :: gl1 val th = hyp g d2 in
          if take_true then botE (negE (andE1 th) (lift g (hyp gl phi))) (In (EVar w1) C)
          else andE2 th
        end
      val th_E_sub_C = subI E C w1 (orE th_or th_case1 th_case2)
      (* C c= E *)
      val w2 = DefGen.fresh_var ()
      val h2 = In (EVar w2) C
      val gl2 = h2 :: gl
      val th_w_C = hyp gl2 h2
      val th_guard = lift gl2 (hyp gl (List.hd gl))
      val iff2 = kappa_iff K (EVar w2)
      val (_, rhs2) = dest_iff (concl iff2)
      val (e1, e2) = dest_or (#2 (dest_and rhs2))
      val th_body =
        if take_true then orI1 e2 (andI th_guard th_w_C)
        else orI2 e1 (andI th_guard th_w_C)
      val th_w_K2 = bwd iff2 (andI (in_to_set th_w_C) th_body)
      val th_C_sub_E = subI C E w2 (subE (lift gl2 th_KE) th_w_K2)
    in
      impI (eqI th_E_sub_C th_C_sub_E)
    end

  fun check name th prim_stmt =
    if Thm.Stmt_Expression th <> prim_stmt
    then err (name ^ ": the derived statement differs from the primitive axiom")
    else if List.exists (fn a => a = "axm_if_true" orelse a = "axm_if_false") (Thm.axioms_used (Thm.prf th))
    then err (name ^ ": the derivation uses a primitive conditional axiom")
    else th
in
  fun if_true phi A B : Thm = check "if_true" (branch true phi A B) (IfTrueAx_Stmt_Expression phi A B)
  fun if_false phi A B : Thm = check "if_false" (branch false phi A B) (IfFalseAx_Stmt_Expression phi A B)
end
end;
