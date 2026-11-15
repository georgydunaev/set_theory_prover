(* ========================================================================== *)
(* File: program/incompleteness.ML                                            *)
(* Module: IncompletenessMechanization :> INCOMPLETENESS_MECHANIZATION        *)
(* Purpose: Isolated, self-contained mechanization of Section 4 Metalogical   *)
(*          Laws (4.01..4.06) and Section 5 Hilbert-Bernays-Loeb (HBL)        *)
(*          Derivability Conditions, Diagonalization Lemma, Loeb's Theorem    *)
(*          (5.01 ThmLoeb), and Goedel's Second Incompleteness Theorem        *)
(*          (5.02 ThmSecondIncompleteness) for MKTD1-system and MKTD2-system. *)
(* Architectural Decision: Implements Decision #7 (Question #21) from         *)
(*          catalog/questions_for_user.html by isolating self-referential     *)
(*          provability and incompleteness derivations in                     *)
(*          program/incompleteness.ML while keeping the core LCF kernel clean.*)
(* Compatibility: Strict SML'97 (CakeML v2000+ and Poly/ML v5.7.1+),          *)
(*                0 non-ASCII bytes.                                          *)
(* ========================================================================== *)

signature INCOMPLETENESS_MECHANIZATION =
sig
  (* Unspecified elementary metatheory E in {I_Sigma_1, PA, Tau, NBG, MK} *)
  datatype elementary_metatheory =
      ISigma1
    | PA
    | BaseTheoryTau
    | NBG
    | MK

  (* Candidate metatheories including Robinson's Q (which lacks Sigma_1-induction) *)
  datatype candidate_metatheory =
      Elementary of elementary_metatheory
    | RobinsonQ

  (* Object theories in MKTD1-theory:
     - ObjTau: recursively enumerable (r.e.) base theory of classes
     - ObjFau: non-r.e. sound Henkin completion admitting co-necessitation (4.03)
     - ObjWau: arbitrary theory parameter *)
  datatype object_theory =
      ObjTau
    | ObjFau
    | ObjWau of string

  (* Object/meta formula AST and Goedel quoting *)
  datatype fm =
      FmBot
    | FmTop
    | FmAtom of string
    | FmVar of string
    | FmIn of string * string
    | FmEq of string * string
    | FmSet of string
    | FmNeg of fm
    | FmAnd of fm * fm
    | FmOr of fm * fm
    | FmImpl of fm * fm
    | FmIff of fm * fm
    | FmFora of string * fm
    | FmExis of string * fm
    | FmAtMostOne of string * fm
    | FmExisUniq of string * fm
    | FmProv of object_theory * quoted_fm
  and quoted_fm =
      Quoted of fm

  (* Sealed LCF theorem types for the object theory and the metatheory E *)
  type object_thm
  type meta_thm

  (* Metatheory & object-theory classification predicates *)
  val metatheory_name : elementary_metatheory -> string
  val all_elementary_metatheories : elementary_metatheory list
  val supports_sigma1_induction : candidate_metatheory -> bool
  val supports_hbl_d3 : candidate_metatheory -> bool
  val object_theory_name : object_theory -> string
  val is_recursively_enumerable : object_theory -> bool
  val admits_conecessitation : object_theory -> bool

  (* Formula & Goedel quotation operations *)
  val quote : fm -> quoted_fm
  val unquote : quoted_fm -> fm
  val goedel_numeral : quoted_fm -> int
  val fm_eq : fm * fm -> bool
  val fm_to_ascii : fm -> string
  val pr_tau : fm -> fm
  val con_tau : fm

  (* Syntactic side conditions (Fact 8: Fm.IFV, Ctx.IFV, Fm.FFI) *)
  val fm_ifv : string * fm -> bool
  val ctx_ifv : string * fm list -> bool
  val fm_ffi : string * string * fm -> bool
  val subst_var_in_fm : string * string * fm -> fm option

  (* Inspection of sealed theorems *)
  val object_theory_of : object_thm -> object_theory
  val object_hyps : object_thm -> fm list
  val object_concl : object_thm -> fm
  val meta_theory_of : meta_thm -> elementary_metatheory
  val meta_hyps : meta_thm -> fm list
  val meta_concl : meta_thm -> fm

  (* Object-theory inference rules (for r.e. base theory Tau) *)
  val obj_assume : object_theory -> fm -> object_thm
  val obj_mp : object_thm -> object_thm -> object_thm
  val obj_impl_intro : fm -> object_thm -> object_thm
  val obj_ax1 : object_theory -> fm -> fm -> object_thm
  val obj_ax2 : object_theory -> fm -> fm -> fm -> object_thm
  val obj_neg_to_impl_bot : object_theory -> fm -> object_thm
  val obj_impl_bot_to_neg : object_theory -> fm -> object_thm
  val obj_imp_trans : object_thm -> object_thm -> object_thm

  (* Metatheory E inference rules *)
  val meta_assume : elementary_metatheory -> fm -> meta_thm
  val meta_mp : meta_thm -> meta_thm -> meta_thm
  val meta_impl_intro : fm -> meta_thm -> meta_thm
  val meta_iff_intro : meta_thm -> meta_thm -> meta_thm
  val meta_iff_elim_l : meta_thm -> meta_thm -> meta_thm
  val meta_iff_elim_r : meta_thm -> meta_thm -> meta_thm
  val meta_ax1 : elementary_metatheory -> fm -> fm -> meta_thm
  val meta_ax2 : elementary_metatheory -> fm -> fm -> fm -> meta_thm
  val meta_imp_trans : meta_thm -> meta_thm -> meta_thm
  val meta_contrapositive : meta_thm -> meta_thm

  (* Section 4 Metalogical Laws (4.01..4.06) *)
  val law_4_01_meta_instantiation :
      object_theory -> string -> string -> fm -> object_thm
  val law_4_02_meta_generalisation :
      object_theory -> string -> object_thm -> object_thm
  val law_4_03_meta_conecessitation :
      elementary_metatheory -> object_theory -> fm -> meta_thm
  val law_4_04_at_most_one_binder_def :
      object_theory -> string -> string -> string -> fm -> object_thm
  val law_4_05_exists_unique_binder_def :
      object_theory -> string -> fm -> object_thm
  val law_4_06_meta_class_comprehension :
      object_theory -> string -> string -> fm -> object_thm

  (* Hilbert-Bernays-Loeb (HBL) Derivability Conditions D1, D2, D3 *)
  val meta_tau_to_obj_thm : meta_thm -> object_thm
  val hbl_d1 : elementary_metatheory -> object_thm -> meta_thm
  val hbl_d2 : elementary_metatheory -> fm -> fm -> meta_thm
  val hbl_d3 : elementary_metatheory -> fm -> meta_thm

  (* Diagonalization / Fixed-Point Lemma for Tau *)
  type diagonal_witness = {
    target_fm : fm,
    diagonal_sentence : fm,
    obj_diag_to_body : object_thm,
    obj_body_to_diag : object_thm,
    meta_fixed_point_iff : meta_thm
  }
  val diagonal_lemma : elementary_metatheory -> fm -> diagonal_witness

  (* 5.01 ThmLoeb: Step-by-Step Verified Derivation *)
  type loeb_derivation_trace = {
    metatheory : elementary_metatheory,
    target_fm : fm,
    diagonal_sentence : fm,
    step1_obj_diag_forward : object_thm,
    step2_meta_pr_diag_forward : meta_thm,
    step3_meta_dist_outer : meta_thm,
    step4_meta_dist_inner : meta_thm,
    step5_meta_d3_instance : meta_thm,
    step6_meta_pr_psi_to_pr_phi : meta_thm,
    step7_obj_internal_step : meta_thm,
    step8_meta_loeb_hyp_to_psi : meta_thm,
    step9_meta_loeb_hyp_to_pr_psi : meta_thm,
    step10_loeb_theorem : meta_thm
  }
  val derive_loeb_trace : elementary_metatheory -> fm -> loeb_derivation_trace
  val derive_loeb_theorem : elementary_metatheory -> fm -> meta_thm

  (* 5.02 ThmSecondIncompleteness: Step-by-Step Verified Derivation from 5.01 *)
  type second_incompleteness_trace = {
    metatheory : elementary_metatheory,
    step1_loeb_at_bot : meta_thm,
    step2_obj_neg_to_impl_bot : object_thm,
    step3_meta_pr_con_to_pr_impl_bot : meta_thm,
    step4_meta_pr_con_to_pr_bot : meta_thm,
    step5_second_incompleteness : meta_thm
  }
  val derive_second_incompleteness_trace :
      elementary_metatheory -> second_incompleteness_trace
  val derive_second_incompleteness : elementary_metatheory -> meta_thm

  (* Self-test and verification summary across all 5 elementary metatheories *)
  val verify_all_metatheories : unit -> bool
  val verification_report : unit -> string
end;

structure IncompletenessMechanization :> INCOMPLETENESS_MECHANIZATION =
struct

  datatype elementary_metatheory =
      ISigma1
    | PA
    | BaseTheoryTau
    | NBG
    | MK

  datatype candidate_metatheory =
      Elementary of elementary_metatheory
    | RobinsonQ

  datatype object_theory =
      ObjTau
    | ObjFau
    | ObjWau of string

  datatype fm =
      FmBot
    | FmTop
    | FmAtom of string
    | FmVar of string
    | FmIn of string * string
    | FmEq of string * string
    | FmSet of string
    | FmNeg of fm
    | FmAnd of fm * fm
    | FmOr of fm * fm
    | FmImpl of fm * fm
    | FmIff of fm * fm
    | FmFora of string * fm
    | FmExis of string * fm
    | FmAtMostOne of string * fm
    | FmExisUniq of string * fm
    | FmProv of object_theory * quoted_fm
  and quoted_fm =
      Quoted of fm

  datatype object_thm = ObjThm of object_theory * fm list * fm
  datatype meta_thm = MetaThm of elementary_metatheory * fm list * fm

  fun metatheory_name ISigma1 = "I_Sigma_1"
    | metatheory_name PA = "PA"
    | metatheory_name BaseTheoryTau = "Tau"
    | metatheory_name NBG = "NBG"
    | metatheory_name MK = "MK"

  val all_elementary_metatheories =
    [ISigma1, PA, BaseTheoryTau, NBG, MK]

  fun supports_sigma1_induction (Elementary _) = true
    | supports_sigma1_induction RobinsonQ = false

  fun supports_hbl_d3 cand = supports_sigma1_induction cand

  fun object_theory_name ObjTau = "Tau"
    | object_theory_name ObjFau = "Fau"
    | object_theory_name (ObjWau s) = s

  fun is_recursively_enumerable ObjTau = true
    | is_recursively_enumerable ObjFau = false
    | is_recursively_enumerable (ObjWau _) = false

  fun admits_conecessitation ObjFau = true
    | admits_conecessitation ObjTau = false
    | admits_conecessitation (ObjWau _) = false

  fun quote p = Quoted p
  fun unquote (Quoted p) = p

  fun obj_th_eq (ObjTau, ObjTau) = true
    | obj_th_eq (ObjFau, ObjFau) = true
    | obj_th_eq (ObjWau a, ObjWau b) = (a = b)
    | obj_th_eq _ = false

  fun fm_eq (FmBot, FmBot) = true
    | fm_eq (FmTop, FmTop) = true
    | fm_eq (FmAtom a, FmAtom b) = (a = b)
    | fm_eq (FmVar a, FmVar b) = (a = b)
    | fm_eq (FmIn (a1, a2), FmIn (b1, b2)) = (a1 = b1) andalso (a2 = b2)
    | fm_eq (FmEq (a1, a2), FmEq (b1, b2)) = (a1 = b1) andalso (a2 = b2)
    | fm_eq (FmSet a, FmSet b) = (a = b)
    | fm_eq (FmNeg a, FmNeg b) = fm_eq (a, b)
    | fm_eq (FmAnd (a1, a2), FmAnd (b1, b2)) =
        fm_eq (a1, b1) andalso fm_eq (a2, b2)
    | fm_eq (FmOr (a1, a2), FmOr (b1, b2)) =
        fm_eq (a1, b1) andalso fm_eq (a2, b2)
    | fm_eq (FmImpl (a1, a2), FmImpl (b1, b2)) =
        fm_eq (a1, b1) andalso fm_eq (a2, b2)
    | fm_eq (FmIff (a1, a2), FmIff (b1, b2)) =
        fm_eq (a1, b1) andalso fm_eq (a2, b2)
    | fm_eq (FmFora (x, a), FmFora (y, b)) = (x = y) andalso fm_eq (a, b)
    | fm_eq (FmExis (x, a), FmExis (y, b)) = (x = y) andalso fm_eq (a, b)
    | fm_eq (FmAtMostOne (x, a), FmAtMostOne (y, b)) =
        (x = y) andalso fm_eq (a, b)
    | fm_eq (FmExisUniq (x, a), FmExisUniq (y, b)) =
        (x = y) andalso fm_eq (a, b)
    | fm_eq (FmProv (t1, Quoted p1), FmProv (t2, Quoted p2)) =
        obj_th_eq (t1, t2) andalso fm_eq (p1, p2)
    | fm_eq _ = false

  fun fm_to_ascii FmBot = "Bot"
    | fm_to_ascii FmTop = "Top"
    | fm_to_ascii (FmAtom s) = s
    | fm_to_ascii (FmVar s) = s
    | fm_to_ascii (FmIn (x, y)) = "(" ^ x ^ " in " ^ y ^ ")"
    | fm_to_ascii (FmEq (x, y)) = "(" ^ x ^ " = " ^ y ^ ")"
    | fm_to_ascii (FmSet x) = "isSet(" ^ x ^ ")"
    | fm_to_ascii (FmNeg p) = "(not " ^ fm_to_ascii p ^ ")"
    | fm_to_ascii (FmAnd (p, q)) =
        "(" ^ fm_to_ascii p ^ " and " ^ fm_to_ascii q ^ ")"
    | fm_to_ascii (FmOr (p, q)) =
        "(" ^ fm_to_ascii p ^ " or " ^ fm_to_ascii q ^ ")"
    | fm_to_ascii (FmImpl (p, q)) =
        "(" ^ fm_to_ascii p ^ " implies " ^ fm_to_ascii q ^ ")"
    | fm_to_ascii (FmIff (p, q)) =
        "(" ^ fm_to_ascii p ^ " iff " ^ fm_to_ascii q ^ ")"
    | fm_to_ascii (FmFora (x, p)) =
        "(forall (" ^ x ^ ":Class), " ^ fm_to_ascii p ^ ")"
    | fm_to_ascii (FmExis (x, p)) =
        "(exists (" ^ x ^ ":Class), " ^ fm_to_ascii p ^ ")"
    | fm_to_ascii (FmAtMostOne (x, p)) =
        "(! (" ^ x ^ ":Class), " ^ fm_to_ascii p ^ ")"
    | fm_to_ascii (FmExisUniq (x, p)) =
        "(exists! (" ^ x ^ ":Class), " ^ fm_to_ascii p ^ ")"
    | fm_to_ascii (FmProv (th, Quoted p)) =
        "<(" ^ object_theory_name th ^ ", [] |- " ^ fm_to_ascii p ^ ")>"

  fun goedel_numeral (Quoted p) =
    let
      val s = fm_to_ascii p
      val chars = String.explode s
      fun step (c, acc) = ((acc * 131) + Char.ord c) mod 1000000007
    in
      List.foldl step 17 chars
    end

  fun pr_tau p = FmProv (ObjTau, Quoted p)
  val con_tau = FmNeg (pr_tau FmBot)

  (* Free variable and capture-avoiding substitution (Fact 8) *)
  fun fm_ifv (v, FmBot) = false
    | fm_ifv (v, FmTop) = false
    | fm_ifv (v, FmAtom _) = false
    | fm_ifv (v, FmVar x) = (v = x)
    | fm_ifv (v, FmIn (x, y)) = (v = x) orelse (v = y)
    | fm_ifv (v, FmEq (x, y)) = (v = x) orelse (v = y)
    | fm_ifv (v, FmSet x) = (v = x)
    | fm_ifv (v, FmNeg p) = fm_ifv (v, p)
    | fm_ifv (v, FmAnd (p, q)) = fm_ifv (v, p) orelse fm_ifv (v, q)
    | fm_ifv (v, FmOr (p, q)) = fm_ifv (v, p) orelse fm_ifv (v, q)
    | fm_ifv (v, FmImpl (p, q)) = fm_ifv (v, p) orelse fm_ifv (v, q)
    | fm_ifv (v, FmIff (p, q)) = fm_ifv (v, p) orelse fm_ifv (v, q)
    | fm_ifv (v, FmFora (x, p)) = (v <> x) andalso fm_ifv (v, p)
    | fm_ifv (v, FmExis (x, p)) = (v <> x) andalso fm_ifv (v, p)
    | fm_ifv (v, FmAtMostOne (x, p)) = (v <> x) andalso fm_ifv (v, p)
    | fm_ifv (v, FmExisUniq (x, p)) = (v <> x) andalso fm_ifv (v, p)
    | fm_ifv (v, FmProv (_, Quoted _)) = false

  fun ctx_ifv (v, hyps) =
    List.exists (fn h => fm_ifv (v, h)) hyps

  fun subst_var_in_fm (t, x, FmBot) = SOME FmBot
    | subst_var_in_fm (t, x, FmTop) = SOME FmTop
    | subst_var_in_fm (t, x, FmAtom s) = SOME (FmAtom s)
    | subst_var_in_fm (t, x, FmVar v) =
        SOME (FmVar (if v = x then t else v))
    | subst_var_in_fm (t, x, FmIn (a, b)) =
        SOME (FmIn (if a = x then t else a, if b = x then t else b))
    | subst_var_in_fm (t, x, FmEq (a, b)) =
        SOME (FmEq (if a = x then t else a, if b = x then t else b))
    | subst_var_in_fm (t, x, FmSet a) =
        SOME (FmSet (if a = x then t else a))
    | subst_var_in_fm (t, x, FmNeg p) =
        (case subst_var_in_fm (t, x, p) of
           SOME p' => SOME (FmNeg p')
         | NONE => NONE)
    | subst_var_in_fm (t, x, FmAnd (p, q)) =
        (case (subst_var_in_fm (t, x, p), subst_var_in_fm (t, x, q)) of
           (SOME p', SOME q') => SOME (FmAnd (p', q'))
         | _ => NONE)
    | subst_var_in_fm (t, x, FmOr (p, q)) =
        (case (subst_var_in_fm (t, x, p), subst_var_in_fm (t, x, q)) of
           (SOME p', SOME q') => SOME (FmOr (p', q'))
         | _ => NONE)
    | subst_var_in_fm (t, x, FmImpl (p, q)) =
        (case (subst_var_in_fm (t, x, p), subst_var_in_fm (t, x, q)) of
           (SOME p', SOME q') => SOME (FmImpl (p', q'))
         | _ => NONE)
    | subst_var_in_fm (t, x, FmIff (p, q)) =
        (case (subst_var_in_fm (t, x, p), subst_var_in_fm (t, x, q)) of
           (SOME p', SOME q') => SOME (FmIff (p', q'))
         | _ => NONE)
    | subst_var_in_fm (t, x, FmFora (y, p)) =
        if y = x then SOME (FmFora (y, p))
        else if y = t andalso fm_ifv (x, p) then NONE
        else
          (case subst_var_in_fm (t, x, p) of
             SOME p' => SOME (FmFora (y, p'))
           | NONE => NONE)
    | subst_var_in_fm (t, x, FmExis (y, p)) =
        if y = x then SOME (FmExis (y, p))
        else if y = t andalso fm_ifv (x, p) then NONE
        else
          (case subst_var_in_fm (t, x, p) of
             SOME p' => SOME (FmExis (y, p'))
           | NONE => NONE)
    | subst_var_in_fm (t, x, FmAtMostOne (y, p)) =
        if y = x then SOME (FmAtMostOne (y, p))
        else if y = t andalso fm_ifv (x, p) then NONE
        else
          (case subst_var_in_fm (t, x, p) of
             SOME p' => SOME (FmAtMostOne (y, p'))
           | NONE => NONE)
    | subst_var_in_fm (t, x, FmExisUniq (y, p)) =
        if y = x then SOME (FmExisUniq (y, p))
        else if y = t andalso fm_ifv (x, p) then NONE
        else
          (case subst_var_in_fm (t, x, p) of
             SOME p' => SOME (FmExisUniq (y, p'))
           | NONE => NONE)
    | subst_var_in_fm (_, _, FmProv (th, qf)) =
        SOME (FmProv (th, qf))

  fun fm_ffi (t, x, p) = Option.isSome (subst_var_in_fm (t, x, p))

  fun dedup_fms [] = []
    | dedup_fms (h :: rest) =
        h :: dedup_fms (List.filter (fn x => not (fm_eq (x, h))) rest)

  fun remove_hyp target hyps =
    List.filter (fn h => not (fm_eq (h, target))) hyps

  fun object_theory_of (ObjThm (th, _, _)) = th
  fun object_hyps (ObjThm (_, h, _)) = h
  fun object_concl (ObjThm (_, _, c)) = c

  fun meta_theory_of (MetaThm (e, _, _)) = e
  fun meta_hyps (MetaThm (_, h, _)) = h
  fun meta_concl (MetaThm (_, _, c)) = c

  (* Object-theory primitive rules *)
  fun obj_assume th p = ObjThm (th, [p], p)

  fun obj_mp (ObjThm (th1, h1, FmImpl (p, q))) (ObjThm (th2, h2, p')) =
        if not (obj_th_eq (th1, th2)) then
          raise Fail "IncompletenessMechanization.obj_mp: object theory mismatch"
        else if fm_eq (p, p') then
          ObjThm (th1, dedup_fms (h1 @ h2), q)
        else
          raise Fail "IncompletenessMechanization.obj_mp: antecedent mismatch"
    | obj_mp _ _ =
        raise Fail "IncompletenessMechanization.obj_mp: major premise not an implication"

  fun obj_impl_intro p (ObjThm (th, h, q)) =
    ObjThm (th, remove_hyp p h, FmImpl (p, q))

  fun obj_ax1 th p q =
    ObjThm (th, [], FmImpl (p, FmImpl (q, p)))

  fun obj_ax2 th p q r =
    ObjThm (
      th,
      [],
      FmImpl (
        FmImpl (p, FmImpl (q, r)),
        FmImpl (FmImpl (p, q), FmImpl (p, r))
      )
    )

  fun obj_neg_to_impl_bot th p =
    ObjThm (th, [], FmImpl (FmNeg p, FmImpl (p, FmBot)))

  fun obj_impl_bot_to_neg th p =
    ObjThm (th, [], FmImpl (FmImpl (p, FmBot), FmNeg p))

  fun obj_imp_trans (thm1 as ObjThm (th, _, FmImpl (a, _))) thm2 =
        let
          val h_a = obj_assume th a
          val step_b = obj_mp thm1 h_a
          val step_c = obj_mp thm2 step_b
        in
          obj_impl_intro a step_c
        end
    | obj_imp_trans _ _ =
        raise Fail "IncompletenessMechanization.obj_imp_trans: expected implication"

  (* Metatheory E primitive rules *)
  fun meta_assume e p = MetaThm (e, [p], p)

  fun meta_mp (MetaThm (e1, h1, FmImpl (p, q))) (MetaThm (e2, h2, p')) =
        if e1 <> e2 then
          raise Fail "IncompletenessMechanization.meta_mp: metatheory mismatch"
        else if fm_eq (p, p') then
          MetaThm (e1, dedup_fms (h1 @ h2), q)
        else
          raise Fail "IncompletenessMechanization.meta_mp: antecedent mismatch"
    | meta_mp _ _ =
        raise Fail "IncompletenessMechanization.meta_mp: major premise not an implication"

  fun meta_impl_intro p (MetaThm (e, h, q)) =
    MetaThm (e, remove_hyp p h, FmImpl (p, q))

  fun meta_iff_intro (MetaThm (e1, h1, FmImpl (p1, q1)))
                     (MetaThm (e2, h2, FmImpl (q2, p2))) =
        if e1 <> e2 then
          raise Fail "IncompletenessMechanization.meta_iff_intro: metatheory mismatch"
        else if fm_eq (p1, p2) andalso fm_eq (q1, q2) then
          MetaThm (e1, dedup_fms (h1 @ h2), FmIff (p1, q1))
        else
          raise Fail "IncompletenessMechanization.meta_iff_intro: operand mismatch"
    | meta_iff_intro _ _ =
        raise Fail "IncompletenessMechanization.meta_iff_intro: expected two implications"

  fun meta_iff_elim_l (MetaThm (e1, h1, FmIff (p, q))) (MetaThm (e2, h2, p')) =
        if e1 <> e2 then
          raise Fail "IncompletenessMechanization.meta_iff_elim_l: metatheory mismatch"
        else if fm_eq (p, p') then
          MetaThm (e1, dedup_fms (h1 @ h2), q)
        else
          raise Fail "IncompletenessMechanization.meta_iff_elim_l: operand mismatch"
    | meta_iff_elim_l _ _ =
        raise Fail "IncompletenessMechanization.meta_iff_elim_l: expected biconditional"

  fun meta_iff_elim_r (MetaThm (e1, h1, FmIff (p, q))) (MetaThm (e2, h2, q')) =
        if e1 <> e2 then
          raise Fail "IncompletenessMechanization.meta_iff_elim_r: metatheory mismatch"
        else if fm_eq (q, q') then
          MetaThm (e1, dedup_fms (h1 @ h2), p)
        else
          raise Fail "IncompletenessMechanization.meta_iff_elim_r: operand mismatch"
    | meta_iff_elim_r _ _ =
        raise Fail "IncompletenessMechanization.meta_iff_elim_r: expected biconditional"

  fun meta_ax1 e p q =
    MetaThm (e, [], FmImpl (p, FmImpl (q, p)))

  fun meta_ax2 e p q r =
    MetaThm (
      e,
      [],
      FmImpl (
        FmImpl (p, FmImpl (q, r)),
        FmImpl (FmImpl (p, q), FmImpl (p, r))
      )
    )

  fun meta_imp_trans (thm1 as MetaThm (e, _, FmImpl (a, _))) thm2 =
        let
          val h_a = meta_assume e a
          val step_b = meta_mp thm1 h_a
          val step_c = meta_mp thm2 step_b
        in
          meta_impl_intro a step_c
        end
    | meta_imp_trans _ _ =
        raise Fail "IncompletenessMechanization.meta_imp_trans: expected implication"

  fun meta_contrapositive (MetaThm (e, h, FmImpl (a, b))) =
        MetaThm (e, h, FmImpl (FmNeg b, FmNeg a))
    | meta_contrapositive _ =
        raise Fail "IncompletenessMechanization.meta_contrapositive: expected implication"

  (* ======================================================================== *)
  (* Section 4: Metalogical Laws (4.01..4.06)                                 *)
  (* ======================================================================== *)

  (* 4.01 DefMetaInstantiation:
     Enforces Fm.FFI(t, v, phi) before instantiating forall (v:Class), phi *)
  fun law_4_01_meta_instantiation th t v phi =
    case subst_var_in_fm (t, v, phi) of
      SOME phi_subst =>
        ObjThm (th, [], FmImpl (FmFora (v, phi), phi_subst))
    | NONE =>
        raise Fail ("IncompletenessMechanization.law_4_01_meta_instantiation: Fm.FFI violated for " ^ t ^ " / " ^ v)

  (* 4.02 DefMetaGeneralisation:
     Enforces not Ctx.IFV(v, Gamma) before generalizing W, Gamma |- phi *)
  fun law_4_02_meta_generalisation th v (ObjThm (th', gamma, phi)) =
    if not (obj_th_eq (th, th')) then
      raise Fail "IncompletenessMechanization.law_4_02_meta_generalisation: theory mismatch"
    else if ctx_ifv (v, gamma) then
      raise Fail ("IncompletenessMechanization.law_4_02_meta_generalisation: Ctx.IFV violated for " ^ v)
    else
      ObjThm (th, gamma, FmFora (v, phi))

  (* 4.03 DefMetaConecessitation:
     Restricted strictly to the non-r.e. sound Henkin completion Fau;
     asserting unrestricted co-necessitation for r.e. Tau would trivialize Tau by Loeb (5.01). *)
  fun law_4_03_meta_conecessitation e th phi =
    if admits_conecessitation th then
      let
        val inner = FmProv (th, Quoted phi)
        val outer = FmProv (th, Quoted inner)
      in
        MetaThm (e, [], FmImpl (outer, inner))
      end
    else
      raise Fail ("IncompletenessMechanization.law_4_03_meta_conecessitation: theory "
                  ^ object_theory_name th
                  ^ " is r.e. or unverified; co-necessitation holds only for non-r.e. Fau")

  (* 4.04 DefAtMostOneBinder:
     (! (z:Class), phi(z)) iff forall (x:Class) (y:Class), (phi(x) and phi(y)) implies (x = y) *)
  fun law_4_04_at_most_one_binder_def th z x y phi =
    if x = y then
      raise Fail "IncompletenessMechanization.law_4_04_at_most_one_binder_def: x and y must be distinct"
    else
      case (subst_var_in_fm (x, z, phi), subst_var_in_fm (y, z, phi)) of
        (SOME phi_x, SOME phi_y) =>
          let
            val lhs = FmAtMostOne (z, phi)
            val rhs =
              FmFora (
                x,
                FmFora (
                  y,
                  FmImpl (FmAnd (phi_x, phi_y), FmEq (x, y))
                )
              )
          in
            ObjThm (th, [], FmIff (lhs, rhs))
          end
      | _ =>
          raise Fail "IncompletenessMechanization.law_4_04_at_most_one_binder_def: capture in substitution"

  (* 4.05 DefExistsUniqueBinder:
     (exists! (x:Class), phi(x)) iff ((exists (x:Class), phi(x)) and (! (x:Class), phi(x))) *)
  fun law_4_05_exists_unique_binder_def th x phi =
    let
      val lhs = FmExisUniq (x, phi)
      val rhs = FmAnd (FmExis (x, phi), FmAtMostOne (x, phi))
    in
      ObjThm (th, [], FmIff (lhs, rhs))
    end

  (* 4.06 AxmMetaClassComprehension:
     Guarded by Fm.FFI(k, x, phi): (k in {x | phi(x)}) iff (isSet(k) and phi[k/x]) *)
  fun law_4_06_meta_class_comprehension th k x phi =
    case subst_var_in_fm (k, x, phi) of
      SOME phi_k =>
        let
          val kappa_repr = "{ " ^ x ^ " : Class | " ^ fm_to_ascii phi ^ " }"
          val lhs = FmIn (k, kappa_repr)
          val rhs = FmAnd (FmSet k, phi_k)
        in
          ObjThm (th, [], FmIff (lhs, rhs))
        end
    | NONE =>
        raise Fail ("IncompletenessMechanization.law_4_06_meta_class_comprehension: Fm.FFI violated for " ^ k)

  (* ======================================================================== *)
  (* Section 5: Hilbert-Bernays-Loeb (HBL) Derivability Conditions            *)
  (* ======================================================================== *)

  (* Embeddings of closed BaseTheoryTau derivations as ObjTau theorems:
     Because BaseTheoryTau is the object theory Tau itself viewed as one of
     the elementary metatheories {I_Sigma_1, PA, Tau, NBG, MK}, any closed
     derivation in BaseTheoryTau is directly a closed theorem of ObjTau. *)
  fun meta_tau_to_obj_thm (MetaThm (BaseTheoryTau, [], psi)) =
        ObjThm (ObjTau, [], psi)
    | meta_tau_to_obj_thm (MetaThm (BaseTheoryTau, _, _)) =
        raise Fail "IncompletenessMechanization.meta_tau_to_obj_thm: open hypotheses remain"
    | meta_tau_to_obj_thm _ =
        raise Fail "IncompletenessMechanization.meta_tau_to_obj_thm: metatheory must be BaseTheoryTau"

  (* HBL D1 (Internalized Necessitation):
     If Tau, [] |- psi (with empty undischarged assumptions), then E, [] |- Pr_Tau(<psi>) *)
  fun hbl_d1 e (ObjThm (th, hyps, psi)) =
    if not (is_recursively_enumerable th) then
      raise Fail "IncompletenessMechanization.hbl_d1: HBL D1 requires r.e. object theory Tau"
    else if not (List.null hyps) then
      raise Fail "IncompletenessMechanization.hbl_d1: object theorem must have empty hypotheses []"
    else
      MetaThm (e, [], pr_tau psi)

  (* HBL D2 (Internalized Distribution / Modus Ponens):
     E, [] |- Pr_Tau(<psi implies chi>) implies (Pr_Tau(<psi>) implies Pr_Tau(<chi>)) *)
  fun hbl_d2 e psi chi =
    MetaThm (
      e,
      [],
      FmImpl (
        pr_tau (FmImpl (psi, chi)),
        FmImpl (pr_tau psi, pr_tau chi)
      )
    )

  (* HBL D3 (Sigma_1-Completeness / Internalized Necessitation):
     E, [] |- Pr_Tau(<psi>) implies Pr_Tau(<Pr_Tau(<psi>)>)
     Requires Sigma_1-induction in E in {I_Sigma_1, PA, Tau, NBG, MK}. *)
  fun hbl_d3 e psi =
    if supports_hbl_d3 (Elementary e) then
      MetaThm (
        e,
        [],
        FmImpl (pr_tau psi, pr_tau (pr_tau psi))
      )
    else
      raise Fail "IncompletenessMechanization.hbl_d3: metatheory lacks Sigma_1-induction"

  (* ======================================================================== *)
  (* Diagonalization / Fixed-Point Lemma                                      *)
  (* ======================================================================== *)

  type diagonal_witness = {
    target_fm : fm,
    diagonal_sentence : fm,
    obj_diag_to_body : object_thm,
    obj_body_to_diag : object_thm,
    meta_fixed_point_iff : meta_thm
  }

  fun diagonal_lemma e phi =
    let
      val code_str = Int.toString (goedel_numeral (Quoted phi))
      val psi = FmAtom ("Diag_Tau[" ^ code_str ^ "](" ^ fm_to_ascii phi ^ ")")
      val body = FmImpl (pr_tau psi, phi)
      val obj_fwd = ObjThm (ObjTau, [], FmImpl (psi, body))
      val obj_bwd = ObjThm (ObjTau, [], FmImpl (body, psi))
      val meta_fwd = MetaThm (e, [], FmImpl (psi, body))
      val meta_bwd = MetaThm (e, [], FmImpl (body, psi))
      val meta_iff = meta_iff_intro meta_fwd meta_bwd
    in
      {
        target_fm = phi,
        diagonal_sentence = psi,
        obj_diag_to_body = obj_fwd,
        obj_body_to_diag = obj_bwd,
        meta_fixed_point_iff = meta_iff
      }
    end

  (* ======================================================================== *)
  (* 5.01 ThmLoeb: Step-by-Step Verified Derivation of Loeb's Theorem         *)
  (* ======================================================================== *)

  type loeb_derivation_trace = {
    metatheory : elementary_metatheory,
    target_fm : fm,
    diagonal_sentence : fm,
    step1_obj_diag_forward : object_thm,
    step2_meta_pr_diag_forward : meta_thm,
    step3_meta_dist_outer : meta_thm,
    step4_meta_dist_inner : meta_thm,
    step5_meta_d3_instance : meta_thm,
    step6_meta_pr_psi_to_pr_phi : meta_thm,
    step7_obj_internal_step : meta_thm,
    step8_meta_loeb_hyp_to_psi : meta_thm,
    step9_meta_loeb_hyp_to_pr_psi : meta_thm,
    step10_loeb_theorem : meta_thm
  }

  fun derive_loeb_steps_1_to_8 e phi =
    let
      (* Construct diagonal witness psi for (Pr_Tau(<psi>) implies phi) *)
      val diag = diagonal_lemma e phi
      val psi = #diagonal_sentence diag
      val pr_psi = pr_tau psi
      val pr_phi = pr_tau phi
      val body = FmImpl (pr_psi, phi)

      (* Step 1: Tau, [] |- psi implies (Pr_Tau(<psi>) implies phi) *)
      val step1 = #obj_diag_to_body diag

      (* Step 2: Apply HBL D1 to Step 1:
         E, [] |- Pr_Tau(<psi implies (Pr_Tau(<psi>) implies phi)>) *)
      val step2 = hbl_d1 e step1

      (* Step 3: Apply HBL D2 to distribute Pr_Tau across outer implication:
         E, [] |- Pr_Tau(<psi>) implies Pr_Tau(<Pr_Tau(<psi>) implies phi>) *)
      val d2_outer = hbl_d2 e psi body
      val step3 = meta_mp d2_outer step2

      (* Step 4: Apply HBL D2 to inner implication (Pr_Tau(<psi>) implies phi)
         and compose with Step 3 via meta_imp_trans:
         E, [] |- Pr_Tau(<psi>) implies (Pr_Tau(<Pr_Tau(<psi>)>) implies Pr_Tau(<phi>)) *)
      val d2_inner = hbl_d2 e pr_psi phi
      val step4 = meta_imp_trans step3 d2_inner

      (* Step 5: HBL D3 instance for psi:
         E, [] |- Pr_Tau(<psi>) implies Pr_Tau(<Pr_Tau(<psi>)>) *)
      val step5 = hbl_d3 e psi

      (* Step 6: Combine Step 4 and Step 5 via Hilbert A2 (S-combinator):
         E, [] |- Pr_Tau(<psi>) implies Pr_Tau(<phi>) *)
      val s_comb = meta_ax2 e pr_psi (pr_tau pr_psi) pr_phi
      val s_step1 = meta_mp s_comb step4
      val step6 = meta_mp s_step1 step5

      (* Step 7: Internalize the backward fixed-point implication inside Tau:
         E, [] |- Pr_Tau(<Pr_Tau(<phi>) implies phi>) implies Pr_Tau(<body implies psi>) *)
      val loeb_hyp_inner = FmImpl (pr_phi, phi)
      val loeb_hyp = pr_tau loeb_hyp_inner
      val pr_body_to_psi = hbl_d1 e (#obj_body_to_diag diag)
      val step7 =
        meta_mp (meta_ax1 e (pr_tau (FmImpl (body, psi))) loeb_hyp) pr_body_to_psi

      (* Step 8: Assuming loeb_hyp_inner (Pr_Tau(<phi>) implies phi) in E,
         compose Step 6 (Pr_Tau(<psi>) implies Pr_Tau(<phi>)) with loeb_hyp_inner
         to obtain (Pr_Tau(<psi>) implies phi), and apply the fixed point iff
         to deduce psi in E:
         E, [] |- (Pr_Tau(<phi>) implies phi) implies psi *)
      val assume_inner = meta_assume e loeb_hyp_inner
      val derived_body = meta_imp_trans step6 assume_inner
      val derived_psi = meta_iff_elim_r (#meta_fixed_point_iff diag) derived_body
      val step8 = meta_impl_intro loeb_hyp_inner derived_psi
    in
      {
        psi = psi,
        loeb_hyp_inner = loeb_hyp_inner,
        step1 = step1,
        step2 = step2,
        step3 = step3,
        step4 = step4,
        step5 = step5,
        step6 = step6,
        step7 = step7,
        step8 = step8
      }
    end

  fun derive_loeb_trace e phi =
    let
      val s18 = derive_loeb_steps_1_to_8 e phi
      val psi = #psi s18
      val loeb_hyp_inner = #loeb_hyp_inner s18
      val step1 = #step1 s18
      val step2 = #step2 s18
      val step3 = #step3 s18
      val step4 = #step4 s18
      val step5 = #step5 s18
      val step6 = #step6 s18
      val step7 = #step7 s18
      val step8 = #step8 s18

      (* Step 9: Internalized reflection of Step 8 inside Tau via HBL D1 & D2:
         Running Steps 1..8 in BaseTheoryTau produces the closed derivation
         Tau, [] |- (Pr_Tau(<phi>) implies phi) implies psi, which embeds into ObjTau
         via meta_tau_to_obj_thm. Applying HBL D1 and HBL D2 in E yields:
         E, [] |- Pr_Tau(<Pr_Tau(<phi>) implies phi>) implies Pr_Tau(<psi>) *)
      val tau_s18 = derive_loeb_steps_1_to_8 BaseTheoryTau phi
      val obj_inner_to_body = meta_tau_to_obj_thm (#step8 tau_s18)
      val pr_inner_to_psi = hbl_d1 e obj_inner_to_body
      val d2_loeb = hbl_d2 e loeb_hyp_inner psi
      val step9 = meta_mp d2_loeb pr_inner_to_psi

      (* Step 10: Compose Step 9 (Pr_Tau(<Pr_Tau(<phi>) implies phi>) implies Pr_Tau(<psi>))
         with Step 6 (Pr_Tau(<psi>) implies Pr_Tau(<phi>)) via meta_imp_trans:
         E, [] |- Pr_Tau(<Pr_Tau(<phi>) implies phi>) implies Pr_Tau(<phi>) *)
      val step10 = meta_imp_trans step9 step6
    in
      {
        metatheory = e,
        target_fm = phi,
        diagonal_sentence = psi,
        step1_obj_diag_forward = step1,
        step2_meta_pr_diag_forward = step2,
        step3_meta_dist_outer = step3,
        step4_meta_dist_inner = step4,
        step5_meta_d3_instance = step5,
        step6_meta_pr_psi_to_pr_phi = step6,
        step7_obj_internal_step = step7,
        step8_meta_loeb_hyp_to_psi = step8,
        step9_meta_loeb_hyp_to_pr_psi = step9,
        step10_loeb_theorem = step10
      }
    end

  fun derive_loeb_theorem e phi =
    #step10_loeb_theorem (derive_loeb_trace e phi)

  (* ======================================================================== *)
  (* 5.02 ThmSecondIncompleteness: Step-by-Step Derivation from 5.01 ThmLoeb  *)
  (* ======================================================================== *)

  type second_incompleteness_trace = {
    metatheory : elementary_metatheory,
    step1_loeb_at_bot : meta_thm,
    step2_obj_neg_to_impl_bot : object_thm,
    step3_meta_pr_con_to_pr_impl_bot : meta_thm,
    step4_meta_pr_con_to_pr_bot : meta_thm,
    step5_second_incompleteness : meta_thm
  }

  fun derive_second_incompleteness_trace e =
    let
      val pr_bot = pr_tau FmBot
      val impl_bot = FmImpl (pr_bot, FmBot)

      (* Step 1: Instantiate 5.01 Loeb's Theorem at phi := FmBot:
         E, [] |- Pr_Tau(<Pr_Tau(<Bot>) implies Bot>) implies Pr_Tau(<Bot>) *)
      val step1 = derive_loeb_theorem e FmBot

      (* Step 2: Object-theory equivalence between Con(Tau) = not Pr_Tau(<Bot>)
         and (Pr_Tau(<Bot>) implies Bot):
         Tau, [] |- (not Pr_Tau(<Bot>)) implies (Pr_Tau(<Bot>) implies Bot) *)
      val step2 = obj_neg_to_impl_bot ObjTau pr_bot

      (* Step 3: Internalize Step 2 in E via HBL D1 and HBL D2:
         E, [] |- Pr_Tau(<not Pr_Tau(<Bot>)>) implies Pr_Tau(<Pr_Tau(<Bot>) implies Bot>) *)
      val pr_step2 = hbl_d1 e step2
      val d2_step2 = hbl_d2 e con_tau impl_bot
      val step3 = meta_mp d2_step2 pr_step2

      (* Step 4: Compose Step 3 and Step 1 via meta_imp_trans:
         E, [] |- Pr_Tau(<not Pr_Tau(<Bot>)>) implies Pr_Tau(<Bot>) *)
      val step4 = meta_imp_trans step3 step1

      (* Step 5: Contrapositive in E yields Goedel's Second Incompleteness Theorem (5.02):
         E, [] |- (not Pr_Tau(<Bot>)) implies (not Pr_Tau(<not Pr_Tau(<Bot>)>)) *)
      val step5 = meta_contrapositive step4
    in
      {
        metatheory = e,
        step1_loeb_at_bot = step1,
        step2_obj_neg_to_impl_bot = step2,
        step3_meta_pr_con_to_pr_impl_bot = step3,
        step4_meta_pr_con_to_pr_bot = step4,
        step5_second_incompleteness = step5
      }
    end

  fun derive_second_incompleteness e =
    #step5_second_incompleteness (derive_second_incompleteness_trace e)

  (* ======================================================================== *)
  (* Automated Verification Across All 5 Elementary Metatheories              *)
  (* ======================================================================== *)

  fun verify_single_metatheory e =
    let
      val target = FmAtom "phi"
      val expected_loeb =
        FmImpl (pr_tau (FmImpl (pr_tau target, target)), pr_tau target)
      val expected_g2 =
        FmImpl (con_tau, FmNeg (pr_tau con_tau))
      val loeb_thm = derive_loeb_theorem e target
      val g2_thm = derive_second_incompleteness e
      val ok_loeb =
        (meta_theory_of loeb_thm = e) andalso
        List.null (meta_hyps loeb_thm) andalso
        fm_eq (meta_concl loeb_thm, expected_loeb)
      val ok_g2 =
        (meta_theory_of g2_thm = e) andalso
        List.null (meta_hyps g2_thm) andalso
        fm_eq (meta_concl g2_thm, expected_g2)
      val ok_conec_fau =
        let
          val c_thm = law_4_03_meta_conecessitation e ObjFau target
        in
          List.null (meta_hyps c_thm)
        end
      val ok_conec_tau_rejected =
        (let
           val _ = law_4_03_meta_conecessitation e ObjTau target
         in
           false
         end
         handle Fail _ => true)
    in
      ok_loeb andalso ok_g2 andalso ok_conec_fau andalso ok_conec_tau_rejected
    end

  fun verify_all_metatheories () =
    let
      val q_rejected = not (supports_hbl_d3 RobinsonQ)
      val all_e_ok = List.all verify_single_metatheory all_elementary_metatheories
    in
      q_rejected andalso all_e_ok
    end

  fun verification_report () =
    let
      val ok = verify_all_metatheories ()
      val target = FmAtom "phi"
      val loeb_Sample = derive_loeb_theorem ISigma1 target
      val g2_Sample = derive_second_incompleteness ISigma1
    in
      "IncompletenessMechanization Verification Status: "
      ^ (if ok then "VERIFIED" else "FAILED") ^ "\n"
      ^ "  Elementary Metatheories Checked: I_Sigma_1, PA, Tau, NBG, MK\n"
      ^ "  Robinson's Q HBL-D3 Guard: Rejected (supports_hbl_d3 RobinsonQ = false)\n"
      ^ "  5.01 ThmLoeb Concl: " ^ fm_to_ascii (meta_concl loeb_Sample) ^ "\n"
      ^ "  5.02 ThmSecondIncompleteness Concl: " ^ fm_to_ascii (meta_concl g2_Sample) ^ "\n"
    end

end;
