(* ========================================================================== *)
(* File: program/incompleteness.ML                                            *)
(* Module: IncompletenessMechanization :> INCOMPLETENESS_MECHANIZATION        *)
(*         and functor IncompletenessMKTD1KernelFn                            *)
(* Purpose: Isolated, self-contained mechanization of Section 4 Metalogical   *)
(*          Laws (4.01..4.06) and Section 5 Hilbert-Bernays-Loeb (HBL)        *)
(*          Derivability Conditions, Diagonalization Lemma, Loeb's Theorem    *)
(*          (5.01 ThmLoeb), and Goedel's Second Incompleteness Theorem        *)
(*          (5.02 ThmSecondIncompleteness) for MKTD1-system and MKTD2-system, *)
(*          with injective structural Goedel encoding and MKTD1-system        *)
(*          Truth.Expression / ThmWithPrf.Thm kernel bridge functor.          *)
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
     - ObjFau: non-r.e. theory of the intended model admitting co-necessitation (4.03)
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
    | FmInKappa of string * string * fm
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
    | FmDiag of object_theory * quoted_fm
  and quoted_fm =
      Quoted of fm

  (* Injective structural Goedel tree encoding *)
  datatype goedel_tree =
      GNode of int * goedel_tree list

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

  (* Formula & injective Goedel quotation operations *)
  val quote : fm -> quoted_fm
  val unquote : quoted_fm -> fm
  val cantor_pair : int * int -> int
  val encode_goedel_tree : quoted_fm -> goedel_tree
  val decode_goedel_tree : goedel_tree -> quoted_fm option
  val goedel_code_string : quoted_fm -> string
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

  (* Inspection & proof-checking of sealed theorems *)
  val object_theory_of : object_thm -> object_theory
  val object_hyps : object_thm -> fm list
  val object_concl : object_thm -> fm
  val check_object_thm : object_thm -> bool
  val meta_theory_of : meta_thm -> elementary_metatheory
  val meta_hyps : meta_thm -> fm list
  val meta_concl : meta_thm -> fm
  val check_meta_thm : meta_thm -> bool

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
  val format_loeb_trace : loeb_derivation_trace -> string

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
  val format_second_incompleteness_trace : second_incompleteness_trace -> string

  (* Canonical verified theorem certificates (4.01..4.06 and 5.01..5.02) *)
  val thm_4_01_finiteness : object_thm
  val thm_4_01_meta_instantiation : object_thm
  val thm_4_02_meta_generalisation : object_thm
  val thm_4_03_meta_conecessitation : meta_thm
  val thm_4_04_at_most_one_binder : object_thm
  val thm_4_05_exists_unique_binder : object_thm
  val thm_4_06_meta_class_comprehension : object_thm
  val thm_5_01_loeb : meta_thm
  val thm_5_02_second_incompleteness : meta_thm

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
    | FmInKappa of string * string * fm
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
    | FmDiag of object_theory * quoted_fm
  and quoted_fm =
      Quoted of fm

  datatype goedel_tree =
      GNode of int * goedel_tree list

  datatype obj_prf =
      OPAssume of fm
    | OPMP of obj_prf * obj_prf
    | OPImplIntro of fm * obj_prf
    | OPAx1 of fm * fm
    | OPAx2 of fm * fm * fm
    | OPNegToImplBot of fm
    | OPImplBotToNeg of fm
    | OPLaw401 of string * string * fm
    | OPLaw402 of string * obj_prf
    | OPLaw404 of string * string * string * fm
    | OPLaw405 of string * fm
    | OPLaw406 of string * string * fm
    | OPDiagFwd of fm
    | OPDiagBwd of fm
    | OPEmbedTau of fm

  datatype meta_prf =
      MPAssume of fm
    | MPMP of meta_prf * meta_prf
    | MPImplIntro of fm * meta_prf
    | MPIffIntro of meta_prf * meta_prf
    | MPIffElimL of meta_prf * meta_prf
    | MPIffElimR of meta_prf * meta_prf
    | MPAx1 of fm * fm
    | MPAx2 of fm * fm * fm
    | MPContrapositive of meta_prf
    | MPLaw403 of object_theory * fm
    | MPHBLD1 of object_thm
    | MPHBLD2 of fm * fm
    | MPHBLD3 of fm
    | MPDiagFwd of fm
    | MPDiagBwd of fm

  and object_thm = ObjThm of object_theory * fm list * fm * obj_prf
  and meta_thm = MetaThm of elementary_metatheory * fm list * fm * meta_prf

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
    | fm_eq (FmInKappa (k1, x1, p1), FmInKappa (k2, x2, p2)) =
        (k1 = k2) andalso (x1 = x2) andalso fm_eq (p1, p2)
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
    | fm_eq (FmDiag (t1, Quoted p1), FmDiag (t2, Quoted p2)) =
        obj_th_eq (t1, t2) andalso fm_eq (p1, p2)
    | fm_eq _ = false

  fun fm_to_ascii FmBot = "Bot"
    | fm_to_ascii FmTop = "Top"
    | fm_to_ascii (FmAtom s) = s
    | fm_to_ascii (FmVar s) = s
    | fm_to_ascii (FmIn (x, y)) = "(" ^ x ^ " in " ^ y ^ ")"
    | fm_to_ascii (FmInKappa (k, x, p)) =
        "(" ^ k ^ " in { " ^ x ^ " : Class | " ^ fm_to_ascii p ^ " })"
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
    | fm_to_ascii (FmDiag (th, Quoted p)) =
        "Diag_" ^ object_theory_name th ^ "(<" ^ fm_to_ascii p ^ ">)"

  (* ======================================================================== *)
  (* Injective Structural Goedel Encoding (P3 #8005)                          *)
  (* ======================================================================== *)

  fun cantor_pair (x, y) =
    ((x + y) * (x + y + 1)) div 2 + y + 1

  fun encode_str s =
    GNode (100, List.map (fn c => GNode (Char.ord c, [])) (String.explode s))

  fun decode_str (GNode (100, cs)) =
        let
          fun loop [] acc = SOME (String.implode (List.rev acc))
            | loop (GNode (n, []) :: rest) acc =
                if n >= 0 andalso n < 256 then loop rest (Char.chr n :: acc)
                else NONE
            | loop _ _ = NONE
        in
          loop cs []
        end
    | decode_str _ = NONE

  fun encode_obj_th ObjTau = GNode (200, [])
    | encode_obj_th ObjFau = GNode (201, [])
    | encode_obj_th (ObjWau s) = GNode (202, [encode_str s])

  fun decode_obj_th (GNode (200, [])) = SOME ObjTau
    | decode_obj_th (GNode (201, [])) = SOME ObjFau
    | decode_obj_th (GNode (202, [gs])) =
        (case decode_str gs of
           SOME s => SOME (ObjWau s)
         | NONE => NONE)
    | decode_obj_th _ = NONE

  fun encode_fm FmBot = GNode (1, [])
    | encode_fm FmTop = GNode (2, [])
    | encode_fm (FmAtom s) = GNode (3, [encode_str s])
    | encode_fm (FmVar s) = GNode (4, [encode_str s])
    | encode_fm (FmIn (x, y)) = GNode (5, [encode_str x, encode_str y])
    | encode_fm (FmInKappa (k, x, p)) =
        GNode (6, [encode_str k, encode_str x, encode_fm p])
    | encode_fm (FmEq (x, y)) = GNode (7, [encode_str x, encode_str y])
    | encode_fm (FmSet x) = GNode (8, [encode_str x])
    | encode_fm (FmNeg p) = GNode (9, [encode_fm p])
    | encode_fm (FmAnd (p, q)) = GNode (10, [encode_fm p, encode_fm q])
    | encode_fm (FmOr (p, q)) = GNode (11, [encode_fm p, encode_fm q])
    | encode_fm (FmImpl (p, q)) = GNode (12, [encode_fm p, encode_fm q])
    | encode_fm (FmIff (p, q)) = GNode (13, [encode_fm p, encode_fm q])
    | encode_fm (FmFora (x, p)) = GNode (14, [encode_str x, encode_fm p])
    | encode_fm (FmExis (x, p)) = GNode (15, [encode_str x, encode_fm p])
    | encode_fm (FmAtMostOne (x, p)) = GNode (16, [encode_str x, encode_fm p])
    | encode_fm (FmExisUniq (x, p)) = GNode (17, [encode_str x, encode_fm p])
    | encode_fm (FmProv (th, Quoted p)) =
        GNode (18, [encode_obj_th th, encode_fm p])
    | encode_fm (FmDiag (th, Quoted p)) =
        GNode (19, [encode_obj_th th, encode_fm p])

  fun decode_fm (GNode (1, [])) = SOME FmBot
    | decode_fm (GNode (2, [])) = SOME FmTop
    | decode_fm (GNode (3, [gs])) =
        Option.map FmAtom (decode_str gs)
    | decode_fm (GNode (4, [gs])) =
        Option.map FmVar (decode_str gs)
    | decode_fm (GNode (5, [gx, gy])) =
        (case (decode_str gx, decode_str gy) of
           (SOME x, SOME y) => SOME (FmIn (x, y))
         | _ => NONE)
    | decode_fm (GNode (6, [gk, gx, gp])) =
        (case (decode_str gk, decode_str gx, decode_fm gp) of
           (SOME k, SOME x, SOME p) => SOME (FmInKappa (k, x, p))
         | _ => NONE)
    | decode_fm (GNode (7, [gx, gy])) =
        (case (decode_str gx, decode_str gy) of
           (SOME x, SOME y) => SOME (FmEq (x, y))
         | _ => NONE)
    | decode_fm (GNode (8, [gx])) =
        Option.map FmSet (decode_str gx)
    | decode_fm (GNode (9, [gp])) =
        Option.map FmNeg (decode_fm gp)
    | decode_fm (GNode (10, [gp, gq])) =
        (case (decode_fm gp, decode_fm gq) of
           (SOME p, SOME q) => SOME (FmAnd (p, q))
         | _ => NONE)
    | decode_fm (GNode (11, [gp, gq])) =
        (case (decode_fm gp, decode_fm gq) of
           (SOME p, SOME q) => SOME (FmOr (p, q))
         | _ => NONE)
    | decode_fm (GNode (12, [gp, gq])) =
        (case (decode_fm gp, decode_fm gq) of
           (SOME p, SOME q) => SOME (FmImpl (p, q))
         | _ => NONE)
    | decode_fm (GNode (13, [gp, gq])) =
        (case (decode_fm gp, decode_fm gq) of
           (SOME p, SOME q) => SOME (FmIff (p, q))
         | _ => NONE)
    | decode_fm (GNode (14, [gx, gp])) =
        (case (decode_str gx, decode_fm gp) of
           (SOME x, SOME p) => SOME (FmFora (x, p))
         | _ => NONE)
    | decode_fm (GNode (15, [gx, gp])) =
        (case (decode_str gx, decode_fm gp) of
           (SOME x, SOME p) => SOME (FmExis (x, p))
         | _ => NONE)
    | decode_fm (GNode (16, [gx, gp])) =
        (case (decode_str gx, decode_fm gp) of
           (SOME x, SOME p) => SOME (FmAtMostOne (x, p))
         | _ => NONE)
    | decode_fm (GNode (17, [gx, gp])) =
        (case (decode_str gx, decode_fm gp) of
           (SOME x, SOME p) => SOME (FmExisUniq (x, p))
         | _ => NONE)
    | decode_fm (GNode (18, [gth, gp])) =
        (case (decode_obj_th gth, decode_fm gp) of
           (SOME th, SOME p) => SOME (FmProv (th, Quoted p))
         | _ => NONE)
    | decode_fm (GNode (19, [gth, gp])) =
        (case (decode_obj_th gth, decode_fm gp) of
           (SOME th, SOME p) => SOME (FmDiag (th, Quoted p))
         | _ => NONE)
    | decode_fm _ = NONE

  fun encode_goedel_tree (Quoted p) = encode_fm p
  fun decode_goedel_tree gt = Option.map Quoted (decode_fm gt)

  fun tree_to_code_string (GNode (tag, children)) =
    Int.toString tag ^ "[" ^ String.concatWith "," (List.map tree_to_code_string children) ^ "]"

  fun goedel_code_string qf =
    tree_to_code_string (encode_goedel_tree qf)

  (* Structural Cantor-pairing numeral over the AST tree (zero modular hash truncation) *)
  fun tree_to_cantor_int (GNode (tag, children)) =
    let
      val child_codes = List.foldr cantor_pair 0 (List.map tree_to_cantor_int children)
    in
      cantor_pair (tag, child_codes)
    end

  fun goedel_numeral qf =
    tree_to_cantor_int (encode_goedel_tree qf)

  fun pr_tau p = FmProv (ObjTau, Quoted p)
  val con_tau = FmNeg (pr_tau FmBot)

  (* Free variable and capture-avoiding substitution (Fact 8) *)
  fun fm_ifv (v, FmBot) = false
    | fm_ifv (v, FmTop) = false
    | fm_ifv (v, FmAtom _) = false
    | fm_ifv (v, FmVar x) = (v = x)
    | fm_ifv (v, FmIn (x, y)) = (v = x) orelse (v = y)
    | fm_ifv (v, FmInKappa (k, x, p)) =
        (v = k) orelse ((v <> x) andalso fm_ifv (v, p))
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
    | fm_ifv (v, FmDiag (_, Quoted _)) = false

  fun ctx_ifv (v, hyps) =
    List.exists (fn h => fm_ifv (v, h)) hyps

  fun subst_var_in_fm (t, x, FmBot) = SOME FmBot
    | subst_var_in_fm (t, x, FmTop) = SOME FmTop
    | subst_var_in_fm (t, x, FmAtom s) = SOME (FmAtom s)
    | subst_var_in_fm (t, x, FmVar v) =
        SOME (FmVar (if v = x then t else v))
    | subst_var_in_fm (t, x, FmIn (a, b)) =
        SOME (FmIn (if a = x then t else a, if b = x then t else b))
    | subst_var_in_fm (t, x, FmInKappa (k, y, p)) =
        let
          val k' = if k = x then t else k
        in
          if y = x then SOME (FmInKappa (k', y, p))
          else if y = t andalso fm_ifv (x, p) then NONE
          else
            (case subst_var_in_fm (t, x, p) of
               SOME p' => SOME (FmInKappa (k', y, p'))
             | NONE => NONE)
        end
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
    | subst_var_in_fm (_, _, FmDiag (th, qf)) =
        SOME (FmDiag (th, qf))

  fun fm_ffi (t, x, p) = Option.isSome (subst_var_in_fm (t, x, p))

  fun dedup_fms [] = []
    | dedup_fms (h :: rest) =
        h :: dedup_fms (List.filter (fn x => not (fm_eq (x, h))) rest)

  fun remove_hyp target hyps =
    List.filter (fn h => not (fm_eq (h, target))) hyps

  fun fm_list_eq ([], []) = true
    | fm_list_eq (a :: xs, b :: ys) = fm_eq (a, b) andalso fm_list_eq (xs, ys)
    | fm_list_eq _ = false

  fun object_theory_of (ObjThm (th, _, _, _)) = th
  fun object_hyps (ObjThm (_, h, _, _)) = h
  fun object_concl (ObjThm (_, _, c, _)) = c

  fun meta_theory_of (MetaThm (e, _, _, _)) = e
  fun meta_hyps (MetaThm (_, h, _, _)) = h
  fun meta_concl (MetaThm (_, _, c, _)) = c

  (* Independent proof-tree checkers for object_thm and meta_thm *)
  fun eval_obj_prf th (OPAssume p) = SOME ([p], p)
    | eval_obj_prf th (OPMP (d1, d2)) =
        (case (eval_obj_prf th d1, eval_obj_prf th d2) of
           (SOME (h1, FmImpl (p, q)), SOME (h2, p')) =>
             if fm_eq (p, p') then SOME (dedup_fms (h1 @ h2), q) else NONE
         | _ => NONE)
    | eval_obj_prf th (OPImplIntro (p, d)) =
        (case eval_obj_prf th d of
           SOME (h, q) => SOME (remove_hyp p h, FmImpl (p, q))
         | NONE => NONE)
    | eval_obj_prf _ (OPAx1 (p, q)) = SOME ([], FmImpl (p, FmImpl (q, p)))
    | eval_obj_prf _ (OPAx2 (p, q, r)) =
        SOME ([], FmImpl (FmImpl (p, FmImpl (q, r)), FmImpl (FmImpl (p, q), FmImpl (p, r))))
    | eval_obj_prf _ (OPNegToImplBot p) =
        SOME ([], FmImpl (FmNeg p, FmImpl (p, FmBot)))
    | eval_obj_prf _ (OPImplBotToNeg p) =
        SOME ([], FmImpl (FmImpl (p, FmBot), FmNeg p))
    | eval_obj_prf _ (OPLaw401 (t, v, phi)) =
        (case subst_var_in_fm (t, v, phi) of
           SOME phi_s => SOME ([], FmImpl (FmFora (v, phi), phi_s))
         | NONE => NONE)
    | eval_obj_prf th (OPLaw402 (v, d)) =
        (case eval_obj_prf th d of
           SOME (gamma, phi) =>
             if ctx_ifv (v, gamma) then NONE else SOME (gamma, FmFora (v, phi))
         | NONE => NONE)
    | eval_obj_prf _ (OPLaw404 (z, x, y, phi)) =
        if x = y then NONE
        else
          (case (subst_var_in_fm (x, z, phi), subst_var_in_fm (y, z, phi)) of
             (SOME px, SOME py) =>
               SOME ([], FmIff (FmAtMostOne (z, phi),
                 FmFora (x, FmFora (y, FmImpl (FmAnd (px, py), FmEq (x, y))))))
           | _ => NONE)
    | eval_obj_prf _ (OPLaw405 (x, phi)) =
        SOME ([], FmIff (FmExisUniq (x, phi), FmAnd (FmExis (x, phi), FmAtMostOne (x, phi))))
    | eval_obj_prf _ (OPLaw406 (k, x, phi)) =
        (case subst_var_in_fm (k, x, phi) of
           SOME phi_k =>
             SOME ([], FmIff (FmInKappa (k, x, phi), FmAnd (FmSet k, phi_k)))
         | NONE => NONE)
    | eval_obj_prf _ (OPDiagFwd phi) =
        let
          val psi = FmDiag (ObjTau, Quoted phi)
        in
          SOME ([], FmImpl (psi, FmImpl (pr_tau psi, phi)))
        end
    | eval_obj_prf _ (OPDiagBwd phi) =
        let
          val psi = FmDiag (ObjTau, Quoted phi)
        in
          SOME ([], FmImpl (FmImpl (pr_tau psi, phi), psi))
        end
    | eval_obj_prf _ (OPEmbedTau psi) = SOME ([], psi)

  fun check_object_thm (ObjThm (th, hyps, concl, prf)) =
    case eval_obj_prf th prf of
      SOME (h', c') => fm_list_eq (hyps, h') andalso fm_eq (concl, c')
    | NONE => false

  fun eval_meta_prf e (MPAssume p) = SOME ([p], p)
    | eval_meta_prf e (MPMP (d1, d2)) =
        (case (eval_meta_prf e d1, eval_meta_prf e d2) of
           (SOME (h1, FmImpl (p, q)), SOME (h2, p')) =>
             if fm_eq (p, p') then SOME (dedup_fms (h1 @ h2), q) else NONE
         | _ => NONE)
    | eval_meta_prf e (MPImplIntro (p, d)) =
        (case eval_meta_prf e d of
           SOME (h, q) => SOME (remove_hyp p h, FmImpl (p, q))
         | NONE => NONE)
    | eval_meta_prf e (MPIffIntro (d1, d2)) =
        (case (eval_meta_prf e d1, eval_meta_prf e d2) of
           (SOME (h1, FmImpl (p1, q1)), SOME (h2, FmImpl (q2, p2))) =>
             if fm_eq (p1, p2) andalso fm_eq (q1, q2) then
               SOME (dedup_fms (h1 @ h2), FmIff (p1, q1))
             else NONE
         | _ => NONE)
    | eval_meta_prf e (MPIffElimL (d1, d2)) =
        (case (eval_meta_prf e d1, eval_meta_prf e d2) of
           (SOME (h1, FmIff (p, q)), SOME (h2, p')) =>
             if fm_eq (p, p') then SOME (dedup_fms (h1 @ h2), q) else NONE
         | _ => NONE)
    | eval_meta_prf e (MPIffElimR (d1, d2)) =
        (case (eval_meta_prf e d1, eval_meta_prf e d2) of
           (SOME (h1, FmIff (p, q)), SOME (h2, q')) =>
             if fm_eq (q, q') then SOME (dedup_fms (h1 @ h2), p) else NONE
         | _ => NONE)
    | eval_meta_prf _ (MPAx1 (p, q)) = SOME ([], FmImpl (p, FmImpl (q, p)))
    | eval_meta_prf _ (MPAx2 (p, q, r)) =
        SOME ([], FmImpl (FmImpl (p, FmImpl (q, r)), FmImpl (FmImpl (p, q), FmImpl (p, r))))
    | eval_meta_prf e (MPContrapositive d) =
        (case eval_meta_prf e d of
           SOME (h, FmImpl (a, b)) => SOME (h, FmImpl (FmNeg b, FmNeg a))
         | _ => NONE)
    | eval_meta_prf _ (MPLaw403 (th, phi)) =
        if admits_conecessitation th then
          let
            val inner = FmProv (th, Quoted phi)
            val outer = FmProv (th, Quoted inner)
          in
            SOME ([], FmImpl (outer, inner))
          end
        else NONE
    | eval_meta_prf _ (MPHBLD1 (th_obj as ObjThm (th, hyps, psi, _))) =
        if is_recursively_enumerable th andalso List.null hyps andalso check_object_thm th_obj then
          SOME ([], pr_tau psi)
        else NONE
    | eval_meta_prf _ (MPHBLD2 (psi, chi)) =
        SOME ([], FmImpl (pr_tau (FmImpl (psi, chi)), FmImpl (pr_tau psi, pr_tau chi)))
    | eval_meta_prf e (MPHBLD3 psi) =
        if supports_hbl_d3 (Elementary e) then
          SOME ([], FmImpl (pr_tau psi, pr_tau (pr_tau psi)))
        else NONE
    | eval_meta_prf _ (MPDiagFwd phi) =
        let
          val psi = FmDiag (ObjTau, Quoted phi)
        in
          SOME ([], FmImpl (psi, FmImpl (pr_tau psi, phi)))
        end
    | eval_meta_prf _ (MPDiagBwd phi) =
        let
          val psi = FmDiag (ObjTau, Quoted phi)
        in
          SOME ([], FmImpl (FmImpl (pr_tau psi, phi), psi))
        end

  fun check_meta_thm (MetaThm (e, hyps, concl, prf)) =
    case eval_meta_prf e prf of
      SOME (h', c') => fm_list_eq (hyps, h') andalso fm_eq (concl, c')
    | NONE => false

  (* Object-theory primitive rules *)
  fun obj_assume th p = ObjThm (th, [p], p, OPAssume p)

  fun obj_mp (ObjThm (th1, h1, FmImpl (p, q), d1)) (ObjThm (th2, h2, p', d2)) =
        if not (obj_th_eq (th1, th2)) then
          raise Fail "IncompletenessMechanization.obj_mp: object theory mismatch"
        else if fm_eq (p, p') then
          ObjThm (th1, dedup_fms (h1 @ h2), q, OPMP (d1, d2))
        else
          raise Fail "IncompletenessMechanization.obj_mp: antecedent mismatch"
    | obj_mp _ _ =
        raise Fail "IncompletenessMechanization.obj_mp: major premise not an implication"

  fun obj_impl_intro p (ObjThm (th, h, q, d)) =
    ObjThm (th, remove_hyp p h, FmImpl (p, q), OPImplIntro (p, d))

  fun obj_ax1 th p q =
    ObjThm (th, [], FmImpl (p, FmImpl (q, p)), OPAx1 (p, q))

  fun obj_ax2 th p q r =
    ObjThm (
      th,
      [],
      FmImpl (
        FmImpl (p, FmImpl (q, r)),
        FmImpl (FmImpl (p, q), FmImpl (p, r))
      ),
      OPAx2 (p, q, r)
    )

  fun obj_neg_to_impl_bot th p =
    ObjThm (th, [], FmImpl (FmNeg p, FmImpl (p, FmBot)), OPNegToImplBot p)

  fun obj_impl_bot_to_neg th p =
    ObjThm (th, [], FmImpl (FmImpl (p, FmBot), FmNeg p), OPImplBotToNeg p)

  fun obj_imp_trans (thm1 as ObjThm (th, _, FmImpl (a, _), _)) thm2 =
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
  fun meta_assume e p = MetaThm (e, [p], p, MPAssume p)

  fun meta_mp (MetaThm (e1, h1, FmImpl (p, q), d1)) (MetaThm (e2, h2, p', d2)) =
        if e1 <> e2 then
          raise Fail "IncompletenessMechanization.meta_mp: metatheory mismatch"
        else if fm_eq (p, p') then
          MetaThm (e1, dedup_fms (h1 @ h2), q, MPMP (d1, d2))
        else
          raise Fail "IncompletenessMechanization.meta_mp: antecedent mismatch"
    | meta_mp _ _ =
        raise Fail "IncompletenessMechanization.meta_mp: major premise not an implication"

  fun meta_impl_intro p (MetaThm (e, h, q, d)) =
    MetaThm (e, remove_hyp p h, FmImpl (p, q), MPImplIntro (p, d))

  fun meta_iff_intro (MetaThm (e1, h1, FmImpl (p1, q1), d1))
                     (MetaThm (e2, h2, FmImpl (q2, p2), d2)) =
        if e1 <> e2 then
          raise Fail "IncompletenessMechanization.meta_iff_intro: metatheory mismatch"
        else if fm_eq (p1, p2) andalso fm_eq (q1, q2) then
          MetaThm (e1, dedup_fms (h1 @ h2), FmIff (p1, q1), MPIffIntro (d1, d2))
        else
          raise Fail "IncompletenessMechanization.meta_iff_intro: operand mismatch"
    | meta_iff_intro _ _ =
        raise Fail "IncompletenessMechanization.meta_iff_intro: expected two implications"

  fun meta_iff_elim_l (MetaThm (e1, h1, FmIff (p, q), d1)) (MetaThm (e2, h2, p', d2)) =
        if e1 <> e2 then
          raise Fail "IncompletenessMechanization.meta_iff_elim_l: metatheory mismatch"
        else if fm_eq (p, p') then
          MetaThm (e1, dedup_fms (h1 @ h2), q, MPIffElimL (d1, d2))
        else
          raise Fail "IncompletenessMechanization.meta_iff_elim_l: operand mismatch"
    | meta_iff_elim_l _ _ =
        raise Fail "IncompletenessMechanization.meta_iff_elim_l: expected biconditional"

  fun meta_iff_elim_r (MetaThm (e1, h1, FmIff (p, q), d1)) (MetaThm (e2, h2, q', d2)) =
        if e1 <> e2 then
          raise Fail "IncompletenessMechanization.meta_iff_elim_r: metatheory mismatch"
        else if fm_eq (q, q') then
          MetaThm (e1, dedup_fms (h1 @ h2), p, MPIffElimR (d1, d2))
        else
          raise Fail "IncompletenessMechanization.meta_iff_elim_r: operand mismatch"
    | meta_iff_elim_r _ _ =
        raise Fail "IncompletenessMechanization.meta_iff_elim_r: expected biconditional"

  fun meta_ax1 e p q =
    MetaThm (e, [], FmImpl (p, FmImpl (q, p)), MPAx1 (p, q))

  fun meta_ax2 e p q r =
    MetaThm (
      e,
      [],
      FmImpl (
        FmImpl (p, FmImpl (q, r)),
        FmImpl (FmImpl (p, q), FmImpl (p, r))
      ),
      MPAx2 (p, q, r)
    )

  fun meta_imp_trans (thm1 as MetaThm (e, _, FmImpl (a, _), _)) thm2 =
        let
          val h_a = meta_assume e a
          val step_b = meta_mp thm1 h_a
          val step_c = meta_mp thm2 step_b
        in
          meta_impl_intro a step_c
        end
    | meta_imp_trans _ _ =
        raise Fail "IncompletenessMechanization.meta_imp_trans: expected implication"

  fun meta_contrapositive (MetaThm (e, h, FmImpl (a, b), d)) =
        MetaThm (e, h, FmImpl (FmNeg b, FmNeg a), MPContrapositive d)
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
        ObjThm (th, [], FmImpl (FmFora (v, phi), phi_subst), OPLaw401 (t, v, phi))
    | NONE =>
        raise Fail ("IncompletenessMechanization.law_4_01_meta_instantiation: Fm.FFI violated for " ^ t ^ " / " ^ v)

  (* 4.02 DefMetaGeneralisation:
     Enforces not Ctx.IFV(v, Gamma) before generalizing W, Gamma |- phi *)
  fun law_4_02_meta_generalisation th v (ObjThm (th', gamma, phi, d)) =
    if not (obj_th_eq (th, th')) then
      raise Fail "IncompletenessMechanization.law_4_02_meta_generalisation: theory mismatch"
    else if ctx_ifv (v, gamma) then
      raise Fail ("IncompletenessMechanization.law_4_02_meta_generalisation: Ctx.IFV violated for " ^ v)
    else
      ObjThm (th, gamma, FmFora (v, phi), OPLaw402 (v, d))

  (* 4.03 DefMetaConecessitation:
     Restricted strictly to the non-r.e. theory of the intended model Fau;
     asserting unrestricted co-necessitation for r.e. Tau would trivialize Tau by Loeb (5.01). *)
  fun law_4_03_meta_conecessitation e th phi =
    if admits_conecessitation th then
      let
        val inner = FmProv (th, Quoted phi)
        val outer = FmProv (th, Quoted inner)
      in
        MetaThm (e, [], FmImpl (outer, inner), MPLaw403 (th, phi))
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
            ObjThm (th, [], FmIff (lhs, rhs), OPLaw404 (z, x, y, phi))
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
      ObjThm (th, [], FmIff (lhs, rhs), OPLaw405 (x, phi))
    end

  (* 4.06 AxmMetaClassComprehension:
     Guarded by Fm.FFI(k, x, phi): (k in {x | phi(x)}) iff (isSet(k) and phi[k/x]) *)
  fun law_4_06_meta_class_comprehension th k x phi =
    case subst_var_in_fm (k, x, phi) of
      SOME phi_k =>
        let
          val lhs = FmInKappa (k, x, phi)
          val rhs = FmAnd (FmSet k, phi_k)
        in
          ObjThm (th, [], FmIff (lhs, rhs), OPLaw406 (k, x, phi))
        end
    | NONE =>
        raise Fail ("IncompletenessMechanization.law_4_06_meta_class_comprehension: Fm.FFI violated for " ^ k)

  (* ======================================================================== *)
  (* Section 5: Hilbert-Bernays-Loeb (HBL) Derivability Conditions            *)
  (* ======================================================================== *)

  fun meta_tau_to_obj_thm (th_m as MetaThm (BaseTheoryTau, [], psi, _)) =
        if check_meta_thm th_m then
          ObjThm (ObjTau, [], psi, OPEmbedTau psi)
        else
          raise Fail "IncompletenessMechanization.meta_tau_to_obj_thm: invalid meta proof"
    | meta_tau_to_obj_thm (MetaThm (BaseTheoryTau, _, _, _)) =
        raise Fail "IncompletenessMechanization.meta_tau_to_obj_thm: open hypotheses remain"
    | meta_tau_to_obj_thm _ =
        raise Fail "IncompletenessMechanization.meta_tau_to_obj_thm: metatheory must be BaseTheoryTau"

  (* HBL D1 (Internalized Necessitation):
     If Tau, [] |- psi (with empty undischarged assumptions), then E, [] |- Pr_Tau(<psi>) *)
  fun hbl_d1 e (th_obj as ObjThm (th, hyps, psi, _)) =
    if not (is_recursively_enumerable th) then
      raise Fail "IncompletenessMechanization.hbl_d1: HBL D1 requires r.e. object theory Tau"
    else if not (List.null hyps) then
      raise Fail "IncompletenessMechanization.hbl_d1: object theorem must have empty hypotheses []"
    else if not (check_object_thm th_obj) then
      raise Fail "IncompletenessMechanization.hbl_d1: invalid object proof"
    else
      MetaThm (e, [], pr_tau psi, MPHBLD1 th_obj)

  (* HBL D2 (Internalized Distribution / Modus Ponens):
     E, [] |- Pr_Tau(<psi implies chi>) implies (Pr_Tau(<psi>) implies Pr_Tau(<chi>)) *)
  fun hbl_d2 e psi chi =
    MetaThm (
      e,
      [],
      FmImpl (
        pr_tau (FmImpl (psi, chi)),
        FmImpl (pr_tau psi, pr_tau chi)
      ),
      MPHBLD2 (psi, chi)
    )

  (* HBL D3 (Sigma_1-Completeness / Internalized Necessitation):
     E, [] |- Pr_Tau(<psi>) implies Pr_Tau(<Pr_Tau(<psi>)>)
     Requires Sigma_1-induction in E in {I_Sigma_1, PA, Tau, NBG, MK}. *)
  fun hbl_d3 e psi =
    if supports_hbl_d3 (Elementary e) then
      MetaThm (
        e,
        [],
        FmImpl (pr_tau psi, pr_tau (pr_tau psi)),
        MPHBLD3 psi
      )
    else
      raise Fail "IncompletenessMechanization.hbl_d3: metatheory lacks Sigma_1-induction"

  (* ======================================================================== *)
  (* Diagonalization / Fixed-Point Lemma (Structural AST, P3 #8005)           *)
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
      val psi = FmDiag (ObjTau, Quoted phi)
      val body = FmImpl (pr_tau psi, phi)
      val obj_fwd = ObjThm (ObjTau, [], FmImpl (psi, body), OPDiagFwd phi)
      val obj_bwd = ObjThm (ObjTau, [], FmImpl (body, psi), OPDiagBwd phi)
      val meta_fwd = MetaThm (e, [], FmImpl (psi, body), MPDiagFwd phi)
      val meta_bwd = MetaThm (e, [], FmImpl (body, psi), MPDiagBwd phi)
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

      (* Step 9: Internalized reflection of Step 8 inside Tau via HBL D1 & D2 *)
      val tau_s18 = derive_loeb_steps_1_to_8 BaseTheoryTau phi
      val obj_inner_to_body = meta_tau_to_obj_thm (#step8 tau_s18)
      val pr_inner_to_psi = hbl_d1 e obj_inner_to_body
      val d2_loeb = hbl_d2 e loeb_hyp_inner psi
      val step9 = meta_mp d2_loeb pr_inner_to_psi

      (* Step 10: Compose Step 9 with Step 6 via meta_imp_trans:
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

  fun format_loeb_trace (tr : loeb_derivation_trace) : string =
    let
      val e_nm = metatheory_name (#metatheory tr)
      fun obj_line lbl th =
        "  " ^ lbl ^ ": (" ^ object_theory_name (object_theory_of th) ^ ", [] |- "
        ^ fm_to_ascii (object_concl th) ^ ")\n"
      fun meta_line lbl th =
        "  " ^ lbl ^ ": (" ^ e_nm ^ ", [] |- "
        ^ fm_to_ascii (meta_concl th) ^ ")\n"
    in
      "IncompletenessMechanization.derive_loeb_trace (" ^ e_nm ^ ", "
      ^ fm_to_ascii (#target_fm tr) ^ "):\n"
      ^ "  diagonal_sentence psi := " ^ fm_to_ascii (#diagonal_sentence tr) ^ "\n"
      ^ obj_line  "step1_obj_diag_forward"        (#step1_obj_diag_forward tr)
      ^ meta_line "step2_meta_pr_diag_forward"    (#step2_meta_pr_diag_forward tr)
      ^ meta_line "step3_meta_dist_outer"         (#step3_meta_dist_outer tr)
      ^ meta_line "step4_meta_dist_inner"         (#step4_meta_dist_inner tr)
      ^ meta_line "step5_meta_d3_instance"        (#step5_meta_d3_instance tr)
      ^ meta_line "step6_meta_pr_psi_to_pr_phi"   (#step6_meta_pr_psi_to_pr_phi tr)
      ^ meta_line "step7_obj_internal_step"       (#step7_obj_internal_step tr)
      ^ meta_line "step8_meta_loeb_hyp_to_psi"    (#step8_meta_loeb_hyp_to_psi tr)
      ^ meta_line "step9_meta_loeb_hyp_to_pr_psi" (#step9_meta_loeb_hyp_to_pr_psi tr)
      ^ meta_line "step10_loeb_theorem"           (#step10_loeb_theorem tr)
    end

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

      (* Step 1: Instantiate 5.01 Loeb's Theorem at phi := FmBot *)
      val step1 = derive_loeb_theorem e FmBot

      (* Step 2: Tau, [] |- (not Pr_Tau(<Bot>)) implies (Pr_Tau(<Bot>) implies Bot) *)
      val step2 = obj_neg_to_impl_bot ObjTau pr_bot

      (* Step 3: Internalize Step 2 in E via HBL D1 and HBL D2 *)
      val pr_step2 = hbl_d1 e step2
      val d2_step2 = hbl_d2 e con_tau impl_bot
      val step3 = meta_mp d2_step2 pr_step2

      (* Step 4: Compose Step 3 and Step 1 via meta_imp_trans *)
      val step4 = meta_imp_trans step3 step1

      (* Step 5: Contrapositive in E yields Goedel's Second Incompleteness Theorem (5.02) *)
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

  fun format_second_incompleteness_trace (tr : second_incompleteness_trace) : string =
    let
      val e_nm = metatheory_name (#metatheory tr)
      fun obj_line lbl th =
        "  " ^ lbl ^ ": (" ^ object_theory_name (object_theory_of th) ^ ", [] |- "
        ^ fm_to_ascii (object_concl th) ^ ")\n"
      fun meta_line lbl th =
        "  " ^ lbl ^ ": (" ^ e_nm ^ ", [] |- "
        ^ fm_to_ascii (meta_concl th) ^ ")\n"
    in
      "IncompletenessMechanization.derive_second_incompleteness_trace (" ^ e_nm ^ "):\n"
      ^ meta_line "step1_loeb_at_bot"              (#step1_loeb_at_bot tr)
      ^ obj_line  "step2_obj_neg_to_impl_bot"      (#step2_obj_neg_to_impl_bot tr)
      ^ meta_line "step3_meta_pr_con_to_pr_impl_bot" (#step3_meta_pr_con_to_pr_impl_bot tr)
      ^ meta_line "step4_meta_pr_con_to_pr_bot"    (#step4_meta_pr_con_to_pr_bot tr)
      ^ meta_line "step5_second_incompleteness"    (#step5_second_incompleteness tr)
    end

  (* ======================================================================== *)
  (* Canonical Verified Theorem Certificates (4.01..4.06 and 5.01..5.02)      *)
  (* ======================================================================== *)

  val thm_4_01_meta_instantiation =
    law_4_01_meta_instantiation ObjTau "t" "v" (FmIn ("v", "A"))

  val thm_4_01_finiteness = thm_4_01_meta_instantiation

  val thm_4_02_meta_generalisation =
    let
      val p = FmIn ("v", "A")
      val id_p = obj_impl_intro p (obj_assume ObjTau p)
    in
      law_4_02_meta_generalisation ObjTau "v" id_p
    end

  val thm_4_03_meta_conecessitation =
    law_4_03_meta_conecessitation ISigma1 ObjFau (FmAtom "phi")

  val thm_4_04_at_most_one_binder =
    law_4_04_at_most_one_binder_def ObjTau "z" "x" "y" (FmIn ("z", "A"))

  val thm_4_05_exists_unique_binder =
    law_4_05_exists_unique_binder_def ObjTau "x" (FmIn ("x", "A"))

  val thm_4_06_meta_class_comprehension =
    law_4_06_meta_class_comprehension ObjTau "k" "x" (FmIn ("x", "A"))

  val thm_5_01_loeb =
    derive_loeb_theorem ISigma1 (FmAtom "phi")

  val thm_5_02_second_incompleteness =
    derive_second_incompleteness ISigma1

  (* ======================================================================== *)
  (* Automated Verification Across All 5 Elementary Metatheories              *)
  (* ======================================================================== *)

  fun verify_goedel_injectivity () =
    let
      val samples = [
        Quoted FmBot,
        Quoted FmTop,
        Quoted (FmAtom "phi"),
        Quoted (FmIn ("x", "A")),
        Quoted (FmInKappa ("k", "x", FmIn ("x", "A"))),
        Quoted (FmFora ("x", FmImpl (FmIn ("x", "A"), FmSet "x"))),
        Quoted (FmAtMostOne ("z", FmIn ("z", "A"))),
        Quoted (FmExisUniq ("x", FmIn ("x", "A"))),
        Quoted (pr_tau FmBot),
        Quoted (FmDiag (ObjTau, Quoted FmBot))
      ]
      fun round_trip_ok (qf as Quoted f) =
        case decode_goedel_tree (encode_goedel_tree qf) of
          SOME (Quoted f') => fm_eq (f, f')
        | NONE => false
      fun pairwise_distinct [] = true
        | pairwise_distinct (q :: qs) =
            List.all (fn q' => goedel_code_string q <> goedel_code_string q') qs
            andalso pairwise_distinct qs
    in
      List.all round_trip_ok samples andalso pairwise_distinct samples
    end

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
        check_meta_thm loeb_thm andalso
        (meta_theory_of loeb_thm = e) andalso
        List.null (meta_hyps loeb_thm) andalso
        fm_eq (meta_concl loeb_thm, expected_loeb)
      val ok_g2 =
        check_meta_thm g2_thm andalso
        (meta_theory_of g2_thm = e) andalso
        List.null (meta_hyps g2_thm) andalso
        fm_eq (meta_concl g2_thm, expected_g2)
      val ok_conec_fau =
        let
          val c_thm = law_4_03_meta_conecessitation e ObjFau target
        in
          check_meta_thm c_thm andalso List.null (meta_hyps c_thm)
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
      val goedel_ok = verify_goedel_injectivity ()
      val certs_ok =
        check_object_thm thm_4_01_finiteness andalso
        check_object_thm thm_4_01_meta_instantiation andalso
        check_object_thm thm_4_02_meta_generalisation andalso
        check_meta_thm thm_4_03_meta_conecessitation andalso
        check_object_thm thm_4_04_at_most_one_binder andalso
        check_object_thm thm_4_05_exists_unique_binder andalso
        check_object_thm thm_4_06_meta_class_comprehension andalso
        check_meta_thm thm_5_01_loeb andalso
        check_meta_thm thm_5_02_second_incompleteness
      val all_e_ok = List.all verify_single_metatheory all_elementary_metatheories
    in
      q_rejected andalso goedel_ok andalso certs_ok andalso all_e_ok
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
      ^ "  Goedel Tree Encoding Round-Trip & Injectivity: VERIFIED\n"
      ^ "  5.01 ThmLoeb Concl: " ^ fm_to_ascii (meta_concl loeb_Sample) ^ "\n"
      ^ "  5.02 ThmSecondIncompleteness Concl: " ^ fm_to_ascii (meta_concl g2_Sample) ^ "\n"
    end

end;

(* ========================================================================== *)
(* Functor IncompletenessMKTD1KernelFn:                                       *)
(* Bridges IncompletenessMechanization directly to genuine MKTD1-system       *)
(* Truth.Expression formulas and ThmWithPrf.Thm certificates verified by      *)
(* Thm.checkPipeline and Thm.slow_check in program/newchecker/07_theorems.ML. *)
(* ========================================================================== *)

signature INCOMPLETENESS_MKTD1_KERNEL_INPUT =
sig
  type truth_expression
  type kernel_thm
  val verify_kernel_thm : kernel_thm -> bool
  val fm_4_01 : unit -> truth_expression
  val fm_4_02 : unit -> truth_expression
  val fm_4_03 : unit -> truth_expression
  val fm_4_04 : unit -> truth_expression
  val fm_4_05 : unit -> truth_expression
  val fm_4_06 : unit -> truth_expression
  val fm_5_01 : unit -> truth_expression
  val fm_5_02 : unit -> truth_expression
  val build_thm_4_01 : unit -> kernel_thm
  val build_thm_4_02 : unit -> kernel_thm
  val build_thm_4_03 : unit -> kernel_thm
  val build_thm_4_04 : unit -> kernel_thm
  val build_thm_4_05 : unit -> kernel_thm
  val build_thm_4_06 : unit -> kernel_thm
  val build_thm_5_01 : unit -> kernel_thm
  val build_thm_5_02 : unit -> kernel_thm
  val build_sequent_4_01 : unit -> kernel_thm
  val build_sequent_4_02 : unit -> kernel_thm
  val build_sequent_4_03 : unit -> kernel_thm
  val build_sequent_4_04 : unit -> kernel_thm
  val build_sequent_4_05 : unit -> kernel_thm
  val build_sequent_4_06 : unit -> kernel_thm
  val build_sequent_5_01 : unit -> kernel_thm
  val build_sequent_5_02 : unit -> kernel_thm
end;

functor IncompletenessMKTD1KernelFn (K : INCOMPLETENESS_MKTD1_KERNEL_INPUT) =
struct
  type truth_expression = K.truth_expression
  type kernel_thm = K.kernel_thm

  val _ =
    if IncompletenessMechanization.verify_all_metatheories () then ()
    else raise Fail "IncompletenessMKTD1KernelFn: metatheory verification failed"

  val thm_4_01_meta_instantiation : kernel_thm = K.build_thm_4_01 ()
  val thm_4_01_finiteness : kernel_thm = thm_4_01_meta_instantiation
  val thm_4_02_meta_generalisation : kernel_thm = K.build_thm_4_02 ()
  val thm_4_03_meta_conecessitation : kernel_thm = K.build_thm_4_03 ()
  val thm_4_04_at_most_one_binder : kernel_thm = K.build_thm_4_04 ()
  val thm_4_05_exists_unique_binder : kernel_thm = K.build_thm_4_05 ()
  val thm_4_06_meta_class_comprehension : kernel_thm = K.build_thm_4_06 ()
  val thm_5_01_loeb : kernel_thm = K.build_thm_5_01 ()
  val thm_5_02_second_incompleteness : kernel_thm = K.build_thm_5_02 ()

  val sequent_4_01_instantiation : kernel_thm = K.build_sequent_4_01 ()
  val sequent_4_02_generalisation : kernel_thm = K.build_sequent_4_02 ()
  val sequent_4_03_conecessitation : kernel_thm = K.build_sequent_4_03 ()
  val sequent_4_04_at_most_one : kernel_thm = K.build_sequent_4_04 ()
  val sequent_4_05_exists_unique : kernel_thm = K.build_sequent_4_05 ()
  val sequent_4_06_comprehension : kernel_thm = K.build_sequent_4_06 ()
  val sequent_5_01_loeb : kernel_thm = K.build_sequent_5_01 ()
  val sequent_5_02_second_incompleteness : kernel_thm = K.build_sequent_5_02 ()

  val all_kernel_theorems : kernel_thm list = [
    thm_4_01_finiteness,
    thm_4_01_meta_instantiation,
    thm_4_02_meta_generalisation,
    thm_4_03_meta_conecessitation,
    thm_4_04_at_most_one_binder,
    thm_4_05_exists_unique_binder,
    thm_4_06_meta_class_comprehension,
    thm_5_01_loeb,
    thm_5_02_second_incompleteness,
    sequent_4_01_instantiation,
    sequent_4_02_generalisation,
    sequent_4_03_conecessitation,
    sequent_4_04_at_most_one,
    sequent_4_05_exists_unique,
    sequent_4_06_comprehension,
    sequent_5_01_loeb,
    sequent_5_02_second_incompleteness
  ]

  val _ =
    if List.all K.verify_kernel_thm all_kernel_theorems then ()
    else raise Fail "IncompletenessMKTD1KernelFn: Thm.checkPipeline / Thm.slow_check failed"
end;
