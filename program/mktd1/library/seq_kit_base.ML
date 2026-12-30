(**
  program/mktd1/library/seq_kit_base.ML

  SeqKitBase: the part of SeqKit (mktd1/library/seq_kit.ML) that uses only the pedestal rules, the
  helpers of mktd1/main/09_entries.ML and DefGen.  [WHY] Early library proofs (mktd1/library/union_from_tarski.ML)
  use the same helpers; SeqKit opens it, so SeqKit.f keeps working for every f defined here.
  Conventions: see mktd1/library/seq_kit.ML.
**)
use "mktd1/library/def_generators.ML";
local
  open GlobVar
  open ThmWithPrf
in
structure SeqKitBase =
struct
  exception SeqKitError of string
  fun err s = raise SeqKitError s

  (* ---------------- proof aliases ---------------- *)
  (* [WHY] Each derived rule below is a proof alias (Thm.alias, PAlias_prf),
     so a derivation page shows one use as one step citing its premises, and the alias page shows
     its body once.  alias_notes: the name and the rule of each alias, read by the site generator. *)
  val alias_notes : (string * string) list ref = ref []
  fun alias_rule (nm : string) (note : string) : (Thm list -> Thm) -> Thm list -> Thm =
    (alias_notes := (nm, note) :: !alias_notes; fn rule => fn ths => Thm.alias nm rule ths)
  (* the aliases of 08_tactics.ML, 09_entries.ML and def_generators.ML, which are loaded before this file *)
  val _ = alias_notes := [("iff_forward", "gl |- A <-> B  ==>  gl |- A --> B"), ("iff_backward", "gl |- A <-> B  ==>  gl |- B --> A"),
                          ("iff_intro", "gl |- A --> B,  gl |- B --> A  ==>  gl |- A <-> B"),
                          ("class_comprehension", "|- forall (phi : Fm) x. x in {x | phi} <-> (x set) /\\ phi")]
  fun bad nm = err ("alias " ^ nm ^ ": wrong number of premises")

  (* ---------------- toolkit ---------------- *)
  fun lo c = EInject (HLO (VClass c))
  fun cx gl = Ctx_EQuote (XCtx_of_formulas gl)
  fun gl_of th =
    case Thm.Stmt_Expression th of
        EInject (HA (ApStmt (_, EInject (HX (XCtx l)), _))) => List.map Fm_Unquote l
      | _ => err "gl_of"
  val concl = DefGen.concl

  fun is_suffix (l, g) =
    let val n = length g - length l in n >= 0 andalso List.drop (g, n) = l end
  (* th : l |- p with l a suffix of gl  ==>  gl |- p *)
  fun lift gl th =
    let val l = gl_of th in
      if l = gl then th
      else if is_suffix (l, gl) then Weak (cx (List.take (gl, length gl - length l))) th
      else err "lift: context is not a suffix"
    end
  (* gl |- h  for a member h of gl *)
  val hyp_alias = alias_rule "hypothesis" "gl |- A   (A a member of gl)"
  fun hyp gl h =
    let
      fun split (_, []) = err "hyp: formula not in context"
        | split (pre, x :: post) = if x = h then (rev pre, post) else split (x :: pre, post)
      val (pre, post) = split ([], gl)
      fun found () =
        let val t0 = Ident Fau h
            val t1 = if null post then t0 else InCtx (cx post) t0
        in if null pre then t1 else Weak (cx pre) t1 end
    in
      if null pre andalso null post then found () else hyp_alias (fn _ => found ()) []
    end

  fun dest_or f = case f of EInject (HP (TpDisj [a, b])) => (a, b) | _ => err "dest_or"
  fun dest_and f = case f of EInject (HP (TpConj [a, b])) => (a, b) | _ => err "dest_and"
  fun dest_iff f = case f of EInject (HP (TpIff (a, b))) => (a, b) | _ => err "dest_iff"
  fun dest_neg f = case f of EInject (HP (TpNeg a)) => a | _ => err "dest_neg"
  fun dest_eq f = case eqParts f of SOME (a, b) => (a, b) | NONE => err "dest_eq"
  fun dest_in f = case f of EInject (HP (TpIn (a, b))) => (a, b) | _ => err "dest_in"
  fun dest_sub f = case f of EInject g => (case destHPSub g of SOME ab => ab | NONE => err "dest_sub") | _ => err "dest_sub"
  fun dest_impl f = case f of EInject (HP (TpImpl (a, b))) => (a, b) | _ => err "dest_impl"
  fun dest_fora f =
    case f of
        EInject (HP (TpFora (Fm_TyBound_id (TyBound_id (TyVariable_id (v, _), b))))) => (v, b)
      | _ => err "dest_fora"
  fun dest_ex f =
    case f of
        EInject (HP (TpExis (Fm_TyBound_id (TyBound_id (TyVariable_id (v, _), b))))) => (v, b)
      | _ => err "dest_ex"

  fun mp thAB thA = MP thA thAB
  val allE_alias = alias_rule "all_elim" "gl |- forall x1..xn. A  ==>  gl |- A[t1..tn/x1..xn]"
  fun allE th [] = th
    | allE th ts = allE_alias (fn [a] => DefGen.inst_all a ts | _ => bad "all_elim") [th]
  fun allI v th = DefGen.close_forall_direct v th
  fun impI th = ImplR th
  (* closed or outer-context iff / implication applied in the context of the argument *)
  val fwd_alias = alias_rule "fwd" "l |- A <-> B,  gl |- A  ==>  gl |- B   (l a suffix of gl)"
  fun fwd thIff thA =
    fwd_alias (fn [i, a] => mp (lift (gl_of a) (iff_elim_right_I i)) a | _ => bad "fwd") [thIff, thA]
  val bwd_alias = alias_rule "bwd" "l |- A <-> B,  gl |- B  ==>  gl |- A   (l a suffix of gl)"
  fun bwd thIff thB =
    bwd_alias (fn [i, b] => mp (lift (gl_of b) (iff_elim_left_I i)) b | _ => bad "bwd") [thIff, thB]
  val use_alias = alias_rule "use" "l |- A --> B,  gl |- A  ==>  gl |- B   (l a suffix of gl)"
  fun use thImp thA = use_alias (fn [i, a] => mp (lift (gl_of a) i) a | _ => bad "use") [thImp, thA]
  (* conjunctions and disjunctions of a list; members are counted from 1 *)
  fun conjI ths = ConjR ths
  fun andI a b = conjI [a, b]
  val conjE_alias = alias_rule "and_elim" "gl |- A1 /\\ ... /\\ An  ==>  gl |- Ak"
  fun conjE k th = conjE_alias (fn [a] => and_elim_I k a | _ => bad "and_elim") [th]
  fun andE1 th = conjE 1 th
  fun andE2 th = conjE 2 th
  (* the members before and after the one that th proves *)
  fun disjI before_A after_A th = DisjR (List.map Fm_EQuote before_A) (List.map Fm_EQuote after_A) th
  (* gl |- A for a member A of fs  ==>  gl |- \/ fs *)
  fun disjIn fs th =
    let fun split (_, []) = err "disjIn: the formula is no member of the disjunction"
          | split (pre, f :: post) = if f = concl th then (rev pre, post) else split (f :: pre, post)
        val (pre, post) = split ([], fs)
    in disjI pre post th end
  fun orI1 b th = Or1R (Fm_EQuote b) th
  fun orI2 a th = Or2R (Fm_EQuote a) th
  (* gl |- A \/ B,  A :: gl |- C,  B :: gl |- C  ==>  gl |- C *)
  val orE_alias = alias_rule "or_elim" "gl |- A \\/ B,  A :: gl |- C,  B :: gl |- C  ==>  gl |- C"
  fun orE thOr thA thB =
    orE_alias (fn [o', ta, tb] =>
                 let
                   val gl = gl_of o'
                   val (a, b) = dest_or (concl o')
                   val c = concl ta
                 in
                   mp (mp (mp (A8 (cx gl) a b c) (impI ta)) (impI tb)) o'
                 end
               | _ => bad "or_elim") [thOr, thA, thB]
  (* gl |- A1 \/ ... \/ An,  Ai :: gl |- C for each i  ==>  gl |- C;  with no cases C is Bot *)
  val disjE_alias = alias_rule "or_elim_list" "gl |- A1 \\/ ... \\/ An,  Ai :: gl |- C  ==>  gl |- C"
  fun disjE thOr cases =
    disjE_alias (fn d :: ths => mp (lift (gl_of d) (impI (DisjL ths))) d | _ => bad "or_elim_list") (thOr :: cases)
  (* gl |- exists v. phi,  phi :: gl |- C  (v not free in gl, C)  ==>  gl |- C *)
  val exE_alias = alias_rule "exists_elim" "gl |- exists v. A,  A :: gl |- C  ==>  gl |- C   (v not free in gl, C)"
  fun ex_elim thEx eigen thC =
    let val (v, phi) = dest_ex (concl thEx)
    in exE_alias (fn [e, c] => mp (impI (ExisL (Fm_EQuote phi) eigen v TClass c)) e | _ => bad "exists_elim") [thEx, thC] end
  fun exE thEx thC = ex_elim thEx (#1 (dest_ex (concl thEx))) thC
  (* fm = exists v. phi,  gl |- phi[t/v]  ==>  gl |- fm *)
  fun exI fm t th = let val (v, phi) = dest_ex fm in ExisR (Fm_EQuote phi) (lo t) v th end
  (* gl |- exists v. phi,  k (phi[w/v]) : phi[w/v] :: gl |- C  (w fresh)  ==>  gl |- C.
     [WHY] choosing the eigenvariable w avoids capture when the witness must later instantiate
     a formula whose inner binder is spelled like v. *)
  fun exE_as w thEx k =
    let
      val (v, phi) = dest_ex (concl thEx)
      val h =
        case Truth_Expression_subst (mk_tyvar_large_obj TClass w) Nat.zero v phi of
            SOME h => h
          | NONE => err "exE_as: substitution failed"
    in
      ex_elim thEx w (k h)
    end
  val botE_alias = alias_rule "bot_elim" "gl |- Bot  ==>  gl |- C"
  fun botE th c = botE_alias (fn [a] => mp (A11 (cx (gl_of a)) c) a | _ => bad "bot_elim") [th]
  (* gl |- ~A,  gl |- A  ==>  gl |- Bot *)
  val negE_alias = alias_rule "neg_elim" "gl |- ~A,  gl |- A  ==>  gl |- Bot"
  fun negE thN thA =
    negE_alias (fn [n, a] => mp (mp (A9 (cx (gl_of n)) (dest_neg (concl n))) n) a
                 | _ => bad "neg_elim") [thN, thA]
  fun negI th = NegR th
  (* A :: gl |- C,  ~A :: gl |- C  ==>  gl |- C *)
  fun cases gl a thA thNA = orE (A12 (cx gl) a) thA thNA


  val unf_alias = alias_rule "unfold" "|- D(a1..an) <-> body of the definition D at a1..an"
  fun unf cert args = unf_alias (fn [] => DefGen.unfold cert args | _ => bad "unfold") []
  val elem_alias = alias_rule "elem_iff" "|- z in K(a1..an) <-> (z set /\\ membership condition of K at a1..an)"
  fun elem cert args z = elem_alias (fn [] => DefGen.elem_iff cert args z | _ => bad "elem_iff") []
  val sub_iff_alias = alias_rule "sub_iff" "|- X c= Y <-> forall v. (v in X --> v in Y)"
  fun sub_iff X Y v =
    sub_iff_alias (fn [] => DefGen.inst_all (Thm.SubDef (DefGen.fresh_lvar ()) (DefGen.fresh_lvar ()) (v)) [X, Y]
                    | _ => bad "sub_iff") []
  (* (v in X) :: gl |- v in Y  ==>  gl |- X c= Y *)
  fun subI X Y v th = bwd (sub_iff X Y v) (allI v (impI th))
  fun subE thSub thIn =
    let
      val (X, Y) = dest_sub (concl thSub)
      val (t, _) = dest_in (concl thIn)
    in
      mp (allE (fwd (sub_iff X Y (DefGen.fresh_var ())) thSub) [t]) thIn
    end
  fun eq_iff A B = allE (Thm.EqDef (DefGen.fresh_lvar ()) (DefGen.fresh_lvar ())) [A, B]
  fun eqI thAB thBA = let val (A, B) = dest_sub (concl thAB) in bwd (eq_iff A B) (andI thAB thBA) end
  fun eq_sub1 thEq = let val (A, B) = dest_eq (concl thEq) in andE1 (fwd (eq_iff A B) thEq) end
  fun eq_sub2 thEq = let val (A, B) = dest_eq (concl thEq) in andE2 (fwd (eq_iff A B) thEq) end

  (* Steps that several files of the library use, on top of the rules above. A file opens them with  open SeqKit.Steps  (SeqKitBase.Steps
     in the files loaded before SeqKit). A step that a second file needs is moved here, not copied. *)
  structure Steps =
  struct
    (* the right side of  gl |- A <-> B *)
    fun rhsOf th = #2 (dest_iff (concl th))
    (* Conjunction of two facts, one context being a suffix of the other. *)
    fun both a b =
      let val ga = gl_of a and gb = gl_of b
          val g = if length ga >= length gb then ga else gb
      in andI (lift g a) (lift g b) end
    (* gl |- exists v. phi,  k w (phi[w/v] |- phi[w/v]) : phi[w/v] :: gl |- C  (w fresh)  ==>  gl |- C *)
    fun choose thEx k =
      let val v = DefGen.fresh_var ()
      in exE_as v thEx (fn h => k (EVar v) (hyp (h :: gl_of thEx) h)) end
    (* phi[w/v] *)
    fun substv w v phi =
      case Truth_Expression_subst (mk_tyvar_large_obj TClass w) Nat.zero v phi of SOME h => h | NONE => err "substv"
    (* the formula of an existential after instantiating its binder with t *)
    fun witnessed fm t =
      let val (v, body) = dest_ex fm
      in case Truth_Expression_subst (lo t) Nat.zero v body of SOME f => f | NONE => err "witnessed" end
    (* exI for n nested existentials: exIn fm [t1, ..., tn] th *)
    fun exIn fm [] th = th
      | exIn fm (t :: ts) th = exI fm t (exIn (witnessed fm t) ts th)
    (* exE for n nested existentials; k receives the eigenvariables and the body *)
    fun exEn 0 th k = k [] th
      | exEn n th k = choose th (fn w => fn body => exEn (n - 1) body (fn ws => k (w :: ws)))
    (* Give the leading universal quantifiers of a closed theorem stable names (#8211). *)
    fun renamed names th = List.foldr (fn (v,t) => allI v t) (allE th (map EVar names)) names
    (* forall v. P(v) from a proof k of P(w) at a fresh w: v may be spelled like a binder of the
       definitions unfolded in k. *)
    fun generalize v k =
      let val w = DefGen.fresh_var ()
      in allI v (allE (allI w (k (EVar w))) [EVar v]) end
  end
end
end;
