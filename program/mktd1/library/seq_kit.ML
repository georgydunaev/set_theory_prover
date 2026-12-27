(**
  program/mktd1/library/seq_kit.ML

  SeqKit: small derived-rule toolkit for MKTD1A sequent proofs in the library (natural-deduction
  style wrappers around the pedestal rules of mktd1/pedestal/05_rules.ML).  Untrusted convenience code:
  every function returns a Thm built only through ThmWithPrf, so the pedestal checks each step.

  Conventions (pedestal facts the helpers rely on):
  - contexts are hypothesis lists with the newest hypothesis first; ImplR (impI), NegR (negI)
    and ExisL (exE) discharge the head;
  - MP needs identical contexts, so binary helpers lift the shorter context with Weak/InCtx;
  - formula equality is syntactic (no alpha-equivalence): bound-variable names must match.
**)

local
  open GlobVar
  open ThmWithPrf
in
structure SeqKit =
struct

  open SeqKitBase

  val eq_sym_l = EqSubst.freshen thm_eq_sym
  val eq_trans_l = EqSubst.freshen thm_eq_trans
  val eqSym_alias = alias_rule "eq_sym" "gl |- a = b  ==>  gl |- b = a"
  fun eqSym th =
    eqSym_alias (fn [e] => let val (a, b) = dest_eq (concl e) in use (allE eq_sym_l [a, b]) e end
                  | _ => bad "eq_sym") [th]
  val eqTrans_alias = alias_rule "eq_trans" "gl |- a = b,  gl |- b = c  ==>  gl |- a = c"
  fun eqTrans th1 th2 =
    eqTrans_alias (fn [e1, e2] =>
                     let val (a, b) = dest_eq (concl e1) val (_, c) = dest_eq (concl e2)
                     in use (allE eq_trans_l [a, b, c]) (andI e1 e2) end
                   | _ => bad "eq_trans") [th1, th2]
  val eqRefl_alias = alias_rule "eq_refl" "gl |- t = t"
  fun eqRefl gl t = eqRefl_alias (fn [] => lift gl (allE thm_eq_refl [t]) | _ => bad "eq_refl") []
  (* gl |- a = b,  gl |- p  ==>  gl |- q   (q is p with some occurrences of a replaced by b) *)
  val rw_alias = alias_rule "rewrite" "gl |- a = b,  gl |- p  ==>  gl |- q   (q: p with some a replaced by b)"
  fun rw thEq q th =
    rw_alias (fn [e, a] => fwd (EqSubst.eq_subst_fm [e] (concl a) q) a | _ => bad "rewrite") [thEq, th]

  val in_imp_set_l = EqSubst.freshen thm_in_imp_set
  val in_set_alias = alias_rule "in_set" "gl |- t in X  ==>  gl |- t set"
  fun in_set thIn =
    in_set_alias (fn [i] => let val (t, X) = dest_in (concl i) in use (allE in_imp_set_l [t, X]) i end
                   | _ => bad "in_set") [thIn]

  (* A law proved once and cited: forall names. h1 --> h2 --> ... --> goal, where hyps gives the h of the
     variables and proof proves the goal from them. It is proved at fresh variables, because the names may be
     spelled like binders of the definitions unfolded in the proof. *)
  fun lawUnder name names hyps proof =
    let
      val vs = map (fn _ => DefGen.fresh_var ()) names
      val xs = map EVar vs
      val hs = hyps xs
      val g = List.rev hs
      val closed = List.foldl (fn (_, t) => impI t) (proof xs (map (hyp g) hs)) hs
      val th = List.foldr (fn (v, t) => allI v t) closed vs
    in DefGen.verify name (List.foldr (fn (v, t) => allI v t) (allE th (map EVar names)) names) end
  (* Such a law at the terms ts, with the facts of its hypotheses, in the longest of their contexts. *)
  fun citeLaw th ts facts =
    let val g = List.foldl (fn (m, l) => if length (gl_of m) > length l then gl_of m else l) [] facts
    in List.foldl (fn (m, t) => use t (lift g m)) (allE (EqSubst.freshen th) ts) facts end
  (* the statement that the certificate of a predicate defines, at the terms ts *)
  fun predicateAt cert ts =
    case concl (unf cert ts) of EInject (HP (TpIff (p, _))) => p | _ => err "predicateAt"

  (* ---------------- terms ---------------- *)
  val om = eOmega
  val on = EInject (CHOn)
  val emp = EInject (CHEmptySet)
  fun sng t = EInject (CHSingleton t)
  fun succ t = EInject (CHBinUnion (t, sng t))
  fun ordP t = EInject (HPOrd t)
  fun Fa v f = Fora (TyVariable_id (v, TClass)) f
  fun Ex v f = Exis (TyVariable_id (v, TClass)) f
  fun up (t1, t2) = EInject (CHUPair (t1, t2))
  fun pr (t1, t2) = EInject (CHOPair (t1, t2))

  (* gl |- t in {w | phi}  <->  ((t set) /\ phi[t/w]) for a literal comprehension term *)
  fun kappa_iff K t =
    case K of
        EInject (HC (CpKappa (b as Fm_TyBound_id (TyBound_id (TyVariable_id (wv, _), _))))) =>
          allE (allI wv (ComprIff b)) [t]
      | _ => err "kappa_iff"
end
end;
