(**
  program/types/eq_subst.ML

  Equality substitution (Leibniz congruence) as a derived tactic, and definitional
  congruence generated from KernelDefinitions.def_cert (Plan 3, ticket #8078).

  [WHY] Congruence  A1 = B1, ..., An = Bn |- F(A) = F(B)  (resp. P(A) <-> P(B))  holds for
  every defined symbol, but proving it per symbol by hand (thm_power_cong, ...) does not
  scale.  One recursive derivation covers all of them:

    fcong env (p, q) : G |- p <-> q        tcong env (s, t) : G |- s = t

  where G is a context and env carries hypotheses  G |- Ai = Bi.  The recursion walks p and q
  IN PARALLEL (no meta-level substitution is computed), so bound-variable spelling is taken
  from the formulas themselves; it terminates a branch when both sides are syntactically
  equal (reflexivity) or form a hypothesis pair (Ai, Bi).

    connectives  /\ \/ --> ~ <->      propositional sequent steps (AndR, OrL, NegL/NegR, ImplR)
    forall / exists                   ForaR / ExisR + ExisL (binder must not occur free in G)
    s in t                            RightInSoundAx (3.09) for s, LeftInSoundAx (3.08) for t
    { w : Class | phi }               ComprAx + DefSubclass + DefClassEq (extensionality)
    defined predicate / operator      DefGen.unfold on both sides, then recurse on the definiens
                                      (DefClassEq, DefSubclass, DefIsSet, ... are handled this way)

  Trust: no new rules, no axioms.  Every step is an existing ThmWithPrf rule or a shared helper;
  results are re-verified by Thm.checkPipeline and Thm.slow_check in def_generators_apply.ML.
  EIf is handled by if_cong (3.22a/b).  Defined class heads reuse their cached closed
  congruence lemma (see "congruence-lemma reuse").  TpUniq (!) and TpExisUniq (exists!) are
  unfolded by the kernel rules UniqDef / ExisUniqDef (ticket #8094).  Unsupported nodes
  (ESubst, CpEps, CpIota, metalevel reflection, non-Class binders) raise EqSubstError instead
  of guessing.

  Loaded by types/foundations.ML after types/universe_definitions.ML (uses thm_eq_refl,
  thm_eq_sym, thm_eq_trans).
**)

structure EqSubst =
struct
  local
    open GlobVar
    open ThmWithPrf
    val lo_class = DefGen.lo_class
    val concl = DefGen.concl
  in
    exception EqSubstError of string

    type env = { gl : Truth.Expression list, eqs : (Class.Expression * Class.Expression * Thm) list }

    fun ctx_l (gl: Truth.Expression list) : Ctx.Expression = Ctx_EQuote (XCtx gl)
    fun weak_g (env: env) (th: Thm) : Thm = Weak (ctx_l (#gl env)) th

    (* h :: gl |- h *)
    fun hyp (h: Truth.Expression) (gl: Truth.Expression list) : Thm = InCtx (ctx_l gl) (Ident Fau h)
    (* lift  gl |- phi   to   hs @ gl |- phi *)
    fun lift (hs: Truth.Expression list) (th: Thm) : Thm = Weak (ctx_l hs) th

    (* Rename the outer bound variables of a closed lemma to fresh ones, so it can be
       instantiated with arbitrary terms without capture. *)
    fun freshen (th: Thm) : Thm =
      let
        val (xs, _) = DefGen.strip_fora (concl th)
        val fs = List.map (fn _ => DefGen.fresh_var ()) xs
      in
        DefGen.close_foralls fs (DefGen.inst_all th (List.map EVar fs))
      end

    val eq_refl_l = freshen thm_eq_refl
    val eq_sym_l = freshen thm_eq_sym
    val eq_trans_l = freshen thm_eq_trans

    fun lhs_rhs_eq (th: Thm) : Class.Expression * Class.Expression =
      case concl th of
          EInject (HP (TpEq (a, b))) => (a, b)
        | _ => raise EqSubstError "expected an equation"

    fun lhs_rhs_iff (th: Thm) : Truth.Expression * Truth.Expression =
      case concl th of
          EInject (HP (TpIff (a, b))) => (a, b)
        | _ => raise EqSubstError "expected an equivalence"

    fun eq_refl (env: env) (t: Class.Expression) : Thm =
      weak_g env (DefGen.inst_all eq_refl_l [t])

    fun eq_sym (env: env) (th: Thm) : Thm =
      let val (s, t) = lhs_rhs_eq th
      in MP th (weak_g env (DefGen.inst_all eq_sym_l [s, t])) end

    fun eq_trans (env: env) (th1: Thm) (th2: Thm) : Thm =
      let
        val (s, t) = lhs_rhs_eq th1
        val (_, u) = lhs_rhs_eq th2
      in
        MP (AndR th1 th2) (weak_g env (DefGen.inst_all eq_trans_l [s, t, u]))
      end

    fun iff_refl (env: env) (p: Truth.Expression) : Thm =
      let val th = weak_g env (ImplR (Ident Fau p)) in DefGen.iff_intro th th end

    fun iff_sym (th: Thm) : Thm =
      DefGen.iff_intro (iff_elim_left_I th) (iff_elim_right_I th)

    (* ---------- propositional congruence steps (one direction each) ---------- *)

    (* gl |- p --> p',  gl |- q --> q'   ==>   gl |- (p /\ q) --> (p' /\ q') *)
    fun and_imp (env: env) (p, q) (pp: Thm) (qq: Thm) : Thm =
      let
        val gl = #gl env
        val h = And p q
        val hp = hyp h gl
      in
        ImplR (AndR (MP (and_elim1_I hp) (lift [h] pp)) (MP (and_elim2_I hp) (lift [h] qq)))
      end

    (* gl |- p --> p',  gl |- q --> q'   ==>   gl |- (p \/ q) --> (p' \/ q') *)
    fun or_imp (env: env) (p, q) (p', q') (pp: Thm) (qq: Thm) : Thm =
      let
        val gl = #gl env
        val l = Or1R (Fm_EQuote q') (MP (hyp p gl) (lift [p] pp))
        val r = Or2R (Fm_EQuote p') (MP (hyp q gl) (lift [q] qq))
      in
        ImplR (OrL l r)
      end

    (* gl |- p' --> p,  gl |- q --> q'   ==>   gl |- (p --> q) --> (p' --> q') *)
    fun impl_imp (env: env) (p, q) p' (pp_rev: Thm) (qq: Thm) : Thm =
      let
        val gl = #gl env
        val h = Impl p q
        val th_p = MP (hyp p' (h :: gl)) (lift [p', h] pp_rev)
        val th_q = MP th_p (lift [p'] (hyp h gl))
        val th_q' = MP th_q (lift [p', h] qq)
      in
        ImplR (ImplR th_q')
      end

    (* gl |- p' --> p   ==>   gl |- (~p) --> (~p') *)
    fun neg_imp (env: env) p p' (pp_rev: Thm) : Thm =
      let
        val gl = #gl env
        val np = Neg p
        val th_p = MP (hyp p' (np :: gl)) (lift [p', np] pp_rev)
        val th_bot_imp = ImplR (NegL (Fm_EQuote Bot) th_p)
        val th_np = lift [p'] (hyp np gl)
        val th_bot = MP th_np th_bot_imp
      in
        ImplR (NegR th_bot)
      end

    (* gl |- p' --> p, p --> p', q --> q', q' --> q   ==>   gl |- (p <-> q) --> (p' <-> q') *)
    fun iffc_imp (env: env) (p, q) (p'p: Thm) (qq': Thm) (q'q: Thm) (pp': Thm) : Thm =
      let
        val gl = #gl env
        val h = Iff p q
        val hh = hyp h gl
        val l = DefGen.impl_trans (lift [h] p'p) (DefGen.impl_trans (iff_elim_right_I hh) (lift [h] qq'))
        val r = DefGen.impl_trans (lift [h] q'q) (DefGen.impl_trans (iff_elim_left_I hh) (lift [h] pp'))
      in
        ImplR (DefGen.iff_intro l r)
      end

    (* gl |- psi --> psi'  (y not free in gl)   ==>   gl |- (forall y psi) --> (forall y psi') *)
    fun fora_imp (env: env) (y, ty) psi psi' (imp: Thm) : Thm =
      let
        val gl = #gl env
        val h = Fora (TyVariable_id (y, ty)) psi
        val th_psi = inst (lo_class (EVar y)) (hyp h gl)
        val th_psi' = MP th_psi (lift [h] imp)
      in
        ImplR (ForaR (Fm_EQuote psi') y y ty th_psi')
      end

    (* gl |- psi --> psi'  (y not free in gl)   ==>   gl |- (exists y psi) --> (exists y psi') *)
    fun exis_imp (env: env) (y, ty) psi psi' (imp: Thm) : Thm =
      let
        val gl = #gl env
        val th_psi' = MP (hyp psi gl) (lift [psi] imp)
        val th_ex' = ExisR (Fm_EQuote psi') (lo_class (EVar y)) y th_psi'
      in
        ImplR (ExisL (Fm_EQuote psi) y y ty th_ex')
      end

    (* ---------- heads of atoms, for finding the defining certificate ---------- *)

    fun class_args (vals: Large.Obj.Expression list) : Class.Expression list option =
      if List.all (fn EInject (HLO (VClass _)) => true | _ => false) vals
      then SOME (List.map (fn EInject (HLO (VClass c)) => c | _ => raise Match) vals)
      else NONE

    fun class_head (t: Class.Expression) : (string * Class.Expression list) option =
      case t of
          EInject (HC hc) =>
            (case hc of
                 CpEmptySet => SOME ("CpEmptySet", [])
               | CpSets => SOME ("CpSets", [])
               | CpOn => SOME ("CpOn", [])
               | CpOmega => SOME ("CpOmega", [])
               | CpPower a => SOME ("CpPower", [a])
               | CpUnion a => SOME ("CpUnion", [a])
               | CpInter a => SOME ("CpInter", [a])
               | CpDom a => SOME ("CpDom", [a])
               | CpSingleton a => SOME ("CpSingleton", [a])
               | CpCard a => SOME ("CpCard", [a])
               | CpImage (a, b) => SOME ("CpImage", [a, b])
               | CpUPair (a, b) => SOME ("CpUPair", [a, b])
               | CpOPair (a, b) => SOME ("CpOPair", [a, b])
               | CpValOf (a, b) => SOME ("CpValOf", [a, b])
               | CpBinUnion (a, b) => SOME ("CpBinUnion", [a, b])
               | CpBinInter (a, b) => SOME ("CpBinInter", [a, b])
               | CpSymbol (s, _, vals) =>
                   (case class_args vals of SOME cs => SOME ("CpSymbol:" ^ s, cs) | NONE => NONE)
               | _ => NONE)
        | _ => NONE

    fun pred_head (f: Truth.Expression) : (string * Class.Expression list) option =
      case f of
          EInject (HP hp) =>
            (case hp of
                 TpEq (a, b) => SOME ("TpEq", [a, b])
               | TpSub (a, b) => SOME ("TpSub", [a, b])
               | TpLess (a, b) => SOME ("TpLess", [a, b])
               | TpLessEq (a, b) => SOME ("TpLessEq", [a, b])
               | TpSet a => SOME ("TpSet", [a])
               | TpProper a => SOME ("TpProper", [a])
               | TpUniverse a => SOME ("TpUniverse", [a])
               | TpTrans a => SOME ("TpTrans", [a])
               | TpHereditary a => SOME ("TpHereditary", [a])
               | TpPowerful a => SOME ("TpPowerful", [a])
               | TpPairful a => SOME ("TpPairful", [a])
               | TpTight a => SOME ("TpTight", [a])
               | TpInd a => SOME ("TpInd", [a])
               | TpOrd a => SOME ("TpOrd", [a])
               | TpCard a => SOME ("TpCard", [a])
               | TpSingleton a => SOME ("TpSingleton", [a])
               | TpFlat a => SOME ("TpFlat", [a])
               | TpConcentrated a => SOME ("TpConcentrated", [a])
               | TpFamily a => SOME ("TpFamily", [a])
               | TpSetValued a => SOME ("TpSetValued", [a])
               | TpInjective a => SOME ("TpInjective", [a])
               | TpClassFunc a => SOME ("TpClassFunc", [a])
               | TpFunc a => SOME ("TpFunc", [a])
               | TpSymbol (s, _, vals) =>
                   (case class_args vals of SOME cs => SOME ("TpSymbol:" ^ s, cs) | NONE => NONE)
               | _ => NONE)
        | _ => NONE

    (* A cert is a plain class-operator (resp. predicate) definition when its
       unfolding quantifies exactly over its parameters. *)
    fun is_plain (cert: KernelDefinitions.def_cert) : bool =
      KernelDefinitions.def_arity cert = DefGen.unfold_arity cert
      handle _ => false

    fun def_lhs_tag (cert: KernelDefinitions.def_cert) : string option =
      case #2 (DefGen.strip_fora (KernelDefinitions.def_formula cert)) of
          EInject (HP (TpEq (l, _))) =>
            if KernelDefinitions.def_is_predicate cert then NONE
            else Option.map #1 (class_head l)
        | EInject (HP (TpIff (l, _))) =>
            if KernelDefinitions.def_is_predicate cert then Option.map #1 (pred_head l) else NONE
        | _ => NONE

    (* [WHY] #8082: Precompute the (tag, cert) table once rather than scanning all registered
       definitions and reconstructing their formula ASTs on every recursive unfold_pair call.
       Library files loaded after this one (types/type_former_models.ML) register further
       definitions, so a tag with no entry triggers one rebuild from the kernel registry.
       Only certificates already admitted by KernelDefinitions enter the table. *)
    fun compute_plain_certs_table () : (string * KernelDefinitions.def_cert) list =
      List.mapPartial
        (fn nm =>
           let val c = KernelDefinitions.lookup_cert nm in
             if is_plain c then
               case def_lhs_tag c of
                   SOME t => SOME (t, c)
                 | NONE => NONE
             else NONE
           end handle _ => NONE)
        (KernelDefinitions.list_registered_names ())
    val plain_certs_table : (string * KernelDefinitions.def_cert) list ref =
      ref (compute_plain_certs_table ())

    fun certs_for (tag: string) : KernelDefinitions.def_cert list =
      let
        fun pick () =
          List.mapPartial (fn (t, c) => if t = tag then SOME c else NONE) (!plain_certs_table)
      in
        case pick () of
            [] => (plain_certs_table := compute_plain_certs_table (); pick ())
          | cs => cs
      end

    (* [WHY] Internal unfoldings use one shared list of fresh variables for both sides:
       their binders never reach the final statement, and sharing keeps the two definientia
       binder-for-binder parallel (canonical names could be captured on one side only). *)
    fun fresh_vars_for (cert: KernelDefinitions.def_cert) : LVariable list =
      List.map (fn _ => DefGen.fresh_lvar ()) (KernelDefinitions.def_vars cert)

    fun unfold_with (cert: KernelDefinitions.def_cert) (vars: LVariable list) (args: Class.Expression list) : Thm =
      DefGen.inst_all (Thm.KernelDef cert vars) args

    val show_term_ref : (Class.Expression -> unit) ref = ref (fn _ => ())

    (* [WHY] Step budget for the tcong/fcong recursion.  Since if_cong (3.22a/b) the class
       conditional is no longer an immediate failure, so F(a) (DefValueAtArg, whose definiens
       IF (exists s. <a,s> in F) THEN U{s | <a,s> in F} ELSE V FI mentions a and F twice) is
       unfolded and re-proved at every occurrence.  Nested F(a) terms (DefOrdMulLaws:
       M(A, P(B, X))) then grow exponentially and the load of foundations.ML / export
       never finished (2026-11-23).  Exhausting the budget raises EqSubstError, so the
       definition is reported as blocked, exactly as before if_cong existed: deterministic,
       and nothing unverified is admitted. *)
    val congruence_fuel_limit : int ref = ref 2500
    val congruence_fuel : int ref = ref 0
    fun burn () : unit =
      (congruence_fuel := !congruence_fuel + 1;
       if !congruence_fuel > !congruence_fuel_limit
       then raise EqSubstError ("congruence step budget (" ^ Int.toString (!congruence_fuel_limit)
                                ^ " tcong/fcong calls) exhausted: nested IF / F(a) unfolding")
       else ())
    val show_fm_ref : (Truth.Expression -> unit) ref = ref (fn _ => ())

    (* Unfold both sides with the same cert and the same fresh variables:
       (|- x = Dx, |- y = Dy)  or  (|- x <-> Dx, |- y <-> Dy). *)
    fun unfold_pair (tag: string) (args1, args2) (lhs_of: Thm -> ''a) (x: ''a) (y: ''a) : Thm * Thm =
      let
        fun try_certs [] = raise EqSubstError ("no registered definition unfolds head " ^ tag)
          | try_certs (c :: cs) =
              (let
                 val vars = fresh_vars_for c
                 val u1 = unfold_with c vars args1
                 val u2 = unfold_with c vars args2
               in
                 if lhs_of u1 = x andalso lhs_of u2 = y then (u1, u2) else try_certs cs
               end handle EqSubstError m => raise EqSubstError m
                        | _ => try_certs cs)
      in
        try_certs (certs_for tag)
      end

    fun unfold_class_pair (s: Class.Expression) (t: Class.Expression) : Thm * Thm =
      case (class_head s, class_head t) of
          (SOME (tag, a1), SOME (tag', a2)) =>
            if tag = tag' then unfold_pair tag (a1, a2) (fn th => #1 (lhs_rhs_eq th)) s t
            else raise EqSubstError ("tcong: different heads " ^ tag ^ " / " ^ tag')
        | _ => (!show_term_ref s; !show_term_ref t;
                raise EqSubstError "tcong: no hypothesis, comprehension, or defined operator matches")

    fun unfold_pred_pair (p: Truth.Expression) (q: Truth.Expression) : Thm * Thm =
      case (pred_head p, pred_head q) of
          (SOME (tag, a1), SOME (tag', a2)) =>
            if tag = tag' then unfold_pair tag (a1, a2) (fn th => #1 (lhs_rhs_iff th)) p q
            else raise EqSubstError ("fcong: different heads " ^ tag ^ " / " ^ tag')
        | _ => (!show_fm_ref p; !show_fm_ref q;
                raise EqSubstError "fcong: unsupported formula node")

    (* ---------- congruence-lemma reuse ---------- *)

    (* [WHY] Re-unfolding every defined head is exponential when a definiens mentions an
       argument twice: F(a) (DefValueAtArg) unfolds to IF (exists s. <a,s> in F) THEN
       U{s | <a,s> in F} ELSE V FI, so in M(A, P(B, X)) the inner terms are re-proved once per
       occurrence at every level (DefOrdAddLaws/MulLaws/ExpLaws exhausted the step budget).
       Instead, at a defined head  T(a1..an) = T(b1..bn)  the closed congruence lemma of T,
         |- forall X Y. (X1 = Y1) --> ... --> (Xn = Yn) --> (T(X) = T(Y))   (or <->),
       is proved ONCE (by unfolding, with its own step budget), cached, instantiated with
       a1..an b1..bn and discharged with one recursive  ai = bi  proof per argument.  The work
       is linear in the term.  Trust is unchanged: the lemma is an ordinary ThmWithPrf value
       built from existing rules, and every result is still re-checked by checkPipeline and
       slow_check.  A lemma that cannot be built (Kuratowski head, budget) is cached
       as NONE and the old unfolding route is used. *)
    val lemma_cache : (string * Thm option) list ref = ref []
    val lemma_in_progress : string list ref = ref []
    val lemma_builder : (KernelDefinitions.def_cert -> Thm) ref =
      ref (fn _ => raise EqSubstError "lemma_builder not initialised")

    fun cong_lemma (cert: KernelDefinitions.def_cert) : Thm option =
      let val nm = KernelDefinitions.def_name cert in
        case List.find (fn (n, _) => n = nm) (!lemma_cache) of
            SOME (_, r) => r
          | NONE =>
              if List.exists (fn n => n = nm) (!lemma_in_progress) then NONE
              else
                let
                  val saved = !congruence_fuel
                  val _ = lemma_in_progress := nm :: !lemma_in_progress
                  val r = (SOME (freshen (!lemma_builder cert)))
                          handle Interrupt => raise Interrupt | _ => NONE
                  val _ = lemma_in_progress := List.filter (fn n => n <> nm) (!lemma_in_progress)
                  val _ = congruence_fuel := saved
                  val _ = lemma_cache := (nm, r) :: !lemma_cache
                in r end
      end

    fun strip_impls (0 : int) (f: Truth.Expression) : Truth.Expression option = SOME f
      | strip_impls n (EInject (HP (TpImpl (_, b)))) = strip_impls (n - 1) b
      | strip_impls _ _ = NONE

    (* |- (a1 = b1) --> ... --> (an = bn) --> goal  for the head tag, if a cached lemma fits *)
    fun lemma_instance (tag: string) (a1: Class.Expression list, a2: Class.Expression list)
                       (goal: Truth.Expression) : Thm option =
      let
        val n = List.length a1
        fun try [] = NONE
          | try (c :: cs) =
              if KernelDefinitions.def_arity c <> n orelse List.length a2 <> n then try cs
              else
                case cong_lemma c of
                    NONE => try cs
                  | SOME lem =>
                      (let val th = DefGen.inst_all lem (a1 @ a2) in
                         if strip_impls n (concl th) = SOME goal then SOME th else try cs
                       end handle Interrupt => raise Interrupt | _ => try cs)
      in
        try (certs_for tag)
      end

    val subclass_cert = def_subclass_cert
    val classeq_cert = def_classeq_cert

    (* ---------- the parallel recursion ---------- *)

    (* [WHY] fcong returns the two implications (G |- p --> q, G |- q --> p) separately
       instead of one equivalence.  Building an equivalence at every node and splitting it
       again embeds each child proof in both directions, so proof size grows like
       2^(nesting depth) (observed: DefCardLess did not finish in 5 minutes).  With
       directional results each parent direction uses each child direction once. *)

    fun imp_refl (env: env) (p: Truth.Expression) : Thm = weak_g env (ImplR (Ident Fau p))

    fun split_iff (th: Thm) : Thm * Thm = (iff_elim_right_I th, iff_elim_left_I th)

    fun fcong (env: env) (p: Truth.Expression) (q: Truth.Expression) : Thm * Thm =
      if (burn (); p = q) then let val r = imp_refl env p in (r, r) end
      else
        case (p, q) of
            (EInject (HP hp), EInject (HP hq)) =>
              (case (hp, hq) of
                   (TpNeg a, TpNeg b) =>
                     let val (f, r) = fcong env a b in
                       (neg_imp env a b r, neg_imp env b a f)
                     end
                 | (TpAnd (a, b), TpAnd (a', b')) =>
                     let val (fa, ra) = fcong env a a' val (fb, rb) = fcong env b b' in
                       (and_imp env (a, b) fa fb, and_imp env (a', b') ra rb)
                     end
                 | (TpOr (a, b), TpOr (a', b')) =>
                     let val (fa, ra) = fcong env a a' val (fb, rb) = fcong env b b' in
                       (or_imp env (a, b) (a', b') fa fb, or_imp env (a', b') (a, b) ra rb)
                     end
                 | (TpImpl (a, b), TpImpl (a', b')) =>
                     let val (fa, ra) = fcong env a a' val (fb, rb) = fcong env b b' in
                       (impl_imp env (a, b) a' ra fb, impl_imp env (a', b') a fa rb)
                     end
                 | (TpIff (a, b), TpIff (a', b')) =>
                     let val (fa, ra) = fcong env a a' val (fb, rb) = fcong env b b' in
                       (iffc_imp env (a, b) ra fb rb fa, iffc_imp env (a', b') fa rb fb ra)
                     end
                 | (TpFora (Fm_TyBound_id (TyBound_id (TyVariable_id (y, ty), a))),
                    TpFora (Fm_TyBound_id (TyBound_id (TyVariable_id (y', ty'), b)))) =>
                     if y = y' andalso ty = ty' andalso ty = TClass then
                       let val (f, r) = fcong env a b in
                         (fora_imp env (y, ty) a b f, fora_imp env (y, ty) b a r)
                       end
                     else raise EqSubstError "fcong: forall binders differ or are not of type Class"
                 | (TpExis (Fm_TyBound_id (TyBound_id (TyVariable_id (y, ty), a))),
                    TpExis (Fm_TyBound_id (TyBound_id (TyVariable_id (y', ty'), b)))) =>
                     if y = y' andalso ty = ty' andalso ty = TClass then
                       let val (f, r) = fcong env a b in
                         (exis_imp env (y, ty) a b f, exis_imp env (y, ty) b a r)
                       end
                     else raise EqSubstError "fcong: exists binders differ or are not of type Class"
                 | (TpUniq (Fm_TyBound_id (TyBound_id (TyVariable_id (y, ty), a))),
                    TpUniq (Fm_TyBound_id (TyBound_id (TyVariable_id (y', ty'), b)))) =>
                     if y = y' andalso ty = ty' andalso ty = TClass then
                       let val w = DefGen.fresh_var () in
                         def_pair_cong env (Thm.UniqDef a y w) (Thm.UniqDef b y w)
                       end
                     else raise EqSubstError "fcong: ! binders differ or are not of type Class"
                 | (TpExisUniq (Fm_TyBound_id (TyBound_id (TyVariable_id (y, ty), a))),
                    TpExisUniq (Fm_TyBound_id (TyBound_id (TyVariable_id (y', ty'), b)))) =>
                     if y = y' andalso ty = ty' andalso ty = TClass then
                       def_pair_cong env (Thm.ExisUniqDef a y) (Thm.ExisUniqDef b y)
                     else raise EqSubstError "fcong: exists! binders differ or are not of type Class"
                 | (TpIn (s, t), TpIn (s', t')) => in_cong env (s, t) (s', t')
                 | (TpEq (s, t), TpEq (s', t')) => eq_atom_cong env (s, t) (s', t')
                 | _ => pred_cong env p q)
          | _ => (!show_fm_ref p; !show_fm_ref q; raise EqSubstError "fcong: unsupported formula node")

    (* p <-> Dp,  q <-> Dq  (definitional),  Dp ~ Dq  (recursive) *)
    (* G |- lemma-instance with its n argument equations discharged *)
    and discharge_args (env: env) (lem: Thm) (a1: Class.Expression list) (a2: Class.Expression list) : Thm =
      ListPair.foldl (fn (x, y, th) => MP (tcong env x y) th) (weak_g env lem) (a1, a2)

    and lemma_route_tm (env: env) (s: Class.Expression) (t: Class.Expression) : Thm option =
      case (class_head s, class_head t) of
          (SOME (tag, a1), SOME (tag', a2)) =>
            if tag = tag' then
              Option.map (fn lem => discharge_args env lem a1 a2)
                         (lemma_instance tag (a1, a2) (Eq s t))
            else NONE
        | _ => NONE

    (* [WHY] Predicate heads keep the unfolding route: routing them through their closed
       lemma lost DefTransfiniteRecursionGraph (2026-11-24), because unfolding with shared
       binders makes an argument-independent exists! subformula syntactically equal on both
       sides, whereas the closed lemma must relate it for arbitrary arguments. *)
    and pred_cong (env: env) (p: Truth.Expression) (q: Truth.Expression) : Thm * Thm =
      let val (up0, uq0) = unfold_pred_pair p q in def_pair_cong env up0 uq0 end

    (* from closed  |- p <-> Dp  and  |- q <-> Dq,  the two directions of  G |- p <-> q
       by recursion on  Dp ~ Dq  (defined predicates, and ! / exists! via UniqDef /
       ExisUniqDef, ticket #8094) *)
    and def_pair_cong (env: env) (up0: Thm) (uq0: Thm) : Thm * Thm =
      let
        val (up_f, up_r) = split_iff (weak_g env up0)
        val (uq_f, uq_r) = split_iff (weak_g env uq0)
        val (f, r) = fcong env (#2 (lhs_rhs_iff up0)) (#2 (lhs_rhs_iff uq0))
      in
        (DefGen.impl_trans up_f (DefGen.impl_trans f uq_r),
         DefGen.impl_trans uq_f (DefGen.impl_trans r up_r))
      end

    (* (s = t) <-> (s' = t')   via symmetry and transitivity (smaller than unfolding
       DefClassEq down to membership). *)
    and eq_atom_cong (env: env) (s, t) (s', t') : Thm * Thm =
      let
        val es = tcong env s s'
        val et = tcong env t t'
        val gl = #gl env
        fun dir (a, b) (ea: Thm) (eb: Thm) =
          (* gl |- (a = b) --> (a' = b')  from  ea : gl |- a = a',  eb : gl |- b = b' *)
          let
            val h = Eq a b
            val envh = { gl = h :: gl, eqs = [] } : env
            val th = eq_trans envh (eq_sym envh (lift [h] ea)) (eq_trans envh (hyp h gl) (lift [h] eb))
          in
            ImplR th
          end
      in
        (dir (s, t) es et, dir (s', t') (eq_sym env es) (eq_sym env et))
      end

    (* (s in t) <-> (s' in t') *)
    and in_cong (env: env) (s, t) (s', t') : Thm * Thm =
      let
        fun fresh () = DefGen.fresh_lvar ()
        (* s in t <-> s' in t *)
        val th1 =
          if s = s' then NONE
          else
            let
              val e = tcong env s s'
              val ax = DefGen.inst_all (RightInSoundAx (fresh ()) (fresh ()) (fresh ())) [s, s']
            in SOME (split_iff (inst (lo_class t) (MP e (weak_g env ax)))) end
        (* s' in t <-> s' in t' *)
        val th2 =
          if t = t' then NONE
          else
            let
              val e = tcong env t t'
              val ax = DefGen.inst_all (LeftInSoundAx (fresh ()) (fresh ()) (fresh ())) [t, t']
            in SOME (split_iff (inst (lo_class s') (MP e (weak_g env ax)))) end
      in
        case (th1, th2) of
            (SOME (f1, r1), SOME (f2, r2)) => (DefGen.impl_trans f1 f2, DefGen.impl_trans r2 r1)
          | (SOME d, NONE) => d
          | (NONE, SOME d) => d
          | (NONE, NONE) => let val r = imp_refl env (In s t) in (r, r) end
      end

    and tcong (env: env) (s: Class.Expression) (t: Class.Expression) : Thm =
      if (burn (); s = t) then eq_refl env s
      else
        case List.find (fn (a, b, _) => a = s andalso b = t) (#eqs env) of
            SOME (_, _, th) => th
          | NONE =>
        case List.find (fn (a, b, _) => a = t andalso b = s) (#eqs env) of
            SOME (_, _, th) => eq_sym env th
          | NONE =>
        case (s, t) of
            (EInject (HC (CpKappa (Fm_LBound_id b1))), EInject (HC (CpKappa (Fm_LBound_id b2)))) =>
              kappa_cong env (s, b1) (t, b2)
          | (EIf (p, a, b), EIf (p', a', b')) => if_cong env (p, a, b) (p', a', b')
          | _ =>
            (* [WHY] fall back to unfolding when an argument pair is not provable on its
               own (e.g. it hides an exists! node that unfolding makes syntactically equal) *)
            case (lemma_route_tm env s t handle EqSubstError _ => NONE) of
                SOME th => th
              | NONE =>
              let
                val (us0, ut0) = unfold_class_pair s t
                val us = weak_g env us0
                val ut = weak_g env ut0
                val mid = tcong env (#2 (lhs_rhs_eq us)) (#2 (lhs_rhs_eq ut))
              in
                eq_trans env us (eq_trans env mid (eq_sym env ut))
              end

    (* G |- (IF p THEN a ELSE b FI) = (IF p' THEN a' ELSE b' FI)
       by cases on  p \/ ~p  (A12), using IfTrueAx / IfFalseAx (3.22a / 3.22b) in each branch. *)
    and if_cong (env: env) (p, a, b) (p', a', b') : Thm =
      let
        val gl = #gl env
        val (pf, pr) = fcong env p p'
        val ea = tcong env a a'
        val eb = tcong env b b'
        (* p :: gl |- IF1 = IF2 *)
        val case_t =
          let
            val envp = { gl = p :: gl, eqs = [] } : env
            val hp = hyp p gl
            val hp' = MP hp (lift [p] pf)
            val e1 = MP hp (weak_g envp (Thm.IfTrueAx p a b))
            val e2 = MP hp' (weak_g envp (Thm.IfTrueAx p' a' b'))
          in
            eq_trans envp e1 (eq_trans envp (lift [p] ea) (eq_sym envp e2))
          end
        (* ~p :: gl |- IF1 = IF2 *)
        val case_f =
          let
            val np = Neg p
            val envn = { gl = np :: gl, eqs = [] } : env
            val hn = hyp np gl
            val hn' = MP hn (lift [np] (neg_imp env p p' pr))
            val e1 = MP hn (weak_g envn (Thm.IfFalseAx p a b))
            val e2 = MP hn' (weak_g envn (Thm.IfFalseAx p' a' b'))
          in
            eq_trans envn e1 (eq_trans envn (lift [np] eb) (eq_sym envn e2))
          end
      in
        MP (A12 (ctx_l gl) p) (ImplR (OrL case_t case_f))
      end

    (* G |- { w | psi } = { w' | psi' }   by extensionality *)
    and kappa_cong (env: env) (k1, b1) (k2, b2) : Thm =
      let
        fun binder (LBound_id (LVariable_id w, _)) = w
        (* |- (a in K) <-> ((a set) /\ psi[a/w]) *)
        fun compr_at a (b: Truth.Expression LBound) =
          inst (lo_class (EVar a)) (DefGen.close_forall_direct (binder b) (ComprAx b))
        fun sub_var th =
          case #2 (lhs_rhs_iff th) of
              EInject (HP (TpFora (Fm_TyBound_id (TyBound_id (TyVariable_id (a, _), _))))) => a
            | _ => raise EqSubstError "kappa_cong: unexpected DefSubclass shape"
        val svars = fresh_vars_for subclass_cert
        val su12 = unfold_with subclass_cert svars [k1, k2]
        val su21 = unfold_with subclass_cert svars [k2, k1]
        val a = sub_var su12
        val c1 = compr_at a b1
        val c2 = compr_at a b2
        val (c1_f, c1_r) = split_iff (weak_g env c1)
        val (c2_f, c2_r) = split_iff (weak_g env c2)
        val (f, r) = fcong env (#2 (lhs_rhs_iff c1)) (#2 (lhs_rhs_iff c2))
        (* G |- (a in k1) --> (a in k2)   and   G |- (a in k2) --> (a in k1) *)
        val m12 = DefGen.impl_trans c1_f (DefGen.impl_trans f c2_r)
        val m21 = DefGen.impl_trans c2_f (DefGen.impl_trans r c1_r)
        val sub12 = def_to_intro (weak_g env su12) (DefGen.close_forall_direct a m12)
        val sub21 = def_to_intro (weak_g env su21) (DefGen.close_forall_direct a m21)
        val eqd = weak_g env (unfold_with classeq_cert (fresh_vars_for classeq_cert) [k1, k2])
      in
        def_to_intro eqd (AndR sub12 sub21)
      end

    (* ---------- public entry points ---------- *)

    (* hyps: closed-world equations  G |- Ai = Bi  sharing one context G. *)
    fun mk_env (hyps: Thm list) : env =
      case hyps of
          [] => { gl = [], eqs = [] }
        | th :: _ =>
            let
              val gl =
                case Thm.Stmt_Expression th of
                    EInject (HA (ApStmt (_, EInject (Ctx_t2Expre_tmp (XCtx l)), _))) => l
                  | _ => raise EqSubstError "mk_env: malformed hypothesis"
            in
              { gl = gl, eqs = List.map (fn h => let val (a, b) = lhs_rhs_eq h in (a, b, h) end) hyps }
            end

    (* G |- p <-> q  and  G |- s = t  given hypotheses G |- Ai = Bi *)
    fun eq_subst_fm (hyps: Thm list) (p: Truth.Expression) (q: Truth.Expression) : Thm =
      let val _ = congruence_fuel := 0 val (f, r) = fcong (mk_env hyps) p q in DefGen.iff_intro f r end
    fun eq_subst_tm (hyps: Thm list) (s: Class.Expression) (t: Class.Expression) : Thm =
      (congruence_fuel := 0; tcong (mk_env hyps) s t)

    (* Closed congruence of a plain class-operator or predicate definition:
         |- forall X1..Xn Y1..Yn. (X1 = Y1) --> ... --> (Xn = Yn) --> (F(X) = F(Y))
         |- forall X1..Xn Y1..Yn. (X1 = Y1) --> ... --> (Xn = Yn) --> (P(X) <-> P(Y))  *)
    fun congruence_closed (cert: KernelDefinitions.def_cert) (xs: Variable list) (ys: Variable list) : Thm =
      let
        val name = KernelDefinitions.def_name cert
        val n = KernelDefinitions.def_arity cert
        val _ = congruence_fuel := 0
        val _ =
          if not (is_plain cert) orelse def_lhs_tag cert = NONE then raise EqSubstError ("congruence " ^ name ^ ": not a plain definition")
          else if n = 0 then raise EqSubstError ("congruence " ^ name ^ ": nullary")
          else if List.length xs <> n orelse List.length ys <> n then
            raise EqSubstError ("congruence " ^ name ^ ": wrong number of variables")
          else ()
        val eq_fms = ListPair.map (fn (x, y) => Eq (EVar x) (EVar y)) (xs, ys)
        val gl = List.rev eq_fms
        fun hyp_at i =
          let val e = List.nth (gl, i)
          in Weak (ctx_l (List.take (gl, i))) (InCtx (ctx_l (List.drop (gl, i + 1))) (Ident Fau e)) end
        val env = mk_env (List.tabulate (n, hyp_at))
        (* [WHY] the head being proved must be unfolded, not answered from its own lemma *)
        val _ = lemma_in_progress := name :: !lemma_in_progress
        val ux = DefGen.unfold cert (List.map EVar xs)
        val uy = DefGen.unfold cert (List.map EVar ys)
        fun pop () = lemma_in_progress := List.filter (fn m => m <> name) (!lemma_in_progress)
        val body =
          (if KernelDefinitions.def_is_predicate cert
          then let val (f, r) = fcong env (#1 (lhs_rhs_iff ux)) (#1 (lhs_rhs_iff uy))
               in DefGen.iff_intro f r end
          else tcong env (#1 (lhs_rhs_eq ux)) (#1 (lhs_rhs_eq uy)))
          handle e => (pop (); raise e)
        val _ = pop ()
        val th_impl = List.foldl (fn (_, th) => ImplR th) body gl
      in
        DefGen.close_foralls (xs @ ys) th_impl
      end

    (* Default spelling: the certificate's own parameters, primed copies taken from a
       pool of capitals not used by the parameters, falling back to fresh names. *)
    fun is_congruence_candidate (cert: KernelDefinitions.def_cert) : bool =
      is_plain cert andalso KernelDefinitions.def_arity cert > 0 andalso def_lhs_tag cert <> NONE

    fun congruence_thm (cert: KernelDefinitions.def_cert) : Thm =
      let
        val n = KernelDefinitions.def_arity cert
        val xs = List.map (fn LVariable_id v => v) (List.take (KernelDefinitions.def_vars cert, n))
        val pool = List.map zero_name ["P", "Q", "R", "S", "T", "U", "W", "Y", "Z", "M", "N"]
        val avail = List.filter (fn v => not (List.exists (fn x => x = v) xs)) pool
      in
        congruence_closed cert xs (List.take (avail, n))
        handle EqSubstError m => raise EqSubstError m
             | _ => congruence_closed cert xs (List.tabulate (n, fn _ => DefGen.fresh_var ()))
      end

    val _ = lemma_builder := congruence_thm
  end
end;
