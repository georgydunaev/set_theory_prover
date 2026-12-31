(**
  program/mktd1/library/eq_subst.ML

  Equality substitution (Leibniz congruence) as a derived tactic, and definitional
  congruence generated from PedestalDefinitions.def_cert.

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
    s in t                            RightInSound (thm_right_in_sound) for s, LeftInSound (thm_left_in_sound) for t
    { w : Class | phi }               ComprIff + def_subclass + def_class_eq (extensionality)
    defined predicate / operator      DefGen.unfold on both sides, then recurse on the definiens
                                      (def_class_eq, def_subclass, def_is_set, ... are handled this way)

  Trust: no new rules, no axioms.  Every step is an existing ThmWithPrf rule or a shared helper;
  results are re-verified by Thm.checkPipeline and Thm.slow_check in def_generators_apply.ML.
  EIf is handled by if_cong (3.22a/b).  Defined class heads reuse their cached closed
  congruence lemma (see "congruence-lemma reuse").  Defined formula binders (TpBinder: at most
  one, exists!) are unfolded by their binder definitions (rule BinderDef, D11 option 2).  Unsupported nodes
  (ESubst, CpEps, CpBinder, metalevel reflection, non-Class binders) raise EqSubstError instead
  of guessing.

**)
use "mktd1/library/conditional_from_comprehension.ML";
use "mktd1/library/class_equality.ML";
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

    fun ctx_l (gl: Truth.Expression list) : Ctx.Expression = Ctx_EQuote (XCtx_of_formulas gl)
    fun weak_g (env: env) (th: Thm) : Thm = Weak (ctx_l (#gl env)) th

    (* h :: gl |- h *)
    fun hyp (h: Truth.Expression) (gl: Truth.Expression list) : Thm = Thm.alias "hypothesis" (fn _ => InCtx (ctx_l gl) (Ident Fau h)) []
    (* lift  gl |- phi   to   hs @ gl |- phi *)
    fun lift (hs: Truth.Expression list) (th: Thm) : Thm = Weak (ctx_l hs) th


    fun lhs_rhs_eq (th: Thm) : Class.Expression * Class.Expression =
      case eqParts (concl th) of
          SOME (a, b) => (a, b)
        | NONE => raise EqSubstError "expected an equation"

    fun lhs_rhs_iff (th: Thm) : Truth.Expression * Truth.Expression =
      case concl th of
          EInject (HP (TpIff (a, b))) => (a, b)
        | _ => raise EqSubstError "expected an equivalence"

    fun eq_refl (env: env) (t: Class.Expression) : Thm =
      weak_g env (DefGen.inst_all thm_eq_refl [t])

    fun eq_sym (env: env) (th: Thm) : Thm =
      let val (s, t) = lhs_rhs_eq th
      in MP th (weak_g env (DefGen.inst_all thm_eq_sym [s, t])) end

    fun eq_trans (env: env) (th1: Thm) (th2: Thm) : Thm =
      let
        val (s, t) = lhs_rhs_eq th1
        val (_, u) = lhs_rhs_eq th2
      in
        MP (AndR th1 th2) (weak_g env (DefGen.inst_all thm_eq_trans [s, t, u]))
      end

    fun iff_refl (env: env) (p: Truth.Expression) : Thm =
      let val th = weak_g env (ImplR (Ident Fau p)) in DefGen.iff_intro th th end

    fun iff_sym (th: Thm) : Thm =
      DefGen.iff_intro (iff_elim_left_I th) (iff_elim_right_I th)

    (* ---------- propositional congruence steps (one direction each) ---------- *)

    fun numbered xs = ListPair.zip (List.tabulate (length xs, fn i => i), xs)

    (* gl |- pi --> pi' for each i   ==>   gl |- (p1 /\ ... /\ pn) --> (p1' /\ ... /\ pn'),  n >= 1 *)
    fun conj_imp (env: env) ps (imps: Thm list) : Thm =
      let
        val gl = #gl env
        val h = Conj ps
        val hp = hyp h gl
      in
        ImplR (ConjR (List.map (fn (i, imp) => MP (and_elim_I (i + 1) hp) (lift [h] imp)) (numbered imps)))
      end

    (* gl |- pi --> pi' for each i   ==>   gl |- (p1 \/ ... \/ pn) --> (p1' \/ ... \/ pn'),  n >= 1 *)
    fun disj_imp (env: env) ps ps' (imps: Thm list) : Thm =
      let
        val gl = #gl env
        val codes = List.map Fm_EQuote ps'
        fun case_of (i, (p, imp)) =
          DisjR (List.take (codes, i)) (List.drop (codes, i + 1)) (MP (hyp p gl) (lift [p] imp))
      in
        ImplR (DisjL (List.map case_of (numbered (ListPair.zip (ps, imps)))))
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

    (* [WHY] The pedestal compares formulas syntactically (seq_kit.ML). Folding a definition
       whose bound variable is x into a statement that binds B (MapsInto)
       needs renaming: from (forall y'. b) this gives b2 = b[y/y'] and
         gl |- (forall y'. b) --> (forall y. b2),   gl |- (forall y. b2) --> (forall y'. b).
       The pedestal's ForaR refuses it when y is free in forall y'. b or in gl. *)
    fun alpha_fora (env: env) (y', ty) (b: Truth.Expression) (y: Variable) : Truth.Expression * Thm * Thm =
      let
        val gl = #gl env
        val h = Fora (TyVariable_id (y', ty)) b
        val th_b2 = inst (lo_class (EVar y)) (hyp h gl)
        val b2 = DefGen.concl th_b2
        val to = ImplR (ForaR (Fm_EQuote b2) y y ty th_b2)
        val h2 = Fora (TyVariable_id (y, ty)) b2
        val th_b = inst (lo_class (EVar y')) (hyp h2 gl)
        val back = ImplR (ForaR (Fm_EQuote b) y' y' ty th_b)
      in
        if DefGen.concl th_b = b then (b2, to, back)
        else raise EqSubstError "fcong: renaming a bound variable changed the formula"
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
                 CpSymbol (s, _, vals) =>
                   (case class_args vals of SOME cs => SOME ("CpSymbol:" ^ s, cs) | NONE => NONE)
               | _ => NONE)
        | _ => NONE

    fun pred_head (f: Truth.Expression) : (string * Class.Expression list) option =
      case f of
          EInject (HP hp) =>
            (case hp of
                 TpSymbol (s, _, vals) =>
                   (case class_args vals of SOME cs => SOME ("TpSymbol:" ^ s, cs) | NONE => NONE)
               | _ => NONE)
        | _ => NONE

    (* A cert is a plain class-operator (resp. predicate) definition when its
       unfolding quantifies exactly over its parameters. *)
    fun is_plain (cert: PedestalDefinitions.def_cert) : bool =
      PedestalDefinitions.def_arity cert = DefGen.unfold_arity cert
      handle _ => false

    fun def_lhs_tag (cert: PedestalDefinitions.def_cert) : string option =
      case #2 (DefGen.strip_fora (PedestalDefinitions.def_formula cert)) of
          f as EInject (HP (TpSymbol _)) =>
            (case eqParts f of
                 SOME (l, _) =>
                   if PedestalDefinitions.def_is_predicate cert then NONE
                   else Option.map #1 (class_head l)
               | NONE => NONE)
        | EInject (HP (TpIff (l, _))) =>
            if PedestalDefinitions.def_is_predicate cert then Option.map #1 (pred_head l) else NONE
        | _ => NONE

    (* [WHY] #8082: Precompute the (tag, cert) table once rather than scanning all registered
       definitions and reconstructing their formula ASTs on every recursive unfold_pair call.
       Library files loaded after this one (mktd1/theories/pure_graphs.mktd1) register further
       definitions, so a tag with no entry triggers one rebuild from the pedestal registry.
       Only certificates already admitted by PedestalDefinitions enter the table. *)
    fun compute_plain_certs_table () : (string * PedestalDefinitions.def_cert) list =
      List.mapPartial
        (fn nm =>
           let val c = PedestalDefinitions.lookup_cert nm in
             if is_plain c then
               case def_lhs_tag c of
                   SOME t => SOME (t, c)
                 | NONE => NONE
             else NONE
           end handle _ => NONE)
        (PedestalDefinitions.list_registered_names ())
    val plain_certs_table : (string * PedestalDefinitions.def_cert) list ref =
      ref (compute_plain_certs_table ())

    fun certs_for (tag: string) : PedestalDefinitions.def_cert list =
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
    fun fresh_vars_for (cert: PedestalDefinitions.def_cert) : Variable list =
      List.map (fn _ => DefGen.fresh_lvar ()) (PedestalDefinitions.def_vars cert)

    fun unfold_with (cert: PedestalDefinitions.def_cert) (vars: Variable list) (args: Class.Expression list) : Thm =
      DefGen.inst_all (Thm.PedestalDef cert vars) args

    val show_term_ref : (Class.Expression -> unit) ref = ref (fn _ => ())

    (* [WHY] Step budget for the tcong/fcong recursion.  Since if_cong (3.22a/b) the class
       conditional is no longer an immediate failure, so F(a) (def_value_at_arg, whose definiens
       CIF (exists s. <a,s> in F) THEN U{s | <a,s> in F} ELSE V FI mentions a and F twice) is
       unfolded and re-proved at every occurrence.  Nested F(a) terms (def_ord_mul_laws:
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
                                ^ " tcong/fcong calls) exhausted: nested CIF / F(a) unfolding")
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

    (* [WHY] Definitions use other definitions (Succ(a) for a u {a},
       FamEqOver(f, g, A) for forall x in A. f(x) = g(x)), and their proofs work with the expanded
       form. When only one side of a congruence has a defined head, or the heads differ, that
       side is unfolded alone: |- x = Dx  (resp.  |- x <-> Dx). *)
    fun unfold_single_vars (canonical: bool) (tag: string) (args: Class.Expression list) (lhs_of: Thm -> ''a) (x: ''a) : Thm =
      let
        fun vars_for c = if canonical then PedestalDefinitions.def_vars c else fresh_vars_for c
        fun try_certs [] = raise EqSubstError ("no registered definition unfolds head " ^ tag)
          | try_certs (c :: cs) =
              (let val u = unfold_with c (vars_for c) args
               in if lhs_of u = x then u else try_certs cs end
               handle EqSubstError m => raise EqSubstError m
                    | _ => try_certs cs)
      in
        try_certs (certs_for tag)
      end
    fun unfold_single tag args lhs_of x = unfold_single_vars false tag args lhs_of x

    (* The side to unfold alone: SOME true = the left side, SOME false = the right side.
       One side without a defined head: the other. Different heads: the side whose unfolding
       has the head of the other side (Succ(a) = a u {a}); otherwise NONE, as before. *)
    fun single_side (head: ''x -> (string * Class.Expression list) option) (lhs_of: Thm -> ''x)
                    (rhs_of: Thm -> ''x) (x: ''x) (y: ''x) : bool option =
      let
        fun unfolds_to (z: ''x) (tag': string) =
          case head z of
              SOME (tag, args) =>
                ((case head (rhs_of (unfold_single tag args lhs_of z)) of
                      SOME (t, _) => t = tag'
                    | NONE => false)
                 handle _ => false)
            | NONE => false
      in
        case (head x, head y) of
            (SOME (t1, _), SOME (t2, _)) =>
              if t1 = t2 then NONE
              else if unfolds_to x t2 then SOME true
              else if unfolds_to y t1 then SOME false
              else NONE
          | (SOME _, NONE) => SOME true
          | (NONE, SOME _) => SOME false
          | (NONE, NONE) => NONE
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
       argument twice: F(a) (def_value_at_arg) unfolds to CIF (exists s. <a,s> in F) THEN
       U{s | <a,s> in F} ELSE V FI, so in M(A, P(B, X)) the inner terms are re-proved once per
       occurrence at every level (def_ord_add_laws/MulLaws/ExpLaws exhausted the step budget).
       Instead, at a defined head  T(a1..an) = T(b1..bn)  the closed congruence lemma of T,
         |- forall X Y. (X1 = Y1) --> ... --> (Xn = Yn) --> (T(X) = T(Y))   (or <->),
       is proved ONCE (by unfolding, with its own step budget), cached, instantiated with
       a1..an b1..bn and discharged with one recursive  ai = bi  proof per argument.  The work
       is linear in the term.  Trust is unchanged: the lemma is an ordinary ThmWithPrf value
       built from existing rules, and every result is still re-checked by checkPipeline and
       slow_check.  A lemma that cannot be built (Kuratowski head, budget) is cached
       as NONE and the old unfolding route is used.
       A definition with more than six arguments has a lemma for each block of them instead (argument_blocks). *)
    val lemma_cache : (string * Thm option) list ref = ref []
    val lemma_in_progress : string list ref = ref []
    val lemma_builder : (PedestalDefinitions.def_cert -> int list -> Thm) ref =
      ref (fn _ => fn _ => raise EqSubstError "lemma_builder not initialised")

    (* The places of the n arguments, counted from 0, in blocks: a congruence lemma changes the arguments of one block, and the
       others stay. Up to six arguments are one block.
       [WHY] A lemma for all arguments at once has 24 n + 9 symbols, which is more than the 160 of a statement for n > 6
       (tools/check_statement_sizes.py); with k equations it has 10 n + 14 k + 9. *)
    fun argument_blocks (n: int) : int list list =
      let
        fun fits k = 10 * n + 14 * k + 9 <= 160
        fun largest parts = (n + parts - 1) div parts
        fun fewest parts = if largest parts <= 1 orelse fits (largest parts) then parts else fewest (parts + 1)
        fun cut from = if from >= n then []
                       else let val k = Int.min (largest (fewest 1), n - from)
                            in List.tabulate (k, fn i => from + i) :: cut (from + k) end
      in cut 0 end
    (* the places of an argument list, with the values of ys there *)
    fun at_places (places: int list) (ys: ''a list) (xs: ''a list) : ''a list =
      List.tabulate (List.length xs, fn i => List.nth (if List.exists (fn j => j = i) places then ys else xs, i))
    fun values_at (places: int list) (xs: 'a list) : 'a list = List.map (fn i => List.nth (xs, i)) places

    (* the lemma of the given block: lem_<def>_congruence, or lem_<def>_1_congruence, ... if there are several blocks *)
    fun cong_lemma (cert: PedestalDefinitions.def_cert) (block: int) : Thm option =
      let
        val nm = PedestalDefinitions.def_name cert
        val blocks = argument_blocks (PedestalDefinitions.def_arity cert)
        val label = DefGen.lemma_name nm (case blocks of [_] => "congruence" | _ => Int.toString (block + 1) ^ "_congruence")
      in
        case List.find (fn (l, _) => l = label) (!lemma_cache) of
            SOME (_, r) => r
          | NONE =>
              if List.exists (fn n => n = nm) (!lemma_in_progress) then NONE
              else
                let
                  val saved = !congruence_fuel
                  val _ = lemma_in_progress := nm :: !lemma_in_progress
                  val built = (SOME (!lemma_builder cert (List.nth (blocks, block))))
                              handle Thread.Thread.Interrupt => raise Thread.Thread.Interrupt | _ => NONE
                  (* [WHY] A congruence lemma exists in the library only if a
                     proof needs it. It is registered (DefGen.verify: checkPipeline + slow_check)
                     when it is first built here, not for every definition in advance; the
                     exhaustive pass (def_generators_apply.ML) runs only in the gate. *)
                  (* [WHY] #8448: the cache holds the named lemma (its proof a citation), so every
                     use cites lem_<def>_congruence; caching the built theorem copied its whole
                     derivation into each use (lem_mark_congruence 35 times, MKTD1A_PROOF_REPETITIONS). *)
                  val named = case built of
                              SOME th => SOME (if List.exists (fn (l, _) => l = label) (DefGen.lemmas ())
                                               then Thm.name_theorem label th
                                               else DefGen.verify label th)
                            | NONE => NONE
                  val r = named
                  val _ = lemma_in_progress := List.filter (fn n => n <> nm) (!lemma_in_progress)
                  val _ = congruence_fuel := saved
                  val _ = lemma_cache := (label, r) :: !lemma_cache
                in r end
      end

    fun strip_impls (0 : int) (f: Truth.Expression) : Truth.Expression option = SOME f
      | strip_impls n (EInject (HP (TpImpl (_, b)))) = strip_impls (n - 1) b
      | strip_impls _ _ = NONE

    (* The instances of the cached lemmas that lead from T(a1..an) to T(b1..bn), one for each block with an argument that
       changes, each with the two sides of its equations:
         |- (ai = bi) --> ... --> T(b1..bh, ai.., aj..an) = T(b1..bh, bi.., aj..an)   (or <->), for the block i..j-1.
       goal: what the whole chain says; a definition with one block has to give it at once. *)
    fun lemma_instances (tag: string) (a1: Class.Expression list, a2: Class.Expression list)
                        (goal: Truth.Expression) : (Thm * Class.Expression list * Class.Expression list) list option =
      let
        val n = List.length a1
        val blocks = argument_blocks n
        fun instance c (block, places) from =
          Option.map (fn lem => (DefGen.inst_all lem (from @ values_at places a2), values_at places a1, values_at places a2)) (cong_lemma c block)
        fun chain _ [] _ = SOME []
          | chain c ((block, places) :: rest) from =
              if values_at places a1 = values_at places a2 then chain c rest from
              else case instance c (block, places) from of
                       NONE => NONE
                     | SOME th => Option.map (fn ths => th :: ths) (chain c rest (at_places places a2 from))
        fun fits [(th, xs, _)] = List.length blocks > 1 orelse strip_impls (List.length xs) (concl th) = SOME goal
          | fits ths = not (null ths)
        fun try [] = NONE
          | try (c :: cs) =
              if PedestalDefinitions.def_arity c <> n orelse List.length a2 <> n then try cs
              else
                (case chain c (ListPair.zip (List.tabulate (List.length blocks, fn i => i), blocks)) a1 of
                     SOME ths => if fits ths then SOME ths else try cs
                   | NONE => try cs)
                handle Thread.Thread.Interrupt => raise Thread.Thread.Interrupt | _ => try cs
      in
        try (certs_for tag)
      end

    val subclass_cert = def_subclass_cert
    val classeq_cert = def_classeq_cert

    (* ---------- the parallel recursion ---------- *)

    (* [WHY] fcong returns the two implications (G |- p --> q, G |- q --> p) separately
       instead of one equivalence.  Building an equivalence at every node and splitting it
       again embeds each child proof in both directions, so proof size grows like
       2^(nesting depth) (observed: def_card_less did not finish in 5 minutes).  With
       directional results each parent direction uses each child direction once. *)

    fun imp_refl (env: env) (p: Truth.Expression) : Thm = weak_g env (ImplR (Ident Fau p))

    fun split_iff (th: Thm) : Thm * Thm = (iff_elim_right_I th, iff_elim_left_I th)

    fun fcong (env: env) (p: Truth.Expression) (q: Truth.Expression) : Thm * Thm =
      if (burn (); p = q) then let val r = imp_refl env p in (r, r) end
      else
        case (p, q) of
            (ESubst (phi, EInject (HLO (VClass t)), x), _) =>
              let
                val s = weak_g env (Thm.SigmaAx phi t x)
                val (sf, sr) = split_iff s
                val (f, r) = fcong env (#2 (lhs_rhs_iff s)) q
              in (DefGen.impl_trans sf f, DefGen.impl_trans r sr) end
          | (_, ESubst (phi, EInject (HLO (VClass t)), x)) =>
              let
                val s = weak_g env (Thm.SigmaAx phi t x)
                val (sf, sr) = split_iff s
                val (f, r) = fcong env p (#2 (lhs_rhs_iff s))
              in (DefGen.impl_trans f sr, DefGen.impl_trans sf r) end
          | (EInject (HP hp), EInject (HP hq)) =>
              (case (hp, hq) of
                   (TpNeg a, TpNeg b) =>
                     let val (f, r) = fcong env a b in
                       (neg_imp env a b r, neg_imp env b a f)
                     end
                 | (TpConj ps, TpConj qs) =>
                     let val (forth, back) = members_cong env ps qs in (conj_imp env ps forth, conj_imp env qs back) end
                 | (TpDisj ps, TpDisj qs) =>
                     let val (forth, back) = members_cong env ps qs in (disj_imp env ps qs forth, disj_imp env qs ps back) end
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
                     if ty = ty' andalso ty = TClass then
                       let
                         fun via_fresh () =
                           let
                             val gl = #gl env
                             val w = DefGen.fresh_var ()
                             val th_aw = inst (lo_class (EVar w)) (hyp p gl)
                             val th_bw = inst (lo_class (EVar w)) (hyp q gl)
                             val (f, r) = fcong env (DefGen.concl th_aw) (DefGen.concl th_bw)
                           in
                             (ImplR (ForaR (Fm_EQuote b) w y' TClass (MP th_aw (lift [p] f))),
                              ImplR (ForaR (Fm_EQuote a) w y TClass (MP th_bw (lift [q] r))))
                           end
                       in
                         if y = y' then
                           (let val (f, r) = fcong env a b in
                              (fora_imp env (y, ty) a b f, fora_imp env (y, ty) b a r)
                            end handle EqSubstError m => raise EqSubstError m | _ => via_fresh ())
                         else via_fresh ()
                       end
                     else raise EqSubstError "fcong: forall binders are not of type Class"
                 | (TpExis (Fm_TyBound_id (TyBound_id (TyVariable_id (y, ty), a))),
                    TpExis (Fm_TyBound_id (TyBound_id (TyVariable_id (y', ty'), b)))) =>
                     if ty = ty' andalso ty = TClass then
                       let
                         fun via_fresh () =
                           let
                             val gl = #gl env
                             val w = DefGen.fresh_var ()
                             val lw = lo_class (EVar w)
                             val aw = case Truth_Expression_subst lw Nat.zero y a of
                                          SOME f => f | NONE => raise EqSubstError "fcong: exists subst a"
                             val bw = case Truth_Expression_subst lw Nat.zero y' b of
                                          SOME f => f | NONE => raise EqSubstError "fcong: exists subst b"
                             val (f, r) = fcong env aw bw
                             val th_bw = MP (hyp aw gl) (lift [aw] f)
                             val th_aw = MP (hyp bw gl) (lift [bw] r)
                           in
                             (ImplR (ExisL (Fm_EQuote a) w y TClass (ExisR (Fm_EQuote b) lw y' th_bw)),
                              ImplR (ExisL (Fm_EQuote b) w y' TClass (ExisR (Fm_EQuote a) lw y th_aw)))
                           end
                       in
                         if y = y' then
                           (let val (f, r) = fcong env a b in
                              (exis_imp env (y, ty) a b f, exis_imp env (y, ty) b a r)
                            end handle EqSubstError m => raise EqSubstError m | _ => via_fresh ())
                         else via_fresh ()
                       end
                     else raise EqSubstError "fcong: exists binders are not of type Class"
                 (* [WHY] D11 option 2: a defined formula binder is unfolded by its binder
                    definition (rule BinderDef), with fresh auxiliary variables *)
                 | (TpBinder (n, Fm_TyBound_id (TyBound_id (TyVariable_id (y, ty), a))),
                    TpBinder (n', Fm_TyBound_id (TyBound_id (TyVariable_id (y', ty'), b)))) =>
                     (case PedestalDefinitions.binder_definition_of_symbol n of
                          SOME d =>
                            if n = n' andalso ty = ty' andalso ty = TClass then
                              let
                                val ws = List.map (fn _ => DefGen.fresh_var ()) (#2 (PedestalDefinitions.binder_vars d))
                              in
                                def_pair_cong env (Thm.BinderDef d y a ws) (Thm.BinderDef d y' b ws)
                              end
                            else raise EqSubstError "fcong: binders differ or are not of type Class"
                        | NONE => raise EqSubstError "fcong: unregistered binder symbol")
                 | (TpIn (s, t), TpIn (s', t')) => in_cong env (s, t) (s', t')
                 | _ =>
                     (* [WHY] Equality keeps its short proof by symmetry and transitivity; since D3
                        it is the defined symbol Eq, recognised by eqParts. *)
                     (case (eqParts p, eqParts q) of
                          (SOME st, SOME st') => eq_atom_cong env st st'
                        | _ => pred_cong env p q))
          | _ => (!show_fm_ref p; !show_fm_ref q; raise EqSubstError "fcong: unsupported formula node")

    (* the implications of the members, p --> q and q --> p; lists of different lengths are different formulas *)
    and members_cong (env: env) (ps: Truth.Expression list) (qs: Truth.Expression list) : Thm list * Thm list =
      if length ps <> length qs then raise EqSubstError "fcong: lists of different lengths"
      else ListPair.unzip (ListPair.map (fn (p, q) => fcong env p q) (ps, qs))

    (* p <-> Dp,  q <-> Dq  (definitional),  Dp ~ Dq  (recursive) *)
    (* G |- lemma-instance with its argument equations discharged *)
    and discharge_args (env: env) (lem: Thm, a1: Class.Expression list, a2: Class.Expression list) : Thm =
      ListPair.foldl (fn (x, y, th) => MP (tcong env x y) th) (weak_g env lem) (a1, a2)

    and lemma_route_tm (env: env) (s: Class.Expression) (t: Class.Expression) : Thm option =
      case (class_head s, class_head t) of
          (SOME (tag, a1), SOME (tag', a2)) =>
            if tag = tag' then
              Option.map (fn lems => let val ths = List.map (discharge_args env) lems
                                       val th = List.foldl (fn (th, so_far) => eq_trans env so_far th) (hd ths) (tl ths)
                                     in if concl th = Eq s t then th else raise EqSubstError "congruence lemmas with another conclusion" end)
                         (lemma_instances tag (a1, a2) (Eq s t))
            else NONE
        | _ => NONE

    (* [WHY] A predicate is related by its named lemma too, or by unfolding if it has none: with unfolding alone the
       proof for a class given by a predicate with many clauses (SubstitutionPairs) had 8,334 steps. The lemma fails where the
       definiens has a part that is the same on both sides only for the given arguments (def_transfinite_recursion_graph). *)
    and lemma_route_fm (env: env) (p: Truth.Expression) (q: Truth.Expression) : (Thm * Thm) option =
      case (pred_head p, pred_head q) of
          (SOME (tag, a1), SOME (tag', a2)) =>
            if tag = tag' then
              Option.map (fn lems =>
                           let
                             val ths = List.map (discharge_args env) lems
                             val _ = (#1 (lhs_rhs_iff (hd ths)) = p andalso #2 (lhs_rhs_iff (List.last ths)) = q)
                                     orelse raise EqSubstError "congruence lemmas with another conclusion"
                             fun join ((f, r), (so_far, back)) = (DefGen.impl_trans so_far f, DefGen.impl_trans r back)
                             val both = List.map split_iff ths
                           in List.foldl join (hd both) (tl both) end)
                         (lemma_instances tag (a1, a2) (EInject (HP (TpIff (p, q)))))
            else NONE
        | _ => NONE

    and pred_cong (env: env) (p: Truth.Expression) (q: Truth.Expression) : Thm * Thm =
      case single_side pred_head (fn th => #1 (lhs_rhs_iff th)) (fn th => #2 (lhs_rhs_iff th)) p q of
          SOME true =>
            let
              val (tag, args) = valOf (pred_head p)
              val up0 = unfold_single_vars true tag args (fn th => #1 (lhs_rhs_iff th)) p
                        handle _ => unfold_single_vars false tag args (fn th => #1 (lhs_rhs_iff th)) p
              val up = weak_g env up0
              val (up_f, up_r) = split_iff up
              val (f, r) = fcong env (#2 (lhs_rhs_iff up)) q
            in
              (DefGen.impl_trans up_f f, DefGen.impl_trans r up_r)
            end
        | SOME false => let val (f, r) = pred_cong env q p in (r, f) end
        | NONE =>
            case (lemma_route_fm env p q handle EqSubstError _ => NONE) of
                SOME both => both
              | NONE => let val (up0, uq0) = unfold_pred_pair p q in def_pair_cong env up0 uq0 end

    (* from closed  |- p <-> Dp  and  |- q <-> Dq,  the two directions of  G |- p <-> q
       by recursion on  Dp ~ Dq  (defined predicates, and ! / exists! via BinderDef,
       ticket #8094) *)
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
       def_class_eq down to membership). *)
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
        (* s in t <-> s' in t *)
        val th1 =
          if s = s' then NONE
          else
            let
              val e = tcong env s s'
              val ax = DefGen.right_in_sound_at (s, s')
            in SOME (split_iff (inst (lo_class t) (MP e (weak_g env ax)))) end
        (* s' in t <-> s' in t' *)
        val th2 =
          if t = t' then NONE
          else
            let
              val e = tcong env t t'
              val ax = DefGen.left_in_sound_at (t, t')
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
            (ESubst (a, EInject (HLO (VClass u)), x), _) =>
              let val eq0 = weak_g env (Thm.SigmaClassAx a u x)
              in eq_trans env eq0 (tcong env (#2 (lhs_rhs_eq eq0)) t) end
          | (_, ESubst (b, EInject (HLO (VClass u)), x)) =>
              let val eq0 = weak_g env (Thm.SigmaClassAx b u x)
              in eq_trans env (tcong env s (#2 (lhs_rhs_eq eq0))) (eq_sym env eq0) end
          | (EInject (HC (CpKappa fb1)), EInject (HC (CpKappa fb2))) => let val b1 = fb1 val b2 = fb2 in
              kappa_cong env (s, b1) (t, b2) end
          | (EIf (p, a, b), EIf (p', a', b')) => if_cong env (p, a, b) (p', a', b')
          | _ =>
            (* [WHY] fall back to unfolding when an argument pair is not provable on its
               own (e.g. it hides an exists! node that unfolding makes syntactically equal) *)
            case (lemma_route_tm env s t handle EqSubstError _ => NONE) of
                SOME th => th
              | NONE =>
              case single_side class_head (fn th => #1 (lhs_rhs_eq th)) (fn th => #2 (lhs_rhs_eq th)) s t of
                  SOME true =>
                    let
                      val (tag, args) = valOf (class_head s)
                      val us0 = unfold_single_vars true tag args (fn th => #1 (lhs_rhs_eq th)) s
                                handle _ => unfold_single_vars false tag args (fn th => #1 (lhs_rhs_eq th)) s
                      val us = weak_g env us0
                    in
                      eq_trans env us (tcong env (#2 (lhs_rhs_eq us)) t)
                    end
                | SOME false => eq_sym env (tcong env t s)
                | NONE =>
              let
                val (us0, ut0) = unfold_class_pair s t
                val us = weak_g env us0
                val ut = weak_g env ut0
                val mid = tcong env (#2 (lhs_rhs_eq us)) (#2 (lhs_rhs_eq ut))
              in
                eq_trans env us (eq_trans env mid (eq_sym env ut))
              end

    (* G |- (CIF p THEN a ELSE b FI) = (CIF p' THEN a' ELSE b' FI)
       by cases on  p \/ ~p  (A12), using the conditional laws (CondFromCompr.if_true / if_false, derived from IfDef) in each branch. *)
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
            val e1 = MP hp (weak_g envp (CondFromCompr.if_true p a b))
            val e2 = MP hp' (weak_g envp (CondFromCompr.if_true p' a' b'))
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
            val e1 = MP hn (weak_g envn (CondFromCompr.if_false p a b))
            val e2 = MP hn' (weak_g envn (CondFromCompr.if_false p' a' b'))
          in
            eq_trans envn e1 (eq_trans envn (lift [np] eb) (eq_sym envn e2))
          end
      in
        MP (A12 (ctx_l gl) p) (ImplR (OrL case_t case_f))
      end

    (* G |- { w | psi } = { w' | psi' }   by extensionality *)
    and kappa_cong (env: env) (k1, b1) (k2, b2) : Thm =
      let
        fun binder (Fm_TyBound_id (TyBound_id (TyVariable_id (w, _), _))) = w
        (* |- (a in K) <-> ((a set) /\ psi[a/w]) *)
        fun compr_at a (b: Fm_TyBound_t) =
          inst (lo_class (EVar a)) (DefGen.close_forall_direct (binder b) (ComprIff b))
        fun sub_var th =
          case #2 (lhs_rhs_iff th) of
              EInject (HP (TpFora (Fm_TyBound_id (TyBound_id (TyVariable_id (a, _), _))))) => a
            | _ => raise EqSubstError "kappa_cong: unexpected def_subclass shape"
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
                    EInject (HA (ApStmt (_, EInject (HX (XCtx l)), _))) => List.map Fm_Unquote l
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
         |- forall X1..Xn Y1..Yn. (X1 = Y1) --> ... --> (Xn = Yn) --> (P(X) <-> P(Y))
       places: the arguments that change; ys has a variable for each of them, and the others are the same on both sides. *)
    fun congruence_closed (cert: PedestalDefinitions.def_cert) (places: int list) (xs: Variable list) (ys: Variable list) : Thm =
      let
        val name = PedestalDefinitions.def_name cert
        val n = PedestalDefinitions.def_arity cert
        val _ = congruence_fuel := 0
        val _ =
          if not (is_plain cert) orelse def_lhs_tag cert = NONE then raise EqSubstError ("congruence " ^ name ^ ": not a plain definition")
          else if n = 0 then raise EqSubstError ("congruence " ^ name ^ ": nullary")
          else if List.length xs <> n orelse List.length ys <> List.length places then
            raise EqSubstError ("congruence " ^ name ^ ": wrong number of variables")
          else ()
        val eq_fms = ListPair.map (fn (x, y) => Eq (EVar x) (EVar y)) (values_at places xs, ys)
        (* the arguments of the right side *)
        val zs = List.tabulate (n, fn i => case List.find (fn (place, _) => place = i) (ListPair.zip (places, ys)) of
                                               SOME (_, y) => y
                                             | NONE => List.nth (xs, i))
        val gl = List.rev eq_fms
        fun hyp_at i =
          let val e = List.nth (gl, i)
          in Thm.alias "hypothesis" (fn _ => Weak (ctx_l (List.take (gl, i))) (InCtx (ctx_l (List.drop (gl, i + 1))) (Ident Fau e))) [] end
        val env = mk_env (List.tabulate (List.length places, hyp_at))
        (* [WHY] the head being proved must be unfolded, not answered from its own lemma *)
        val _ = lemma_in_progress := name :: !lemma_in_progress
        val ux = DefGen.unfold cert (List.map EVar xs)
        val uy = DefGen.unfold cert (List.map EVar zs)
        fun pop () = lemma_in_progress := List.filter (fn m => m <> name) (!lemma_in_progress)
        val body =
          (if PedestalDefinitions.def_is_predicate cert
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
    fun is_congruence_candidate (cert: PedestalDefinitions.def_cert) : bool =
      is_plain cert andalso PedestalDefinitions.def_arity cert > 0 andalso def_lhs_tag cert <> NONE

    fun congruence_at (cert: PedestalDefinitions.def_cert) (places: int list) : Thm =
      let
        val n = PedestalDefinitions.def_arity cert
        val k = List.length places
        val xs = List.map (fn v => v) (List.take (PedestalDefinitions.def_vars cert, n))
        val pool = List.map zero_name ["P", "Q", "R", "S", "T", "U", "W", "Y", "Z", "M", "N"]
        val avail = List.filter (fn v => not (List.exists (fn x => x = v) xs)) pool
      in
        congruence_closed cert places xs (List.take (avail, k))
        handle EqSubstError m => raise EqSubstError m
             | _ => congruence_closed cert places xs (List.tabulate (k, fn _ => DefGen.fresh_var ()))
      end
    (* the congruence in all arguments at once, also of a definition with several blocks *)
    fun congruence_thm (cert: PedestalDefinitions.def_cert) : Thm =
      congruence_at cert (List.tabulate (PedestalDefinitions.def_arity cert, fn i => i))

    val _ = lemma_builder := congruence_at

    (* Rewrite class subterms of a definiens: hook t = SOME t' replaces t by t' (then t' is
       traversed); NONE descends. The syntax of PedestalDefinitions.rename_class / rename_truth. *)
    fun map_terms_class (hooks as (hook: Class.Expression -> Class.Expression option, _)) (t: Class.Expression) : Class.Expression =
      case hook t of
          SOME t' => map_terms_class hooks t'
        | NONE =>
      case t of
          EVar _ => t
        | EInject (HC hc) => EInject (HC
            (case hc of
                 CpKappa (Fm_TyBound_id (TyBound_id (tv, phi))) =>
                   CpKappa (Fm_TyBound_id (TyBound_id (tv, map_terms_truth hooks phi)))
               | CpEps (Fm_TyBound_id (TyBound_id (tv, phi))) =>
                   CpEps (Fm_TyBound_id (TyBound_id (tv, map_terms_truth hooks phi)))
               | CpEpsClass (Fm_TyBound_id (TyBound_id (tv, phi))) =>
                   CpEpsClass (Fm_TyBound_id (TyBound_id (tv, map_terms_truth hooks phi)))
               | CpSymbol (name, flag, args) => CpSymbol (name, flag, List.map (map_terms_value hooks) args)
               | CpBinder (name, Fm_TyBound_id (TyBound_id (tv, phi))) =>
                   CpBinder (name, Fm_TyBound_id (TyBound_id (tv, map_terms_truth hooks phi)))
               | other => other))
        | EIf (p, a, b) => EIf (map_terms_truth hooks p, map_terms_class hooks a, map_terms_class hooks b)
        | _ => t

    and map_terms_truth (hooks as (_, phook: Truth.Expression -> Truth.Expression option)) (f: Truth.Expression) : Truth.Expression =
      case phook f of
          SOME f' => map_terms_truth hooks f'
        | NONE =>
      case f of
          EInject (HP hp) => EInject (HP
            (case hp of
                 TpNeg p => TpNeg (map_terms_truth hooks p)
               | TpImpl (p, q) => TpImpl (map_terms_truth hooks p, map_terms_truth hooks q)
               | TpIff (p, q) => TpIff (map_terms_truth hooks p, map_terms_truth hooks q)
               | TpConj ps => TpConj (List.map (map_terms_truth hooks) ps)
               | TpDisj ps => TpDisj (List.map (map_terms_truth hooks) ps)
               | TpFora (Fm_TyBound_id (TyBound_id (tv, p))) =>
                   TpFora (Fm_TyBound_id (TyBound_id (tv, map_terms_truth hooks p)))
               | TpExis (Fm_TyBound_id (TyBound_id (tv, p))) =>
                   TpExis (Fm_TyBound_id (TyBound_id (tv, map_terms_truth hooks p)))
               | TpBinder (name, Fm_TyBound_id (TyBound_id (tv, p))) =>
                   TpBinder (name, Fm_TyBound_id (TyBound_id (tv, map_terms_truth hooks p)))
               | TpIn (a, b) => TpIn (map_terms_class hooks a, map_terms_class hooks b)
               | TpSymbol (name, flag, args) => TpSymbol (name, flag, List.map (map_terms_value hooks) args)
               | other => other))
        | EIf (p, q, r) => EIf (map_terms_truth hooks p, map_terms_truth hooks q, map_terms_truth hooks r)
        | _ => f

    and map_terms_value hooks value =
      case value of
          EInject (HLO (VClass c)) => EInject (HLO (VClass (map_terms_class hooks c)))
        | EInject (HLO (VTruth p)) => EInject (HLO (VTruth (map_terms_truth hooks p)))
        | other => other


    fun map_classes_class hook = map_terms_class (hook, fn _ => NONE)
    fun map_classes_truth hook = map_terms_truth (hook, fn _ => NONE)

    (* ---------- abbreviations inside definitions ---------- *)

    (* definitions whose left side is expanded by expand_fm / expand_tm (Succ, TotalOn, ...) *)
    val abbreviations : PedestalDefinitions.def_cert list ref = ref []
    (* definitions whose unfolding (DefGen.unfold) is given with abbreviations expanded *)
    val expanded_on_unfold : string list ref = ref []
    val expanded_cache : ((string * Variable list) * Thm) list ref = ref []

    (* the definiens of an abbreviation at args: with its own bound names when they are not
       free in args (so that the expanded body reads as written by hand), else fresh ones *)
    fun abbreviation_body (c: PedestalDefinitions.def_cert) (args: Class.Expression list) : Thm =
      unfold_with c (PedestalDefinitions.def_vars c) args
      handle _ => unfold_with c (fresh_vars_for c) args

    fun find_abbreviation (tag: string) : PedestalDefinitions.def_cert option =
      List.find (fn c => def_lhs_tag c = SOME tag) (!abbreviations)

    (* closed equations |- c = d: an expansion writes d for c, and the congruences behind
       def_expanded and restate may use them (set1 = {0}) *)
    val proof_forms : Thm list ref = ref []
    fun register_proof_form (th: Thm) : unit = proof_forms := !proof_forms @ [th]
    fun proof_env () = mk_env (!proof_forms)

    fun expand_hook (t: Class.Expression) : Class.Expression option =
      case List.find (fn th => #1 (lhs_rhs_eq th) = t) (!proof_forms) of
          SOME th => SOME (#2 (lhs_rhs_eq th))
        | NONE =>
      case class_head t of
          SOME (tag, args) =>
            Option.map (fn c => #2 (lhs_rhs_eq (abbreviation_body c args))) (find_abbreviation tag)
        | NONE => NONE

    fun expand_phook (f: Truth.Expression) : Truth.Expression option =
      case pred_head f of
          SOME (tag, args) =>
            Option.map (fn c => #2 (lhs_rhs_iff (abbreviation_body c args))) (find_abbreviation tag)
        | NONE => NONE

    fun expand_fm (f: Truth.Expression) : Truth.Expression = map_terms_truth (expand_hook, expand_phook) f
    fun expand_tm (t: Class.Expression) : Class.Expression = map_terms_class (expand_hook, expand_phook) t

    (* |- forall X. lhs(X) <-> expand(rhs(X))   (resp. = for a class definition),
       for the variables vars of Thm.PedestalDef cert vars *)
    fun def_expanded (cert: PedestalDefinitions.def_cert) (vars: Variable list) : Thm =
      let
        val th = Thm.PedestalDef cert vars
        val (xs, _) = DefGen.strip_fora (DefGen.concl th)
        val xs = List.take (xs, DefGen.unfold_arity cert)
        val th0 = DefGen.inst_all th (List.map EVar xs)
        val _ = congruence_fuel := 0
        val env = proof_env ()
        val body =
          if PedestalDefinitions.def_is_predicate cert then
            let
              val (l, r) = lhs_rhs_iff th0
              val r' = expand_fm r
            in
              if r' = r then th0
              else
                let val (f, b) = fcong env r r'
                in DefGen.iff_intro (DefGen.impl_trans (iff_elim_right_I th0) f)
                                    (DefGen.impl_trans b (iff_elim_left_I th0)) end
            end
          else
            let
              val (_, r) = lhs_rhs_eq th0
              val r' = expand_tm r
            in
              if r' = r then th0 else eq_trans env th0 (tcong env r r')
            end
      in
        DefGen.close_foralls xs body
      end

    val expanded_pool : (string * Variable list list) list ref = ref []
    val expanded_counter : int ref = ref 0

    fun expanded_cached (cert: PedestalDefinitions.def_cert) (vars: Variable list) : Thm =
      let
        val nm = PedestalDefinitions.def_name cert
        val key = (nm, vars)
      in
        case List.find (fn (k, _) => k = key) (!expanded_cache) of
            SOME (_, th) => th
          | NONE =>
              let
                val base_label = DefGen.lemma_name nm "expanded"
                val label =
                  if vars = PedestalDefinitions.def_vars cert
                     andalso not (List.exists (fn (l, _) => l = base_label) (DefGen.lemmas ()))
                  then base_label
                  else (expanded_counter := !expanded_counter + 1;
                        base_label ^ "_" ^ Int.toString (!expanded_counter))
                (* [WHY] #8221: name the expanded definition once via DefGen.verify so every
                   unfolding cites the NamedThm instead of copying its congruence proof tree. *)
                val th = DefGen.verify label (def_expanded cert vars)
              in
                expanded_cache := (key, th) :: !expanded_cache; th
              end
      end

    fun expanded_inst (cert: PedestalDefinitions.def_cert) (args: Class.Expression list) : Thm =
      let
        val nm = PedestalDefinitions.def_name cert
        val canon = PedestalDefinitions.def_vars cert
        val variants =
          case List.find (fn (n, _) => n = nm) (!expanded_pool) of
              SOME (_, vs) => vs
            | NONE => [canon]
        fun try_list [] =
              let
                val fresh_vs = List.map (fn _ => DefGen.fresh_lvar ()) canon
                val others = List.filter (fn (n, _) => n <> nm) (!expanded_pool)
                val _ = expanded_pool := (nm, variants @ [fresh_vs]) :: others
              in
                DefGen.inst_all (expanded_cached cert fresh_vs) args
              end
          | try_list (vs :: rest) =
              (DefGen.inst_all (expanded_cached cert vs) args
               handle _ => try_list rest)
      in
        try_list variants
      end

    fun register_abbreviation (cert: PedestalDefinitions.def_cert) : unit =
      abbreviations := !abbreviations @ [cert]

    fun expand_on_unfold (cert: PedestalDefinitions.def_cert) : unit =
      expanded_on_unfold := PedestalDefinitions.def_name cert :: !expanded_on_unfold

    (* |- new  from  |- old, when new is old with some subformulas folded into defined symbols
       (FamEq, RecursionLaw, ...) or unfolded: |- new <-> old by congruence. *)
    fun restate (new: Truth.Expression) (old: Thm) : Thm =
      let val _ = congruence_fuel := 0
          val (_, back) = fcong (proof_env ()) new (DefGen.concl old)
      in MP old back end

    (* fm with each subformula g for which hook g = SOME g' replaced by g' (outermost first;
       connectives and quantifiers only: enough to fold an abbreviation into a statement) *)
    fun rewrite_fm (hook: Truth.Expression -> Truth.Expression option) (fm: Truth.Expression) : Truth.Expression =
      case hook fm of
          SOME g => g
        | NONE =>
        let val r = rewrite_fm hook
            fun rb (Fm_TyBound_id (TyBound_id (tv, b))) = Fm_TyBound_id (TyBound_id (tv, r b))
        in
          case fm of
              EInject (HP hp) => EInject (HP
                (case hp of
                     TpNeg a => TpNeg (r a)
                   | TpImpl (a, b) => TpImpl (r a, r b)
                   | TpIff (a, b) => TpIff (r a, r b)
                   | TpConj ps => TpConj (List.map r ps)
                   | TpDisj ps => TpDisj (List.map r ps)
                   | TpFora bd => TpFora (rb bd)
                   | TpExis bd => TpExis (rb bd)
                   | TpBinder (nm, bd) => TpBinder (nm, rb bd)
                   | other => other))
            | _ => fm
        end
    fun replace_fm (from: Truth.Expression, to: Truth.Expression) : Truth.Expression -> Truth.Expression =
      rewrite_fm (fn g => if g = from then SOME to else NONE)

    (* restate old with every class subterm t for which hook t = SOME t' written as t' *)
    fun fold_terms (hook: Class.Expression -> Class.Expression option) (old: Thm) : Thm =
      restate (map_terms_truth (hook, fn _ => NONE) (DefGen.concl old)) old

    (* restate old with every subformula rewritten by hook *)
    fun fold_with (hook: Truth.Expression -> Truth.Expression option) (old: Thm) : Thm =
      restate (rewrite_fm hook (DefGen.concl old)) old

    (* restate old with the subformula from written as to *)
    fun fold_into (from: Truth.Expression, to: Truth.Expression) (old: Thm) : Thm =
      restate (replace_fm (from, to) (DefGen.concl old)) old

    val _ = DefGen.unfold_hook := (fn cert => fn args =>
      if List.exists (fn n => n = PedestalDefinitions.def_name cert) (!expanded_on_unfold)
      then SOME (expanded_inst cert args) else NONE)
  end
end;

(* [WHY] Proofs work with a u {a}; the definitions say Succ(a). DefGen.unfold and EqSubst.expanded_cached give the unfolding with
   Succ expanded. It stands here, not in a library of its own, because a library that forgot it would unfold differently. *)
val () = EqSubst.register_abbreviation def_successor_cert;
val () = EqSubst.expand_on_unfold def_inductive_class_cert;
