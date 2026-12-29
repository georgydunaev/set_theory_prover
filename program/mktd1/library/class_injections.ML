(* Injectivity is stated with the at-most-one quantifier (def_injective):
     (F injective) <-> forall y. !x. ((x in Dom(F)) /\ (F(x) = y)),
   and a class-injection is an injective class-function (def_class_injection). Proofs use the
   value form: two arguments in the domain with equal values are equal. The two lemmas below
   translate between the forms; the helpers apply them to a given F. *)
local
  open GlobVar ThmWithPrf SeqKitBase
  (* SeqKit (mktd1/library/seq_kit.ML) loads later; its equality helpers, from mktd1/library/class_equality.ML *)
  val eq_sym_l = EqSubst.freshen thm_eq_sym
  val eq_trans_l = EqSubst.freshen thm_eq_trans
  fun eqSym th = let val (x, y) = dest_eq (concl th) in use (allE eq_sym_l [x, y]) th end
  fun eqTrans th1 th2 =
    let val (x, y) = dest_eq (concl th1) val (_, z) = dest_eq (concl th2)
    in use (allE eq_trans_l [x, y, z]) (andI th1 th2) end
  fun eqRefl gl t = lift gl (allE thm_eq_refl [t])
  val F = EVar vF
  val av = DefGen.fresh_var ()
  val bv = DefGen.fresh_var ()
  val a = EVar av and b = EVar bv
  fun value t = EInject (CHValOf (F, t))
  val dom = EInject (CHDom F)
  val injective = EInject (HPInjective F)
  (* ((a in Dom F) /\ (b in Dom F)) /\ (F(a) = F(b)) *)
  val sameValue = And (And (In a dom) (In b dom)) (Eq (value a) (value b))
  val valuesForm = Fora (TyVariable_id (av, TClass)) (Fora (TyVariable_id (bv, TClass))
                     (Impl sameValue (Eq a b)))

  (* The at-most-one statement for the value y, unfolded to forall x w ((P x /\ P w) -> x = w). *)
  fun preimages unfolded y =
    let
      val amo = allE unfolded [y]
      val (xv, phi) = case concl amo of
          EInject (HP (TpBinder ("AtMostOne", Fm_TyBound_id (TyBound_id (TyVariable_id (x, _), p))))) => (x, p)
        | _ => err "class_injections: at-most-one"
      val wv = DefGen.fresh_var ()
    in fwd (lift (gl_of amo) (Thm.BinderDef "def_at_most_one_binder" xv phi [wv])) amo end

  val values =
    let
      val g = [sameValue, injective]
      val h = hyp g sameValue
      val unfolded = fwd (unf def_injective_cert [F]) (hyp g injective)
      val atA = allE (preimages unfolded (value a)) [a, b]
      val left = andI (andE1 (andE1 h)) (eqRefl g (value a))
      val right = andI (andE2 (andE1 h)) (eqSym (andE2 h))
    in allI vF (impI (allI av (allI bv (impI (use atA (andI left right)))))) end

  fun dest_iff f = case f of EInject (HP (TpIff (l, r))) => (l, r) | _ => err "class_injections: dest_iff"
  fun dest_amo f = case f of
      EInject (HP (TpBinder ("AtMostOne", Fm_TyBound_id (TyBound_id (TyVariable_id (x, _), p))))) => (x, p)
    | _ => err "class_injections: at-most-one"

  (* The bound names come from the unfolded definitions themselves: the rules compare
     formulas syntactically, and DefGen.unfold renames bound variables. *)
  val fromValues =
    let
      val g0 = [valuesForm]
      val injIff = unf def_injective_cert [F]
      val (yv, amo) = dest_fora (#2 (dest_iff (concl injIff)))
      val (xv, phi) = dest_amo amo
      val wv = DefGen.fresh_var ()
      val amoDef = lift g0 (Thm.BinderDef "def_at_most_one_binder" xv phi [wv])
      val (_, r1) = dest_fora (#2 (dest_iff (concl amoDef)))
      val (_, r2) = dest_fora r1
      val both = #1 (dest_impl r2)
      val g = both :: g0
      val h = hyp g both
      val equal = eqTrans (andE2 (andE1 h)) (eqSym (andE2 (andE2 h)))
      val hit = andI (andI (andE1 (andE1 h)) (andE1 (andE2 h))) equal
      val xw = use (allE (hyp g valuesForm) [EVar xv, EVar wv]) hit
      val atY = bwd amoDef (allI xv (allI wv (impI xw)))
    in allI vF (impI (bwd (lift g0 injIff) (allI yv atY))) end
in
  val lem_injective_values = DefGen.verify "lem_injective_values" values
  val lem_injective_from_values = DefGen.verify "lem_injective_from_values" fromValues

  (* From (f injective): forall a b (((a in Dom f) /\ (b in Dom f)) /\ f(a) = f(b) -> a = b). *)
  fun injective_values f inj =
    use (allE (lift (gl_of inj) (EqSubst.freshen lem_injective_values)) [f]) inj
  (* The converse, from a theorem of that form (any names for the two bound variables). *)
  fun injective_from_values f th =
    let
      val inst = allE (lift (gl_of th) (EqSubst.freshen lem_injective_from_values)) [f]
      val (p, _) = dest_impl (concl inst)
      val (a', rest) = dest_fora p
      val (b', _) = dest_fora rest
    in use inst (allI a' (allI b' (allE th [EVar a', EVar b']))) end
  fun class_injection_parts f th = fwd (unf def_class_injection_cert [f]) th
  (* From (f class-injection): the value form of its injectivity. *)
  fun class_injection_values f th = injective_values f (andE2 (class_injection_parts f th))
  fun class_injection_function f th = andE1 (class_injection_parts f th)
  fun class_injection_intro f classFunction values =
    bwd (unf def_class_injection_cert [f]) (andI classFunction (injective_from_values f values))
end;
