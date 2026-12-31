(* Definitions for recursion on the ordinals.
      Restrict(F, A) = {z in F | pr1(z) in A}
      TransfiniteApprox(G, g):  g is a function, Dom(g) is in ON, and g(B) = G(Restrict(g, B)) for each B in Dom(g)
      TransfiniteRec(G) = the union of all approximations
    The proof takes four steps: two approximations agree where both are defined (theories/recursion_coherence.mktd1); approximations are sets
    included in the union (there too); the union satisfies F(A) = G(Restrict(F, A)) (there too); and
    it is unique (there too). theories/von_neumann_hierarchy.mktd1 applies it to the stages V(A). *)
use "mktd1/library/eq_subst.ML";
use "mktd1/library/class_definitions.ML";

fun eRestrict (F_t: Class.Expression, A_t: Class.Expression) : Class.Expression =
  EInject (HC (CpSymbol (
    "Restrict",
    false,
    [EInject (HLO (VClass F_t)), EInject (HLO (VClass A_t))]
  )));

fun ePr1 (z_t: Class.Expression) : Class.Expression =
  EInject (HC (CpSymbol ("pr1", false, [EInject (HLO (VClass z_t))])));

val def_domain_restriction_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
    open ThmWithPrf
  in
    PedestalDefinitions.new_class_definition {
      name = "def_domain_restriction",
      params = [vF, vA],
      extra_bound = [vz],
      lhs = fn [F_op, A_dom] => eRestrict (F_op, A_dom)
             | _ => raise (excErr "def_domain_restriction: arity mismatch"),
      rhs = fn [F_op, A_dom] => (fn [z] =>
        let
          val ez = EVar z
        in
          EInject (HC (CpKappa (ClassBound z (And (In ez F_op) (In (ePr1 ez) A_dom)))))
        end
       | _ => raise (excErr "def_domain_restriction: extra_bound mismatch"))
       | _ => raise (excErr "def_domain_restriction: params mismatch")
    }
  end;

(* [WHY] The recursion law "F(B) = G(Restrict(F, B)) for every B in A"
   is defined once here before def_transfinite_approximation so TransfiniteApprox(G, g),
   RecSolution(G, F), thm_transfinite_recursion_uniqueness and lem_recursion_values_unique
   all share it (one change in one place, AGENTS.md principle 7). *)
fun fmRecursionLaw (F_t: Class.Expression, G_t: Class.Expression, A_t: Class.Expression) : Truth.Expression =
  EInject (HP (TpSymbol (
    "RecursionLaw",
    false,
    [EInject (HLO (VClass F_t)), EInject (HLO (VClass G_t)), EInject (HLO (VClass A_t))]
  )));

val def_recursion_law_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
    open ThmWithPrf
  in
    PedestalDefinitions.new_pred_definition {
      name = "def_recursion_law",
      params = [vF, vG, vA],
      extra_bound = [vB, vX],
      lhs = fn [F_fn, G_op, A_dom] => fmRecursionLaw (F_fn, G_op, A_dom)
             | _ => raise (excErr "def_recursion_law: arity mismatch"),
      rhs = fn [F_fn, G_op, A_dom] => (fn [B, X] =>
        let
          val eB = EVar B
          val eX = EVar X
        in
          Fora (TyVariable_id (B, TClass))
            (Fora (TyVariable_id (X, TClass))
              (Impl
                (And (In eB A_dom) (Eq eX (eRestrict (F_fn, eB))))
                (Eq (EInject (CHValOf (F_fn, eB)))
                    (EInject (CHValOf (G_op, eX))))))
        end
       | _ => raise (excErr "def_recursion_law: extra_bound mismatch"))
       | _ => raise (excErr "def_recursion_law: params mismatch")
    }
  end;

val _ = EqSubst.register_abbreviation def_recursion_law_cert;

fun fmTransfiniteApprox (G_t: Class.Expression, g_t: Class.Expression) : Truth.Expression =
  EInject (HP (TpSymbol (
    "TransfiniteApprox",
    false,
    [EInject (HLO (VClass G_t)), EInject (HLO (VClass g_t))]
  )));

val def_transfinite_approx_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
    open ThmWithPrf
  in
    PedestalDefinitions.new_pred_definition {
      name = "def_transfinite_approximation",
      params = [vG, vg],
      extra_bound = [],
      lhs = fn [G_op, g_fn] => fmTransfiniteApprox (G_op, g_fn)
             | _ => raise (excErr "def_transfinite_approximation: arity mismatch"),
      rhs = fn [G_op, g_fn] => (fn [] =>
        let
          val eDomg = EInject (CHDom g_fn)
        in
          And (EInject (HPFunc g_fn))
              (And (In eDomg (EInject CHOn)) (fmRecursionLaw (g_fn, G_op, eDomg)))
        end
       | _ => raise (excErr "def_transfinite_approximation: extra_bound mismatch"))
       | _ => raise (excErr "def_transfinite_approximation: params mismatch")
    }
  end;

val _ = EqSubst.expand_on_unfold def_transfinite_approx_cert;

(* [WHY] GraphAgree(g, h) <-> forall z. g(pr1(z)) = h(pr1(z)) -> (z in g <-> z in h),
   repeated in thm_transfinite_approx_coherence, thm_transfinite_recursion_uniqueness and
   thm_class_function_agreement. *)
fun fmGraphAgree (g_t: Class.Expression, h_t: Class.Expression) : Truth.Expression =
  EInject (HP (TpSymbol (
    "GraphAgree",
    false,
    [EInject (HLO (VClass g_t)), EInject (HLO (VClass h_t))]
  )));

val def_graph_agreement_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_pred_definition {
      name = "def_graph_agreement",
      params = [vG, vH],
      extra_bound = [vz],
      lhs = fn [g, h] => fmGraphAgree (g, h)
             | _ => raise (excErr "def_graph_agreement: arity mismatch"),
      rhs = fn [g, h] => (fn [z] =>
          Fora (TyVariable_id (z, TClass))
            (Impl (Eq (EInject (CHValOf (g, ePr1 (EVar z))))
                      (EInject (CHValOf (h, ePr1 (EVar z)))))
                  (EInject (HP (TpIff (In (EVar z) g, In (EVar z) h)))))
       | _ => raise (excErr "def_graph_agreement: extra_bound mismatch"))
       | _ => raise (excErr "def_graph_agreement: params mismatch")
    }
  end;

fun fold_graph_agree (fm: Truth.Expression) : Truth.Expression option =
  case fm of
      EInject (HP (TpFora (Fm_TyBound_id (TyBound_id (TyVariable_id (v, ty),
        EInject (HP (TpImpl (eq_fm,
          EInject (HP (TpIff (EInject (HP (TpIn (EVar v1, g))),
                              EInject (HP (TpIn (EVar v2, h)))))))))))))) =>
        (case eqParts eq_fm of
             SOME (EInject (HC (CpSymbol ("ValOf", _, [EInject (HLO (VClass g')),
                     EInject (HLO (VClass (EInject (HC (CpSymbol ("pr1", _, [EInject (HLO (VClass (EVar v3)))]))))))]))),
                   EInject (HC (CpSymbol ("ValOf", _, [EInject (HLO (VClass h')),
                     EInject (HLO (VClass (EInject (HC (CpSymbol ("pr1", _, [EInject (HLO (VClass (EVar v4)))]))))))])))) =>
               let
                 val bad = ref false
                 fun look w = (if w = v then bad := true else (); w)
                 val _ = List.app (fn t => ignore (EqSubst.map_classes_class
                           (fn EVar w => (ignore (look w); NONE) | _ => NONE) t)) [g, h]
               in
                 if ty = TClass andalso g = g' andalso h = h'
                    andalso v1 = v andalso v2 = v andalso v3 = v andalso v4 = v andalso not (!bad)
                 then SOME (fmGraphAgree (g, h)) else NONE
               end
           | _ => NONE)
    | _ => NONE;

(* [WHY] RecSolution(G, F) <-> ((F class-function /\ Dom(F) = ON) /\ RecursionLaw(F, G, ON)),
   the class-level global solution predicate on ON paired with ApproxOn(G, f, A) on set ordinals. *)
fun fmRecSolution (G_t: Class.Expression, F_t: Class.Expression) : Truth.Expression =
  EInject (HP (TpSymbol (
    "RecSolution",
    false,
    [EInject (HLO (VClass G_t)), EInject (HLO (VClass F_t))]
  )));

val def_recursion_solution_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_pred_definition {
      name = "def_recursion_solution",
      params = [vG, vF],
      extra_bound = [],
      lhs = fn [G, F] => fmRecSolution (G, F)
             | _ => raise (excErr "def_recursion_solution: arity mismatch"),
      rhs = fn [G, F] => (fn [] =>
          And (And (EInject (HPClassFunc F)) (Eq (EInject (CHDom F)) (EInject CHOn)))
              (fmRecursionLaw (F, G, EInject CHOn))
       | _ => raise (excErr "def_recursion_solution: extra_bound mismatch"))
       | _ => raise (excErr "def_recursion_solution: params mismatch")
    }
  end;

(* [WHY] "TransfiniteApprox(G, f) /\ Dom(f) = A" was written out three times
   in thm_limit_recursion_approximation and twice in lem_recursion_approximation_glue (and once in thm_ordinal_recursion_approximation). ApproxOn(G, f, A)
   reads "f is a G-approximation with domain A"; mktd1/theories/recursion_approximations.mktd1 builds
   its stages with it. *)
fun fmApproxOn (G_t: Class.Expression, f_t: Class.Expression, A_t: Class.Expression) : Truth.Expression =
  EInject (HP (TpSymbol (
    "ApproxOn",
    false,
    [EInject (HLO (VClass G_t)), EInject (HLO (VClass f_t)), EInject (HLO (VClass A_t))]
  )));

val def_approximation_on_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
    open ThmWithPrf
  in
    PedestalDefinitions.new_pred_definition {
      name = "def_approximation_on",
      params = [vG, vf, vA],
      extra_bound = [],
      lhs = fn [G_op, f_fn, A_dom] => fmApproxOn (G_op, f_fn, A_dom)
             | _ => raise (excErr "def_approximation_on: arity mismatch"),
      rhs = fn [G_op, f_fn, A_dom] => (fn [] =>
          And (fmTransfiniteApprox (G_op, f_fn)) (Eq (EInject (CHDom f_fn)) A_dom)
       | _ => raise (excErr "def_approximation_on: extra_bound mismatch"))
       | _ => raise (excErr "def_approximation_on: params mismatch")
    }
  end;

fun eTransfiniteRec (G_t: Class.Expression) : Class.Expression =
  EInject (HC (CpSymbol (
    "TransfiniteRec",
    false,
    [EInject (HLO (VClass G_t))]
  )));

val def_transfinite_rec_graph_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
    open ThmWithPrf
  in
    PedestalDefinitions.new_class_definition {
      name = "def_transfinite_recursion_graph",
      params = [vG],
      extra_bound = [vg],
      lhs = fn [G_op] => eTransfiniteRec G_op
             | _ => raise (excErr "def_transfinite_recursion_graph: arity mismatch"),
      rhs = fn [G_op] => (fn [g] =>
        EInject (CHUnion (
          EInject (HC (CpKappa (ClassBound g (fmTransfiniteApprox (G_op, EVar g)))))
        ))
       | _ => raise (excErr "def_transfinite_recursion_graph: extra_bound mismatch"))
       | _ => raise (excErr "def_transfinite_recursion_graph: params mismatch")
    }
  end;
