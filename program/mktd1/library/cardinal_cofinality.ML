(* The cofinality of an ordinal a: the least ordinal b with a function g from b to a whose values
   are cofinal in a, that is, for every x in a there is y in b with x c= g(y).

   Cofinality(a) = Inter({ b in ON | exists g in Functions(b,a). forall x in a. exists y in b. x c= g(y) })
   thm_cofinality:   for a in ON the least such b exists: Cofinality(a) is one of them, and Cofinality(a) c= a.
   [WHY] #8603: x c= g(y), not x in g(y), so that the definition also has its usual meaning at a successor
   ordinal, whose cofinality is 1. *)
local
  open GlobVar ThmWithPrf SeqKit
in
  fun eCofinality a = EInject (HC (CpSymbol ("Cofinality", false, [lo a])))
  (* some g in Functions(b,a) has values that are cofinal in a *)
  fun someCofinalMap (g,x,y) (b,a) =
    Ex g (And (In (EVar g) (eFunctions (b,a)))
      (Fa x (Impl (In (EVar x) a) (Ex y (And (In (EVar y) b) (Sub (EVar x) (EInject (CHValOf (EVar g,EVar y)))))))))
  val def_cofinality_cert = PedestalDefinitions.new_class_definition {
    name = "def_cofinality", params = [va], extra_bound = [vb,vg,vx,vy],
    lhs = fn [a] => eCofinality a | _ => err "Cofinality arity",
    rhs = fn [a] => (fn [b,g,x,y] =>
        EInject (CHInter (CKappa (ClassBound b (And (In (EVar b) on) (someCofinalMap (g,x,y) (EVar b,a))))))
      | _ => err "Cofinality binders") | _ => err "Cofinality argument"
  }
end;

local
  open GlobVar ThmWithPrf SeqKit CardinalKit
in
  val thm_cofinality = law1 "thm_cofinality" va (fn a =>
    suppose [] (In a on) (fn onA =>
      let
        val law = unf def_cofinality_cert [a]
        val (cof,least) = dest_eq (concl law)
        val K = case least of EInject h => valOf (destCHInter h) | _ => err "Cofinality"
        val g = gl_of onA
        fun part m = andE2 (fwd (kappa_iff K (#1 (dest_in (concl m)))) m)
        (* the identity function of a is cofinal in a *)
        val {graph,member,value,...} = FunctionsClass.build (in_set onA) a (fn x => x) (fn m => m)
        val wanted = #2 (conj (#2 (conj (rhsOf (kappa_iff K a)))))
        val x = EVar vx and y = EVar vy
        val hx = hyp (In x a :: g) (In x a)
        val reached = exI (Ex vy (And (In y a) (Sub x (EInject (CHValOf (graph,y)))))) x
                          (andI hx (eq_sub1 (eqSym (value hx))))
        val aInK = bwd (kappa_iff K a) (andI (in_set onA) (andI onA
                     (exI wanted graph (andI member (allI vx (impI reached))))))
        val v = DefGen.fresh_var ()
        val ordinals = subI K on v (andE1 (part (hyp (In (EVar v) K :: g) (In (EVar v) K))))
        val attained = use (freshAll lem_nonempty_ordinal_subclass_contains_intersection [K]) ordinals
        val facts = part (use attained (exI (#1 (dest_impl (concl attained))) a aInK))
        val inLeast = hyp (In (EVar v) least :: g) (In (EVar v) least)
        val below = subI least a v (use (allE (andE2 (fwd (elem def_unary_intersection_cert [K] (EVar v)) inLeast)) [a]) (at aInK inLeast))
        val back = lift g (eqSym law)
        val goal = someCofinalMap (vg,vx,vy) (cof,a)
      in andI (andI (rw back (In cof on) (andE1 facts)) (rw back (Sub cof a) below))
              (rw back goal (andE2 facts)) end))
end;
