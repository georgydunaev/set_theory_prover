(* program/mktds/mktds_side_conditions.ML: proofs in MKTDS that side conditions hold. Load after mktds_from_base.ML and
   base/base_pairs.ML. Untrusted: a result is a theorem of the pedestal of MKTDS.

   The formula of a condition speaks about codes (MKTDSPedestal.statement): NotFreeIn and FreeForIn are least classes,
   so a proof follows the expression and uses one closure property at each node. That two names differ is found at the
   first bit where they differ. *)
structure MKTDSSideConditions =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction
    val (a, b, c, d) = (V "a", V "b", V "c", V "d")
    val (va, vb, vc, vd) = (Var a, Var b, Var c, Var d)
    val zero = sy "empty_class" []
    fun one t = sy "singleton" [t]
    fun pair s t = sy "pair" [s, t]
    fun bit0 t = sy "bit0" [t]
    fun bit1 t = sy "bit1" [t]
    fun closed xs ps q = List.foldr (fn (x, p) => all x p) (imps ps q) xs
    fun prove xs ps th = List.foldr (fn (x, th) => allI x th) (impIs ps th) xs
    structure B = BaseLanguage
    fun from_base p s = convert p (MKTDSFromBase.theorem s)
    (* t = its definition *)
    fun by_def t = unfold (body_variables t) t
    fun not_equal s t = neg (eq s t)
  in
    (* ---- facts about sets ---- *)
    val empty_is_set = from_base (set zero) BasePairs.empty_is_set
    val pair_is_set = from_base (closed [a, b] [set va, set vb] (set (pair va vb))) BasePairs.pair_set
    val pair_injective =
      from_base (closed [a, b, c, d] [set va, set vb, set vc, set vd, eq (pair va vb) (pair vc vd)] (conj (eq va vc) (eq vb vd)))
        BasePairs.pair_inj
    val singleton_is_set = from_base (closed [a] [set va] (set (one va))) BasePairs.singleton_set
    val zero_is_not_one = impE (from_base (imp (set zero) (not_equal zero (one zero))) BasePairs.one_not_zero) empty_is_set
    val pair_is_not_empty =
      let
        val (a', b') = (B.v "a", B.v "b")
        val p = B.pair a' b'
        val h = BaseTrees.assume (B.set a')
        val elements = BaseTrees.allE B.empty (BaseTrees.allE p BasePairs.eq_mem)
        val th = BaseTableau.by [B.singleton_def] [elements, BaseTrees.impE (BaseTrees.allE a' BasePairs.singleton_set) h]
                   (B.neg (B.eq p B.empty))
      in from_base (closed [a, b] [set va] (not_equal (pair va vb) zero))
           (BaseTrees.allI "a" (BaseTrees.allI "b" (BaseTrees.impI (B.set a') th))) end

    (* ---- names and codes are sets ---- *)
    (* |- isSet t for a term t built from the empty class by singleton, pair and the constructors of codes *)
    fun is_set t =
      case t of
        Node ("empty_class", _, _) => empty_is_set
      | Node ("singleton", _, [s]) => impE (allE s singleton_is_set) (is_set s)
      | Node ("pair", _, [r, s]) => impEs (alls [r, s] pair_is_set) [is_set r, is_set s]
      | Node (s, _, es) =>
          if member s ["bit0", "bit1", "code_var", "code_const", "code_app", "code_bind"] then
            let val th = by_def t
                val z = fresh ()
            in impE (replace z (set (Var z)) (sym th)) (is_set (definiens th)) end
          else raise MKTDS ("is_set: " ^ s)
      | Var _ => assume (set t)
      | _ => raise MKTDS "is_set"

    (* ---- different names ---- *)
    fun under_def t p z = replace z p (by_def t)        (* p[t/z] --> p[definition of t/z] *)
    (* f = g |- the same for the pairs that f and g abbreviate; and that their parts are equal *)
    fun as_pairs f g =
      let val h = assume (eq f g) val z = fresh () val y = fresh ()
          val th = impE (under_def f (eq (Var z) g) z) h
      in impE (under_def g (eq (definiens (by_def f)) (Var y)) y) th end
    fun parts f g =
      case (concl (as_pairs f g)) of
        Node (_, _, [Node (_, _, [r, s]), Node (_, _, [t, u])]) =>
          impEs (alls [r, s, t, u] pair_injective) [is_set r, is_set s, is_set t, is_set u, as_pairs f g]
      | _ => raise MKTDS "parts"
    fun same_bit f =
      let val h = not_equal va vb
      in prove [a, b] [set va, set vb, h] (notI (eq (f va) (f vb)) (notE (assume h) (andE2 (parts (f va) (f vb))))) end
    val (same_bit0, same_bit1) = (same_bit bit0, same_bit bit1)
    val other_bit = prove [a, b] [set va, set vb]
      (notI (eq (bit0 va) (bit1 vb)) (notE zero_is_not_one (andE1 (parts (bit0 va) (bit1 vb)))))
    fun shorter f =
      let
        val h = eq (f va) zero
        val z = fresh ()
        val r = case definiens (by_def (f va)) of Node (_, _, [r, _]) => r | _ => raise MKTDS "shorter"
        val is_empty = impE (under_def (f va) (eq (Var z) zero) z) (assume h)
      in prove [a] [set va] (notI h (notE (impE (alls [r, va] pair_is_not_empty) (is_set r)) is_empty)) end
    val (shorter0, shorter1) = (shorter bit0, shorter bit1)
    fun swapped th =        (* |- not s = t  gives  |- not t = s *)
      case concl th of
        Node ("Not", _, [Node ("Eq", _, [s, t])]) => notI (eq t s) (notE th (sym (assume (eq t s)))) | _ => raise MKTDS "swapped"
    fun different s t =
      case (s, t) of
        (Node ("bit0", _, [r]), Node ("bit0", _, [u])) => impEs (alls [r, u] same_bit0) [is_set r, is_set u, different r u]
      | (Node ("bit1", _, [r]), Node ("bit1", _, [u])) => impEs (alls [r, u] same_bit1) [is_set r, is_set u, different r u]
      | (Node ("bit0", _, [r]), Node ("bit1", _, [u])) => impEs (alls [r, u] other_bit) [is_set r, is_set u]
      | (Node ("bit0", _, [r]), Node ("empty_class", _, _)) => impE (allE r shorter0) (is_set r)
      | (Node ("bit1", _, [r]), Node ("empty_class", _, _)) => impE (allE r shorter1) (is_set r)
      | (Node ("empty_class", _, _), Node ("empty_class", _, _)) => raise MKTDS "the names are the same"
      | _ => swapped (different t s)

    (* ---- the least classes ----
       closure p i use: p is NotFreeIn or FreeForIn of some arguments, all r. (properties --> c in r). A proof of p from its
       property number i: use gets the property, and a function that turns a theorem of the same predicate about
       another code b into b in r. *)
    fun closure p i use =
      let
        val ys = body_variables p
        val (r, properties) = case definiens (unfold ys p) of
            Node ("All", [r], [Node ("Imp", _, [q, _])]) => (r, q) | _ => raise MKTDS "closure"
        val h = assume properties
        fun nth 1 th = (andE1 th handle MKTDS _ => th) | nth n th = nth (n - 1) (andE2 th)
        fun belongs th = impE (allE (Var r) (open_def_with ys th)) h
      in close_def_with ys p (allI r (impI properties (use (nth i h, belongs)))) end
    fun for_set t th = allSetE th (is_set t)                                (* AllSet x. p  at the set t *)

    (* |- NotFreeIn (x, code)  and  |- FreeForIn (t, x, code) *)
    fun not_free x code =
      let val p = sy "NotFreeIn" [x, code] in
        case code of
          Node ("code_var", _, [y]) => closure p 1 (fn (q, _) => impE (for_set y q) (different x y))
        | Node ("code_const", _, [s]) => closure p 2 (fn (q, _) => for_set s q)
        | Node ("code_app", _, [f, e]) =>
            let val (hf, he) = (not_free x f, not_free x e)
            in closure p 3 (fn (q, belongs) => impEs (alls [f, e] q) [belongs hf, belongs he]) end
        | Node ("code_bind", _, [y, e]) =>
            if x = y then closure p 4 (fn (q, _) => for_set e q)
            else let val he = not_free x e in closure p 5 (fn (q, belongs) => impE (allE e (for_set y q)) (belongs he)) end
        | _ => raise MKTDS "not_free: no code"
      end
    fun absent x code =
      case code of
        Node ("code_var", _, [y]) => x <> y
      | Node ("code_bind", _, [y, e]) => x = y orelse absent x e
      | Node ("code_app", _, es) => List.all (absent x) es
      | _ => true
    fun free_for t x code =
      let val p = sy "FreeForIn" [t, x, code] in
        if absent x code then let val h = not_free x code in closure p 1 (fn (q, _) => impE (for_set code q) h) end
        else case code of
          Node ("code_var", _, [y]) => closure p 2 (fn (q, _) => for_set y q)
        | Node ("code_app", _, [f, e]) =>
            let val (hf, he) = (free_for t x f, free_for t x e)
            in closure p 3 (fn (q, belongs) => impEs (alls [f, e] q) [belongs hf, belongs he]) end
        | Node ("code_bind", _, [y, e]) =>
            let val (hy, he) = (not_free y t, free_for t x e)
            in closure p 4 (fn (q, belongs) => impEs (allE e (for_set y q)) [hy, belongs he]) end
        | _ => raise MKTDS "free_for: no code"
      end

    (* the metalemma of a condition without metavariables, as a theorem of MKTDS *)
    fun metalemma c =
      case statement c of
        Node ("Not", _, [Node (_, _, [s, t])]) => different s t
      | Node ("NotFreeIn", _, [x, e]) => not_free x e
      | Node ("FreeForIn", _, [t, x, e]) => free_for t x e
      | _ => raise MKTDS "metalemma"
    (* every condition of a theorem without metavariables proved and removed *)
    fun discharge_all th = List.foldl (fn (c, th) => discharge (metalemma c) th) th (conds th)
  end
end;
