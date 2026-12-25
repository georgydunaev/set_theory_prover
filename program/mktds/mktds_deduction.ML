(* program/mktds/mktds_deduction.ML: derived rules of MKTDS, and the full unfolding of formulas. Load after
   mktds_kernel.ML. Untrusted: every theorem is a value of MKTDSKernel.thm. *)

structure MKTDSDeduction =
struct
  local open MKTDSLanguage MKTDSKernel in
    val none : assignment = {vars = [], exprs = []}
    fun sy s es = Node (s, [], es)
    fun bi s x es = Node (s, [x], es)
    fun neg p = sy "Not" [p]
    fun conj p q = sy "And" [p, q]
    fun iff p q = sy "Iff" [p, q]
    fun ex x p = bi "Ex" x [p]
    fun set t = sy "Set" [t]

    (* names for auxiliary variables; "@" is in no name of a statement *)
    val count = ref 0
    fun fresh () = (count := !count + 1; V ("@" ^ Int.toString (!count)))
    fun body_variables e =
      case e of
        Node (s, _, _) => (case List.find (fn d => #name d = s) (definitions ()) of
                             SOME d => List.map (fn _ => fresh ()) (auxiliary d) | NONE => raise MKTDS ("not defined: " ^ s))
      | _ => raise MKTDS "no defined symbol"
    fun definiens th = case concl th of Node ("Imp", _, [_, q]) => q | Node ("Eq", _, [_, t]) => t | _ => raise MKTDS "definiens"

    fun imps ps q = List.foldr (fn (p, q) => imp p q) q ps
    fun impIs ps th = List.foldr (fn (p, th) => impI p th) th ps
    fun impEs th ths = List.foldl (fn (x, th) => impE th x) th ths
    fun alls ts th = List.foldl (fn (t, th) => allE t th) th ts
    fun put_exprs es = {vars = [], exprs = es}

    (* H |- Bot   gives   H - (p --> Bot) |- p *)
    fun raa p th = impE (axiom "double_negation" (put_exprs [("P", p)])) (impI (imp p (bot ())) th)
    fun and_parts th = case concl th of Node ("And", _, [p, q]) => (p, q) | _ => raise MKTDS "not a conjunction"

    (* the definition of a function or predicate symbol for the arguments of e *)
    fun defining ys e =
      case e of
        Node (s, _, es) => alls es (definition s (List.map (fn _ => fresh ()) es @ ys))
      | _ => raise MKTDS "no defined symbol"
    fun by_scheme e =
      case e of Node (s, _, _) => List.exists (fn d => #name d = s andalso is_scheme d) (definitions ()) | _ => false
    (* |- p --> body, or |- t = body, for a defined symbol of either kind; ys: the auxiliary variables *)
    fun unfold ys e =
      if by_scheme e then unfold_scheme ys e
      else let val th = defining ys e in case concl th of Node ("Eq", _, _) => th | _ => iffE1 th end
    (* |- body --> p *)
    and fold ys p = if by_scheme p then fold_scheme ys p else iffE2 (defining ys p)
    (* H |- p with a defined symbol at its head, and its body; back: from the body to the given formula *)
    and open_def_with ys th = impE (unfold ys (concl th)) th
    and open_def th = open_def_with (body_variables (concl th)) th
    and close_def_with ys p th = impE (fold ys p) th
    and close_def p th = close_def_with (body_variables p) p th

    and notI p th = close_def (neg p) (impI p th)
    and notE th x = impE (open_def th) x
    and andI a b =
      let val (p, q) = (concl a, concl b) val h = imp p (neg q)
      in close_def (conj p q) (notI h (notE (impE (assume h) a) b)) end
    and andE1 th =
      let val (p, q) = and_parts th val np = imp p (bot ())
      in raa p (notE (open_def th) (impI p (raa (neg q) (impE (assume np) (assume p))))) end
    and andE2 th =
      let val (p, q) = and_parts th val nq = imp q (bot ())
      in raa q (notE (open_def th) (impI p (close_def (neg q) (assume nq)))) end
    and iffE1 th = andE1 (open_def th)
    and iffE2 th = andE2 (open_def th)
    fun iffI a b = case concl a of
        Node ("Imp", _, [p, q]) => close_def (iff p q) (andI a b) | _ => raise MKTDS "iffI"
    (* p[t/x]  gives  ex x. p;  known: the conditions under which p[t/x] is evaluated, in a scheme *)
    fun exI_under known x p t th =
      let val none = all x (neg p)
      in close_def (ex x p) (notI none (notE (allE t (with_conditions known (assume none))) th)) end
    fun exI x p t th = exI_under [] x p t th
    (* ex x. p  and  p |- q  give  q; x is not free in q and the other hypotheses *)
    fun exE x p th body =
      let val q = concl body val nq = imp q (bot ())
          val none = allI x (notI p (impE (assume nq) body))
      in raa q (notE (open_def th) none) end

    (* equality *)
    fun refl t = axiom "refl" (put_exprs [("T", t)])
    (* H |- s = t  gives  H |- p[s/x] --> p[t/x] *)
    fun replace x p th =
      case concl th of
        Node ("Eq", _, [s, t]) => impE (axiom "leibniz" {vars = [("x", x)], exprs = [("P", p), ("S", s), ("T", t)]}) th
      | _ => raise MKTDS "replace: not an equation"
    fun sym th =
      let val z = fresh () in case concl th of
        Node ("Eq", _, [s, _]) => impE (replace z (eq (Var z) s) th) (refl s) | _ => raise MKTDS "sym" end
    fun trans th1 th2 =
      let val z = fresh () in case concl th1 of
        Node ("Eq", _, [s, _]) => impE (replace z (eq s (Var z)) th2) th1 | _ => raise MKTDS "trans" end

    (* t in {x | p}  and  p[t/x], Set t *)
    fun class_elim x p t = axiom "comprehension_elim" {vars = [("x", x)], exprs = [("P", p), ("T", t)]}
    fun class_intro x p t = axiom "comprehension_intro" {vars = [("x", x)], exprs = [("P", p), ("T", t)]}

    val (va, vb, ve) = (V "@a", V "@b", V "@e")
    (* all a b. a in b --> Set a *)
    val member_is_set =
      let val h = mem (Var va) (Var vb) val y = fresh ()
      in allI va (allI vb (impI h (close_def_with [y] (set (Var va)) (exI y (mem (Var va) (Var y)) (Var vb) (assume h))))) end
    (* all a b. (all e. e in a --> e in b) --> (all e. e in b --> e in a) --> a = b *)
    val extensional =
      let
        fun below s t = all ve (imp (mem (Var ve) s) (mem (Var ve) t))
        val (h, k) = (below (Var va) (Var vb), below (Var vb) (Var va))
        val x = V "x"
        val same = allI x (iffI (allE (Var x) (assume h)) (allE (Var x) (assume k)))
      in allI va (allI vb (impI h (impI k (impE (alls [Var va, Var vb] (axiom "extensionality" none)) same)))) end

    (* ---- the normal form ----
       All definitions are unfolded, and a binder binds "#n" where n is its height: the number of nested binders from
       it down. So formulas that differ in definitions and names of bound variables have one normal form.
       normal_form p = (q, |- p --> q, |- q --> p);  normal_term t = (u, |- t = u) *)
    fun height e =
      case e of
        Node (_, xs, es) => List.foldl Int.max 0 (List.map height es) + length xs | _ => 0
    fun binder n = V ("#" ^ Int.toString n)
    fun same_form p = let val th = impI p (assume p) in (p, th, th) end
    fun chain ab bc = case concl ab of Node (_, _, [a, _]) => impI a (impE bc (impE ab (assume a))) | _ => raise MKTDS "chain"
    fun primitive s = List.exists (fn p : symbol => #name p = s) primitives
    fun normal_form p =
      case p of
        Node ("Bot", _, _) => same_form p
      | Node ("Imp", _, [a, b]) =>
          let val ((a', fa, ba), (b', fb, bb)) = (normal_form a, normal_form b)
          in if a = a' andalso b = b' then same_form p
             else (imp a' b', impI p (chain (chain ba (assume p)) fb),
                   impI (imp a' b') (chain (chain fa (assume (imp a' b'))) bb)) end
      | Node ("All", [x], [a]) =>
          let
            val w = fresh ()             (* [WHY] "#n" may be free in a, as the old name of a binder above *)
            val (a', f, b) = normal_form (put [] (Var w) x a)
            val y = binder (height a' + 1)
            val q = all y (put [] (Var y) w a')
          in if q = p then same_form p
             else (q, impI p (allI y (allE (Var y) (allI w (impE f (allE (Var w) (assume p)))))),
                   impI q (allI x (allE (Var x) (allI w (impE b (allE (Var w) (assume q))))))) end
      | Node (s, [], [t, u]) =>
          if s <> "In" andalso s <> "Eq" then unfolded p
          else
            let
              val ((t', e), (u', d)) = (normal_term t, normal_term u)
              val z = fresh ()
              fun both (e, d) (t, u) = chain (replace z (sy s [Var z, u]) e) (replace z (sy s [definiens e, Var z]) d)
            in if t = t' andalso u = u' then same_form p
               else (sy s [t', u'], both (e, d) (t, u), both (sym e, sym d) (t', u')) end
      | _ => unfolded p
    and unfolded p =
      let
        val ys = body_variables p
        val (f, b) = (unfold ys p, fold ys p)
        val (q, g, c) = normal_form (definiens f)
      in (q, chain f g, chain c b) end
    and normal_term t =
      case t of
        Var _ => (t, refl t)
      | Node ("choice", _, [a]) =>
          let val (a', e) = normal_term a val z = fresh ()
          in if a = a' then (t, refl t) else (choice a', impE (replace z (eq t (choice (Var z))) e) (refl t)) end
      | Node ("Class", [x], [p]) =>
          let
            val w = fresh ()
            val (p', f, b) = normal_form (put [] (Var w) x p)
            val y = binder (height p' + 1)
            val q = put [] (Var y) w p'
            val u = class y q
            val z = Var ve
            fun at th = allE z (allI w th)
            fun below (x, p, t) (y, q, u) imp_at =
              let val h = assume (mem z t)
              in allI ve (impI (mem z t) (impEs (class_intro y q z)
                   [impE (alls [z, t] member_is_set) h, impE imp_at (impE (class_elim x p z) h)])) end
          in if u = t then (t, refl t)
             else (u, impEs (alls [t, u] extensional) [below (x, p, t) (y, q, u) (at f), below (y, q, u) (x, p, t) (at b)]) end
      | _ =>
          let val e = unfold (body_variables t) t
              val (u, d) = normal_term (definiens e)
          in (u, trans e d) end
    (* H |- p gives H |- q if p and q have the same normal form *)
    fun convert q th =
      if concl th = q then th
      else
        let val ((n, f, _), (m, _, b)) = (normal_form (concl th), normal_form q)
        in if n = m then impE b (impE f th) else raise MKTDS "convert: different normal forms" end
  end
end;
