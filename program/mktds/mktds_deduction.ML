(* program/mktds/mktds_deduction.ML: derived rules of MKTDS, and the full unfolding of formulas. Load after
   mktds_pedestal.ML. Untrusted: every theorem is a value of MKTDSPedestal.thm. *)

structure MKTDSDeduction =
struct
  local open MKTDSLanguage MKTDSPedestal in
    val none : assignment = {vars = [], exprs = []}
    fun sy s es = Node (s, [], es)
    fun bi s x es = Node (s, [x], es)
    fun neg p = sy "Not" [p]
    fun conj p q = sy "And" [p, q]
    fun disj p q = sy "Or" [p, q]
    fun iff p q = sy "Iff" [p, q]
    fun ex x p = bi "Ex" x [p]
    fun set t = sy "isSet" [t]

    (* names for auxiliary variables; "@" is in no name of a statement *)
    val count = ref 0
    fun fresh () = (count := !count + 1; V ("@" ^ Int.toString (!count)))
    fun body_variables e =
      case e of
        Node (s, _, _) => (case List.find (fn d => #name d = s) (definitions ()) of
                             SOME d => List.map (fn _ => fresh ()) (auxiliary d) | NONE => [])
      | _ => raise MKTDS "no defined symbol"
    fun definiens th = case concl th of Node ("Imp", _, [_, q]) => q | Node ("Eq", _, [_, t]) => t | _ => raise MKTDS "definiens"

    fun imps ps q = List.foldr (fn (p, q) => imp p q) q ps
    fun impIs ps th = List.foldr (fn (p, th) => impI p th) th ps
    fun impEs th ths = List.foldl (fn (x, th) => impE th x) th ths
    fun alls ts th = List.foldl (fn (t, th) => allE t th) th ts
    fun put_exprs es = {vars = [], exprs = es}

    (* ---- And and Or ---- *)
    fun members e = case e of Node (_, _, ps) => ps | _ => raise MKTDS "members"
    fun numbered xs = ListPair.zip (List.tabulate (length xs, fn i => i + 1), xs)
    (* H |- And [p1, ..., pn]   gives the list of   H |- pi *)
    fun andEs th = List.map (fn (i, _) => andE i th) (numbered (members (concl th)))
    (* H |- pi   gives   H |- Or ps, where pi is the member i of ps *)
    fun into i ps th = orI i (List.take (ps, i - 1) @ List.drop (ps, i)) th
    (* the rules for two members *)
    fun two s th = case concl th of Node (s', _, [_, _]) => if s = s' then th else raise MKTDS ("not " ^ s ^ " of two members")
                                  | _ => raise MKTDS ("not " ^ s ^ " of two members")
    fun andI2 th1 th2 = andI [th1, th2]
    fun andE1 th = andE 1 (two "And" th)
    fun andE2 th = andE 2 (two "And" th)
    fun orI1 q th = orI 1 [q] th
    fun orI2 p th = orI 2 [p] th
    fun orE2 th th1 th2 = orE (concl th1) (two "Or" th) [th1, th2]

    (* H, p --> Bot |- Bot   gives   H |- p *)
    fun raa p th = impE (axiom "double_negation" (put_exprs [("P", p)])) (impI (imp p (bot ())) th)

    (* the definition of a function or predicate symbol for the arguments of e *)
    fun defining ys e =
      case e of
        Node (s, _, es) => alls es (definition s (List.map (fn _ => fresh ()) es @ ys))
      | _ => raise MKTDS "no defined symbol"
    (* |- p --> body, or |- t = body, for a defined symbol; ys: the auxiliary variables *)
    fun unfold ys e = let val th = defining ys e in case concl th of Node ("Eq", _, _) => th | _ => iffE1 th end
    (* |- body --> p *)
    fun fold ys p = iffE2 (defining ys p)
    (* H |- p with a defined symbol at its head, and its body; back: from the body to the given formula *)
    fun open_def_with ys th = impE (unfold ys (concl th)) th
    fun close_def_with ys p th = impE (fold ys p) th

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

    (* t in {x | p}  and  p[t/x], isSet t *)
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

    (* ---- connectives and quantifiers by Bot, Imp and All ----
       And [p1, ..., pn] is read as (p1 --> ... --> pn --> Bot) --> Bot, and Or [p1, ..., pn] as
       not p1 --> ... --> not p(n-1) --> pn, the empty one as Bot.
       [WHY] The last member of Or has no negation, so that the reading for two members is that of BASE.
       reduction p = (|- p --> q, |- q --> p), where q says the same with simpler symbols; p without metavariables. *)
    fun reduction p =
      let
        val h = assume p
        fun no q = imp q (bot ())
        fun both q forth back = (impI p forth, impI q (back (assume q)))
      in
        case p of
          Node ("Not", _, [a]) => both (no a) (impI a (notE h (assume a))) (fn k => notI a (impE k (assume a)))
        | Node ("And", _, ps) =>
            let val q = imps ps (bot ()) in
              both (no q) (impI q (impEs (assume q) (andEs h)))
                (fn k => andI (List.map (fn a => raa a (impE k (impIs ps (impE (assume (no a)) (assume a))))) ps))
            end
        | Node ("Or", _, []) => both (bot ()) (orE (bot ()) h []) (raa p)
        | Node ("Or", _, ps) =>
            let
              val (first, b) = (List.take (ps, length ps - 1), List.last ps)
              val n = assume (no p)
              fun refuted (i, a) = notI a (impE n (into i ps (assume a)))
            in
              both (imps (List.map neg first) b)
                (impIs (List.map neg first)
                  (orE b h (List.map (fn a => raa b (notE (assume (neg a)) (assume a))) first @ [assume b])))
                (fn k => raa p (impE n (into (length ps) ps (impEs k (List.map refuted (numbered first))))))
            end
        | Node ("Iff", _, [a, b]) =>
            both (conj (imp a b) (imp b a)) (andI2 (iffE1 h) (iffE2 h)) (fn k => iffI (andE1 k) (andE2 k))
        | Node ("Ex", [x], [a]) =>
            let val q = all x (neg a) in
              both (neg q) (notI q (exE h (notE (allE (Var x) (assume q)) (assume a))))
                (fn k => raa p (notE k (allI x (notI a (impE (assume (no p)) (exI x a (Var x) (assume a)))))))
            end
        | Node ("ExUnique", [x], [a]) =>
            let
              val (y, w) = (fresh (), fresh ())
              fun only y = all x (iff a (eq (Var x) (Var y)))
              val aw = put [] (Var w) x a
              val some = exE (exUniqueE1 h) (exI w aw (Var x) (assume a))
              val same = eq (Var x) (Var w)
              val this = allI x (iffI (impI a (exUniqueE2 (Var x) (Var w) h (assume a) (assume aw)))
                                      (impI same (impE (replace x a (sym (assume same))) (assume aw))))
              val k = assume (only y)
              val back = exUniqueI x a (Var y) (impE (iffE2 (allE (Var y) k)) (refl (Var y))) (impE (iffE1 (allE (Var x) k)) (assume a))
            in both (ex y (only y)) (exE some (exI y (only y) (Var w) this)) (fn k => exE k back) end
        | Node ("AllSet", [x], [a]) =>
            let val s = set (Var x) in
              both (all x (imp s a)) (allI x (impI s (allSetE h (assume s)))) (fn k => allSetI x (impE (allE (Var x) k) (assume s)))
            end
        | Node ("AllIn", [x], [t, a]) =>
            let val m = mem (Var x) t in
              both (all x (imp m a)) (allI x (impI m (allInE h (assume m)))) (fn k => allInI x t (impE (allE (Var x) k) (assume m)))
            end
        | Node ("ExIn", [x], [t, a]) =>
            let val m = mem (Var x) t val c = conj m a in
              both (ex x c) (exInE h (exI x c (Var x) (andI2 (assume m) (assume a))))
                (fn k => exE k (exInI x a (andE1 (assume c)) (andE2 (assume c))))
            end
        | _ => raise MKTDS "reduction"
      end

    (* ---- the normal form ----
       Only Bot, In, Eq, Imp, All, Class and choice are left, and a binder binds "#n" where n is its height: the number of nested binders from
       it down. So formulas that differ in definitions and names of bound variables have one normal form.
       normal_form p = (q, |- p --> q, |- q --> p);  normal_term t = (u, |- t = u) *)
    fun height e =
      case e of
        Node (_, xs, es) => List.foldl Int.max 0 (List.map height es) + length xs | _ => 0
    fun binder n = V ("#" ^ Int.toString n)
    fun same_form p = let val th = impI p (assume p) in (p, th, th) end
    fun chain ab bc = case concl ab of Node (_, _, [a, _]) => impI a (impE bc (impE ab (assume a))) | _ => raise MKTDS "chain"
    fun defined s = List.exists (fn d => #name d = s) (definitions ())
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
        val (f, b) = case p of
            Node (s, _, _) => if defined s then (unfold ys p, fold ys p) else reduction p
          | _ => raise MKTDS "unfolded: a metavariable"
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
