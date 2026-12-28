(* program/mktds/mktds_arithmetic_laws.ML: PA proves the laws of + and * for closed terms, and a procedure proves equations by them.
   Load after mktds_arithmetic_equations.ML. Untrusted: every theorem is a value of MKTDSPedestal.thm.
   Choices: mktds_selector_proofs.ML.dev.md.

   Up to provable equality the closed terms are the natural numbers, so that later files calculate with them instead of a class of
   numbers of their own. *)
structure MKTDSArithmeticLaws =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    val n = V "n"
    val vn = Var n
    val (succ, plus, times, equal, shows, closed_terms) = (A.succ, A.plus, A.times, A.equal, E.shows, E.closed_terms)
    val zero = A.pa_zero
    val one = succ zero
    fun is s t = shows (equal s t)
    fun sides th = case concl th of
        Node ("Proves", _, [_, Node ("pa_eq", _, [s, t])]) => (s, t) | _ => raise MKTDS "sides: not a proved equation"
    val [ha, hb, hc, hd_] = List.map (fn v => assume (mem v closed_terms)) [va, vb, vc, vd]
  in
    (* |- u in closed_terms; hs: such theorems for the parts that are not opened *)
    fun closed hs u =
      case List.find (fn h => A.element h = u) hs of
        SOME h => h
      | NONE => (case u of
          Node ("pa_zero", _, _) => E.zero_closed
        | Node ("pa_succ", _, [s]) => E.succ_closed (closed hs s)
        | Node ("pa_plus", _, [s, t]) => E.plus_closed (closed hs s) (closed hs t)
        | Node ("pa_times", _, [s, t]) => E.times_closed (closed hs s) (closed hs t)
        | _ => raise MKTDS "closed: no theorem for a part")
    (* a law is a theorem |- all a, b, ... in closed_terms. p; law_at: at the terms us, from the premises ths *)
    (* [WHY] a term u may hold a variable that a law binds, and then it is not free for the variable before it. So the bound
       variables get new names once for each law. *)
    val with_new_names : (expr * thm) list ref = ref []
    fun renamed law =
      case List.find (fn (p, _) => p = concl law) (!with_new_names) of
        SOME (_, th) => th
      | NONE =>
          let
            fun go th = case concl th of
                Node ("AllIn", _, [t, _]) => let val x = fresh () in allInI x t (go (allInE th (assume (mem (Var x) t)))) end
              | _ => th
            val th = go law
          in (with_new_names := (concl law, th) :: !with_new_names; th) end
    fun law_at law hs us ths = impEs (List.foldl (fn (u, th) => allInE th (closed hs u)) (renamed law) us) ths
    fun law xs premises th = List.foldr (fn (x, th) => allInI x closed_terms th) (impIs premises th) xs

    (* ---- equality ---- *)
    val reflexive_law = law [a] [] (E.reflexive ha)
    val symmetric_law = law [a, b] [is va vb] (E.symmetric [ha, hb] (ha, hb) (assume (is va vb)))
    val transitive_law = law [a, b, c] [is va vb, is vb vc] (E.transitive [ha, hb, hc] (ha, hb, hc) (assume (is va vb)) (assume (is vb vc)))
    val succ_equal = law [a, b] [is va vb] (E.congruent [ha, hb] (ha, hb) succ E.succ_closed (assume (is va vb)))
    fun both (f, close) =        (* a = b and c = d give f(a, c) = f(b, d) *)
      let
        val hs = [ha, hb, hc, hd_]
        val e1 = E.congruent hs (ha, hb) (fn u => f u vc) (fn h => close h hc) (assume (is va vb))
        val e2 = E.congruent hs (hc, hd_) (fn u => f vb u) (fn h => close hb h) (assume (is vc vd))
      in law [a, b, c, d] [is va vb, is vc vd] (E.transitive hs (close ha hc, close hb hc, close hb hd_) e1 e2) end
    val plus_equal = both (plus, E.plus_closed)
    val times_equal = both (times, E.times_closed)
    fun reflexive hs u = law_at reflexive_law hs [u] []
    fun symmetric hs th = let val (s, t) = sides th in law_at symmetric_law hs [s, t] [th] end
    fun transitive hs th1 th2 =
      let val ((s, t), (_, u)) = (sides th1, sides th2)
      in if s = t then th2 else if t = u then th1 else law_at transitive_law hs [s, t, u] [th1, th2] end
    fun chain hs ths = List.foldl (fn (th, before_) => transitive hs before_ th) (List.hd ths) (List.tl ths)
    (* |- PA proves u = u', where u' has the right sides of the equations env at the places of their left sides *)
    fun rewritten hs env u =
      case List.find (fn th => #1 (sides th) = u) env of
        SOME th => th
      | NONE =>
          let
            fun two lemma (s, t) =
              let val (e1, e2) = (rewritten hs env s, rewritten hs env t)
                  val ((_, s'), (_, t')) = (sides e1, sides e2)
              in if s = s' andalso t = t' then reflexive hs u else law_at lemma hs [s, s', t, t'] [e1, e2] end
          in case u of
               Node ("pa_succ", _, [s]) => let val e = rewritten hs env s in law_at succ_equal hs [s, #2 (sides e)] [e] end
             | Node ("pa_plus", _, [s, t]) => two plus_equal (s, t)
             | Node ("pa_times", _, [s, t]) => two times_equal (s, t)
             | _ => reflexive hs u
          end

    (* ---- the laws ---- *)
    fun axiom_law s xs = let val hs = [ha, hb] in law xs [] (A.arithmetic s (E.term_of ha) (E.term_of (if length xs = 1 then E.zero_closed else hb))) end
    val plus_zero = axiom_law ("addition_axioms", 0) [a]                              (* a + 0 = a *)
    val plus_succ = axiom_law ("addition_axioms", 1) [a, b]                           (* a + S(b) = S(a + b) *)
    val times_zero = axiom_law ("multiplication_axioms", 0) [a]                       (* a * 0 = 0 *)
    val times_succ = axiom_law ("multiplication_axioms", 1) [a, b]                    (* a * S(b) = a * b + a *)
    (* |- all xs, n in closed_terms. f(n) = g(n), by induction on numerals; each closed term has a numeral as its value.
       zero_case hs, and next_case hs ih for ih: |- f(n) = g(n) *)
    fun by_induction xs (f, g) zero_case next_case =
      let
        val base = List.map (fn x => assume (mem (Var x) closed_terms)) xs
        fun p u = is (f u) (g u)
        val th = E.numeral_induction (n, p) (zero_case base) (fn (hm, ih) => next_case (E.closed_numeral hm :: base) (A.element hm) ih)
        val ht = assume (mem vn closed_terms)
        val whole = obtain (allInE E.closed_terms_have_values ht) (fn (_, h) =>
          let
            val (hk, e) = (andE1 h, andE2 h)
            val hs = ht :: E.closed_numeral hk :: base
          in chain hs [rewritten hs [e] (f vn), allInE th hk, symmetric hs (rewritten hs [e] (g vn))] end)
      in List.foldr (fn (x, th) => allInI x closed_terms th) whole (xs @ [n]) end
    fun use law hs us = law_at law hs us []
    fun back law hs us = symmetric hs (use law hs us)

    val zero_plus = by_induction [] (plus zero, fn u => u)
      (fn hs => use plus_zero hs [zero])
      (fn hs => fn m => fn ih => chain hs [use plus_succ hs [zero, m], rewritten hs [ih] (succ (plus zero m))])
    val succ_plus = by_induction [a] (plus (succ va), fn u => succ (plus va u))
      (fn hs => chain hs [use plus_zero hs [succ va], symmetric hs (rewritten hs [use plus_zero hs [va]] (succ (plus va zero)))])
      (fn hs => fn m => fn ih => chain hs [use plus_succ hs [succ va, m], rewritten hs [ih] (succ (plus (succ va) m)),
         symmetric hs (rewritten hs [use plus_succ hs [va, m]] (succ (plus va (succ m))))])
    val plus_commutes = by_induction [a] (plus va, fn u => plus u va)
      (fn hs => chain hs [use plus_zero hs [va], back zero_plus hs [va]])
      (fn hs => fn m => fn ih => chain hs [use plus_succ hs [va, m], rewritten hs [ih] (succ (plus va m)), back succ_plus hs [m, va]])
    val plus_associates = by_induction [a, b] (plus (plus va vb), fn u => plus va (plus vb u))
      (fn hs => chain hs [use plus_zero hs [plus va vb], symmetric hs (rewritten hs [use plus_zero hs [vb]] (plus va (plus vb zero)))])
      (fn hs => fn m => fn ih => chain hs [use plus_succ hs [plus va vb, m], rewritten hs [ih] (succ (plus (plus va vb) m)),
         back plus_succ hs [va, plus vb m], symmetric hs (rewritten hs [use plus_succ hs [vb, m]] (plus va (plus vb (succ m))))])
    (* a . (b . c) = b . (a . c) from the two laws of an operation *)
    fun left_law f (associates, commutes) =
      let val hs = [ha, hb, hc]
      in law [a, b, c] [] (chain hs [back associates hs [va, vb, vc], rewritten hs [use commutes hs [va, vb]] (f (f va vb) vc), use associates hs [vb, va, vc]]) end
    val plus_left = left_law plus (plus_associates, plus_commutes)
    val zero_times = by_induction [] (times zero, fn _ => zero)
      (fn hs => use times_zero hs [zero])
      (fn hs => fn m => fn ih => chain hs [use times_succ hs [zero, m], use plus_zero hs [times zero m], ih])
    val succ_times = by_induction [a] (times (succ va), fn u => plus (times va u) u)
      (fn hs => chain hs [use times_zero hs [succ va], symmetric hs (chain hs [use plus_zero hs [times va zero], use times_zero hs [va]])])
      (fn hs => fn m => fn ih =>
         let val u = times va m      (* (u + m) + S(a) = S(u + (m + a)) = S(u + (a + m)) = (u + a) + S(m) *)
             fun out (s, t) = chain hs [use plus_succ hs [plus u s, t], rewritten hs [use plus_associates hs [u, s, t]] (succ (plus (plus u s) t))]
         in chain hs [use times_succ hs [succ va, m], rewritten hs [ih] (plus (times (succ va) m) (succ va)), out (m, va),
              rewritten hs [use plus_commutes hs [m, va]] (succ (plus u (plus m va))), symmetric hs (out (va, m)),
              symmetric hs (rewritten hs [use times_succ hs [va, m]] (plus (times va (succ m)) (succ m)))] end)
    val times_commutes = by_induction [a] (times va, fn u => times u va)
      (fn hs => chain hs [use times_zero hs [va], back zero_times hs [va]])
      (fn hs => fn m => fn ih => chain hs [use times_succ hs [va, m], rewritten hs [ih] (plus (times va m) va), back succ_times hs [m, va]])
    val times_plus = by_induction [a, b] (fn u => times va (plus vb u), fn u => plus (times va vb) (times va u))
      (fn hs => chain hs [rewritten hs [use plus_zero hs [vb]] (times va (plus vb zero)), back plus_zero hs [times va vb],
         symmetric hs (rewritten hs [use times_zero hs [va]] (plus (times va vb) (times va zero)))])
      (fn hs => fn m => fn ih => chain hs [rewritten hs [use plus_succ hs [vb, m]] (times va (plus vb (succ m))), use times_succ hs [va, plus vb m],
         rewritten hs [ih] (plus (times va (plus vb m)) va), use plus_associates hs [times va vb, times va m, va],
         symmetric hs (rewritten hs [use times_succ hs [va, m]] (plus (times va vb) (times va (succ m))))])
    val times_associates = by_induction [a, b] (times (times va vb), fn u => times va (times vb u))
      (fn hs => chain hs [use times_zero hs [times va vb], symmetric hs (chain hs [rewritten hs [use times_zero hs [vb]] (times va (times vb zero)), use times_zero hs [va]])])
      (fn hs => fn m => fn ih => chain hs [use times_succ hs [times va vb, m], rewritten hs [ih] (plus (times (times va vb) m) (times va vb)),
         back times_plus hs [va, times vb m, vb], symmetric hs (rewritten hs [use times_succ hs [vb, m]] (times va (times vb (succ m))))])
    val times_left = left_law times (times_associates, times_commutes)
    val plus_times =          (* (a + b) * c = a * c + b * c *)
      let val hs = [ha, hb, hc]
      in law [a, b, c] [] (chain hs [use times_commutes hs [plus va vb, vc], use times_plus hs [vc, va, vb],
           rewritten hs [use times_commutes hs [vc, va], use times_commutes hs [vc, vb]] (plus (times vc va) (times vc vb))]) end
    val one_times = law [a] [] (chain [ha] [use succ_times [ha] [zero, va], rewritten [ha] [use zero_times [ha] [va]] (plus (times zero va) va), use zero_plus [ha] [va]])
    val times_one = law [a] [] (chain [ha] [use times_commutes [ha] [va, one], use one_times [ha] [va]])
    val succ_is_plus = law [a] [] (symmetric [ha] (chain [ha] [use succ_plus [ha] [zero, va], rewritten [ha] [use zero_plus [ha] [va]] (succ (plus zero va))]))

    (* ---- the procedure ----
       A normal sum is 0 or m + s for a normal product m and a normal sum s, with the products in order; a normal product is 1 or x * p
       for an atom x, with the atoms in order. The atoms are the terms of hs, in the order of that list. normal hs u: |- u = its
       normal sum. *)
    fun atoms_of p = case p of Node ("pa_times", _, [x, q]) => x :: atoms_of q | _ => []
    fun normal hs u =
      let
        fun position x = let fun at k (h :: t) = if A.element h = x then k else at (k + 1) t | at _ [] = raise MKTDS "normal: no atom" in at 0 hs end
        fun after ([], _) = false | after (_, []) = true
          | after (i :: p, j :: q) = i > j orelse (i = j andalso after (p, q))
        fun key p = List.map position (atoms_of p)
        val (use, reflexive, chain) = (fn law => use law hs, reflexive hs, chain hs)
        (* s = s' and t = t' at both parts; rewritten would also change s where it occurs in t *)
        fun at_both lemma (e1, e2) = let val ((s, s'), (t, t')) = (sides e1, sides e2) in law_at lemma hs [s, s', t, t'] [e1, e2] end
        val added = at_both plus_equal
        val back = fn law => back law hs
        fun right th = #2 (sides th)
        (* s . t for normal s and t, where e is the empty one *)
        fun merge (equal_parts, later, empty_left, empty_right, associates, left) =
          let
            fun go (s, t) =
              if empty s then use empty_left [t]
              else if empty t then use empty_right [s]
              else
                let val ((x, p), (y, q)) = (split s, split t)
                in if later (x, y)
                   then let val e = go (s, q) in chain [use left [s, y, q], at_both equal_parts (reflexive y, e)] end
                   else let val e = go (p, t) in chain [use associates [x, p, t], at_both equal_parts (reflexive x, e)] end end
            and empty s = (case s of Node ("pa_zero", _, _) => true | Node ("pa_succ", _, [Node ("pa_zero", _, _)]) => true | _ => false)
            and split s = (case s of Node (_, _, [x, p]) => (x, p) | _ => raise MKTDS "split")
          in go end
        val product = merge (times_equal, fn (x, y) => position x > position y, one_times, times_one, times_associates, times_left)
        val sum = merge (plus_equal, fn (p, q) => after (key p, key q), zero_plus, plus_zero, plus_associates, plus_left)
        fun scaled (m, s) = case s of      (* m * s for a product m and a sum s *)
            Node ("pa_plus", _, [p, r]) =>
              let val (e1, e2) = (product (m, p), scaled (m, r))
                  val e = chain [use times_plus [m, p, r], added (e1, e2)]
              in chain [e, whole_sum (right e1) (right e2)] end
          | _ => use times_zero [m]
        and whole_sum m s =     (* the product m is put into the sum s *)
          chain [added (back plus_zero [m], reflexive s), sum (plus m zero, s)]
        fun multiplied (s, t) = case s of
            Node ("pa_plus", _, [m, r]) =>
              let val (e1, e2) = (scaled (m, t), multiplied (r, t))
              in chain [use plus_times [m, r, t], added (e1, e2), sum (right e1, right e2)] end
          | _ => use zero_times [t]
        fun two lemma combine (s, t) =
          let val (e1, e2) = (go s, go t) in chain [at_both lemma (e1, e2), combine (right e1, right e2)] end
        and go u =
          if List.exists (fn h => A.element h = u) hs
          then let val e = back times_one [u] in chain [e, back plus_zero [right e]] end
          else case u of
              Node ("pa_zero", _, _) => reflexive u
            | Node ("pa_succ", _, [s]) => let val e = go s in chain [use succ_is_plus [s], added (reflexive one, e), whole_sum one (right e)] end
            | Node ("pa_plus", _, [s, t]) => two plus_equal sum (s, t)
            | Node ("pa_times", _, [s, t]) => two times_equal multiplied (s, t)
            | _ => raise MKTDS "normal: no theorem for a part"
      in go u end
    (* |- PA proves s = t, if this follows from the laws; hs: |- u in closed_terms for the atoms u *)
    fun calculate hs s t =
      let val (e1, e2) = (normal hs s, normal hs t)
      in if #2 (sides e1) = #2 (sides e2) then transitive hs e1 (symmetric hs e2) else raise MKTDS "calculate: different normal sums" end
  end
end;
