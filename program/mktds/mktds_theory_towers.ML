(* program/mktds/mktds_theory_towers.ML: towers of theories. Untrusted:
   every theorem is a value of MKTDSPedestal.thm. Choices: mktds_selector_proofs.ML.dev.md.

   T_0 = d, and T_(n+1) is T_n with one more axiom f(n). With f(n) = Con(T_n) and d = PA this is the series PA, PA + Con(PA), ... of
   Example 4 of Artemov's paper. *)
use "mktds/mktds_truth_classes.ML";
use "mktds/mktds_arithmetic.ML";
use "mktds/natural_numbers.mktds";
structure MKTDSTheoryTowers =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure S = MKTDSSelectorProofs
    val [f, j, k, m, n] = List.map V ["f", "j", "k", "m", "n"]
    val [vf, vj, vk, vm, vn] = List.map Var [f, j, k, m, n]
    fun next a = sy "successor" [a]
  in
    val omega = sy "omega" []

    (* ---- natural numbers ---- *)
    fun in_next th = A.out_of th                                                  (* m in S(n) gives m in n or m = n *)
    fun into_next goal su facts = case goal of
        Node (_, _, [u, t]) => A.into_class (u, t) su (by facts) | _ => raise MKTDS "into_next"
    (* from the standard library: sets.mktds and natural_numbers.mktds *)
    val successor_is_set = MKTDSTheoryFiles.theorem "successor_is_set"
    fun next_set sa = case concl sa of Node (_, _, [a]) => at_with [sa] [a] successor_is_set | _ => raise MKTDS "next_set"
    val zero_natural = MKTDSTheoryFiles.theorem "zero_is_natural"
    fun next_natural hn = allInE (MKTDSTheoryFiles.theorem "successor_is_natural") hn
    (* |- p[t/x] from ht: t in omega; base: p[0/x];  step hn hp: from x in omega and p to p[S(x)/x] *)
    fun natural_induction (x, p) base step ht =
      let
        val body = conj (mem (Var x) omega) p
        val whole = class x body
        fun enter t h1 h2 = impEs (class_intro x body t) [A.member_set h1, andI2 h1 h2]
        val h = impE (class_elim x body (Var x)) (assume (mem (Var x) whole))
        val hn = next_natural (andE1 h)
        val inductive = close_def_with [x] (sy "isIndClass" [whole])
          (andI2 (enter zero zero_natural base) (allInI x whole (enter (next (Var x)) hn (step (andE1 h) (andE2 h)))))
      in andE2 (impE (class_elim x body (A.element ht)) (A.least_in ht inductive)) end
    val hm = assume (mem vm omega)
    val sm = A.member_set hm
    fun own hn = into_next (mem (A.element hn) (next (A.element hn))) (A.member_set hn) [refl (A.element hn)]        (* n in S(n) *)
    fun weaker h = into_next (case concl h of Node (_, _, [u, t]) => mem u (next t) | _ => raise MKTDS "weaker") (A.member_set h) [h]
    fun for_all_natural th = allInI m omega th
    val zero_below = for_all_natural (natural_induction (x, mem zero (next vx)) (own zero_natural) (fn _ => fn h => weaker h) hm)
    val natural_is_transitive =                                       (* all m in omega. all j in m. all k in j. k in m *)
      let val m_trans = open_def (allInE (MKTDSTheoryFiles.theorem "naturals_are_transitive") hm)
      in for_all_natural (allInI j vm (allInI k vj (allInE (open_def (allInE m_trans (assume (mem vj vm)))) (assume (mem vk vj))))) end
    val next_below_next =       (* all n in omega. all j in n. S(j) in S(n) *)
      let
        fun p t = all_in j t (mem (next vj) (next t))
        val empty_ = allInI j zero (raa (mem (next vj) (next zero)) (MKTDSTruthClasses.not_in_empty (assume (mem vj zero))))
        fun step hx hp =
          let
            val hj = assume (mem vj (next vx))
            val v = fresh ()
            val same = swap (mem (next (Var v)) (next (next vx))) v (sym (assume (eq vj vx))) (own (next_natural hx))
          in allInI j (next vx) (orE2 (in_next hj) (weaker (allInE hp (assume (mem vj vx)))) same) end
      in for_all_natural (natural_induction (x, p vx) empty_ step hm) end
    (* two natural numbers are in a third one *)
    val naturals_have_a_bound =
      let
        fun q t n = conj (mem t n) (mem vk n)
        fun p t = ex_in n omega (q t vn)
        val hk = assume (mem vk omega)
        val base = exInI n (q zero vn) (next_natural hk) (andI2 (allInE zero_below hk) (own hk))
        fun step _ hp = obtain hp (fn (w, h) =>
          let val [hw, hx, hk] = parts 3 h
          in exInI n (q (next vx) vn) (next_natural hw) (andI2 (allInE (allInE next_below_next hw) hx) (weaker hk)) end)
        val th = natural_induction (x, p vx) base step (assume (mem vj omega))
      in allInI j omega (allInI k omega th) end

    (* ---- the tower ---- *)
    fun later f a n k = ex_in k n (eq a (value f (Var k)))
    val () =
      let val z = V "z"
      in define_term ("extension_tower", ["d", "f"], class z (ex n (ex a (conjs
           [set vn, set va, eq (Var z) (pair vn va), mem vn omega, disj (mem va vd) (later vf va vn k)])))) end
    val tower = sy "extension_tower" [vd, vf]
    fun stage n = sy "theory_at" [tower, n]
    val limit = image tower omega
    (* all d f. all n in omega. for all sets a: a in T_n iff a in d or a = f(k) for some k in n *)
    val tower_stage =
      let
        val [n', a', k'] = [V "@n", V "@a", V "@k"]
        fun body (n, a) = conj (mem n omega) (disj (mem a vd) (later vf a n k'))
        val spec = (n', a', body (Var n', Var a'))
        val def = unfold [V "@pair", n', a', k'] tower
        val (hn, sa) = (assume (mem vn omega), assume (set va))
        val sets = [A.member_set hn, sa]
        val v = fresh ()
        fun into_tower th = swap (mem (pair vn va) (Var v)) v (sym def) (impE (#1 (in_pairs sets spec (vn, va))) th)
        fun out_tower th = impE (#2 (in_pairs sets spec (vn, va))) (swap (mem (pair vn va) (Var v)) v def th)
        val stage_def = unfold [] (stage vn)
        val here = later vf va vn k
        val cases = disj (mem va vd) here
        val rename = convert (iff (later vf va vn k') here) (by [] (iff here here))
        val h = mem va (stage vn)
        val out = obtain (A.out_of (swap (mem va (Var v)) v stage_def (assume h))) (fn (x, hx) =>
          let val x_is = MKTDSTruthClasses.in_one (andE1 hx)
          in by [out_tower (swap (mem (pair (Var v) va) tower) v x_is (andE2 hx)), rename] cases end)
        val inside = into_tower (by [hn, rename, assume cases] (body (vn, va)))
        val img = A.into_class (va, image tower (one vn)) sa (fn goal => case goal of
            Node ("ExIn", [y], [_, p]) => exInI y p (impE (allE vn S.self_member) (hd sets)) inside | _ => raise MKTDS "image")
        val back = swap (mem va (Var v)) v (sym stage_def) img
      in allIs [d, f] (allInI n omega (allSetI a (iffI (impI h out) (impI cases back)))) end
    fun at_stage hn sa = case (concl hn, concl sa) of
        (Node (_, _, [n, _]), Node (_, _, [a])) => at_with [sa] [a] (allInE (at [vd, vf] tower_stage) hn) | _ => raise MKTDS "at_stage"
    (* the first theory is d, and each next one has one more axiom *)
    val tower_begins =
      let
        val (sa, h) = (assume (set va), later vf va zero k)
        val none = notI h (obtain (assume h) (fn (_, h) => MKTDSTruthClasses.not_in_empty (andE1 h)))
      in allIs [d, f] (allSetI a (by [at_stage zero_natural sa, none] (iff (mem va (stage zero)) (mem va vd)))) end
    val tower_goes_on =
      let
        val (hn, sa) = (assume (mem vn omega), assume (set va))
        val (old, new, last) = (later vf va vn k, later vf va (next vn) k, eq va (value vf vn))
        fun q w = eq va (value vf (Var w))
        val v = fresh ()
        val out = obtain (assume new) (fn (w, h) =>
          orE2 (in_next (andE1 h)) (orI1 last (exInI k (q k) (assume (mem (Var w) vn)) (andE2 h)))
               (orI2 old (swap (q v) v (assume (eq (Var w) vn)) (andE2 h))))
        val back1 = obtain (assume old) (fn (_, h) => exInI k (q k) (weaker (andE1 h)) (andE2 h))
        val back2 = exInI k (q k) (own hn) (assume last)
        val th = by [at_stage (next_natural hn) sa, at_stage hn sa, impI new out, impI old back1, impI last back2]
                   (iff (mem va (stage (next vn))) (disj (mem va (stage vn)) last))
      in allIs [d, f] (allInI n omega (allSetI a th)) end

    val tower_grows =            (* m in n, two natural numbers: T_m is contained in T_n *)
      let
        val (hm, hn, inside) = (assume (mem vm omega), assume (mem vn omega), assume (mem vm vn))
        val h = mem va (stage vm)
        val sa = A.member_set (assume h)
        val (old, new) = (later vf va vm k, later vf va vn k)
        val more = obtain (assume old) (fn (_, h) =>
          exInI k (eq va (value vf vk)) (allInE (allInE (allInE natural_is_transitive hn) inside) (andE1 h)) (andE2 h))
        val th = close_def_with [a] (sub (stage vm) (stage vn)) (allInI a (stage vm)
                   (by [assume h, at_stage hm sa, at_stage hn sa, impI old more] (mem va (stage vn))))
      in allIs [d, f] (allInI m omega (allInI n omega (impI (concl inside) th))) end
    val tower_is_directed =
      let
        val (hj, hk) = (assume (mem vj omega), assume (mem vk omega))
        fun larger (hi, hn, inside) = impE (allInE (allInE (at [vd, vf] tower_grows) hi) hn) inside
        val bound = allInE (allInE naturals_have_a_bound hj) hk
        fun q n = conj (sub (stage vj) (stage n)) (sub (stage vk) (stage n))
        val th = obtain bound (fn (_, h) =>
          let val [hn, h1, h2] = parts 3 h
          in exInI n (q vn) hn (andI2 (larger (hj, hn, h1)) (larger (hk, hn, h2))) end)
      in allIs [d, f] (close_def_with [j, k, n] (sy "isDirected" [tower, omega]) (allInI j omega (allInI k omega th))) end

    (* Example 4: a proof from the union of the tower is a proof from one of its theories. *)
    val proof_in_tower =
      let val h = proof vu va limit
      in prove [u, a, d, f] [h] (impEs (at [vu, va, tower, omega] S.proof_in_directed_union) [at [vd, vf] tower_is_directed, assume h]) end
    val tower_is_consistent =
      let
        val (h, k) = (all_in n omega (consistent (stage vn)), proves limit code_bot)
        val th = with_proof (assume k) (fn (w, hw) =>
          obtain (impE (at [Var w, code_bot, vd, vf] proof_in_tower) hw) (fn (_, hn) =>
            notE (open_def (allInE (assume h) (andE1 hn))) (proves_intro (andE2 hn))))
      in prove [d, f] [h] (close_def_with [] (consistent limit) (notI k th)) end
  end
end;
