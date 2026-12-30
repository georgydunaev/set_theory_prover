(* program/mktds/mktds_true_provability.ML: if "a is provable" is true in the standard model, PA proves a. Untrusted: every theorem is a value of
   MKTDSPedestal.thm. Choices: mktds_added_axiom.ML.dev.md. *)
use "mktds/mktds_proof_number_pairs.ML";
use "mktds/mktds_provability.ML";
structure MKTDSTrueProvability =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure C = MKTDSTreeCodes
    structure D = MKTDSTrueNumbers
    structure E = MKTDSArithmeticEquations
    structure F = MKTDSArithmeticFormulas
    structure G = MKTDSDiagonalLemma
    structure L = MKTDSArithmeticLaws
    structure M = MKTDSArithmeticNumbers
    structure N = MKTDSArithmeticModel
    structure P = MKTDSCertificates
    structure Pr = MKTDSProvability
    structure TW = MKTDSTheoryTowers
    val (numerals, element, set_of) = (A.numerals, A.element, A.member_set)
    val [k, n, e] = List.map V ["k1", "n", "e1"]
    val [vk, vn, ve_] = List.map Var [k, n, e]
    val s = V "s" val vs = Var s
    val omega = TW.omega
    val (h_s, ss) = (N.ha, N.ss)                      (* s is an assignment *)
    fun true_ c = N.true_at c vs
    fun meaning c s = sy "meaning" [c, s]
  in
    (* each number is the value of a numeral *)
    val numerals_reach_numbers =
      let
        fun p n = ex_in k numerals (all s (imp (N.assignment vs) (eq (meaning vk vs) n)))
        val body = all s (imp (N.assignment vs) (eq (meaning vk vs) vn))
        fun reach hk n e = exInI k (all s (imp (N.assignment vs) (eq (meaning vk vs) n))) hk (allI s (impI (concl h_s) e))
        val base = reach E.zero_numeral zero (N.zero_value [ss] vs)
        fun step hn hp = members (hp, fn (hk, h) =>
          let val e = impE (allE vs h) h_s
              val number_ = N.number_of (E.term_of (E.closed_numeral hk)) h_s
              val e' = trans (N.succ_is [set_of hk] (element hk) number_) (cong N.next e)
          in reach (E.succ_numeral hk) (N.next (element hn)) e' end)
      in allInI n omega (TW.natural_induction (n, p vn) base step (assume (mem vn omega))) end
    (* all y a. at an assignment s: "for all y, a" is true if each instance at a numeral is true *)
    val truth_from_numerals =
      let
        val (sy_, sa) = (assume (set vy), assume (set va))
        fun some_instance k = ex e (conj (A.substitution ve_ va vy k) (true_ ve_))
        val h = assume (all_in k numerals (some_instance vk))
        val hn = assume (mem vn omega)
        val at_n = members (allInE numerals_reach_numbers hn, fn (hk, th) => obtain (allInE h hk) (fn (_, h') =>
          let val value_ = impE (allE vs th) h_s
              val th = impE (iffE1 (N.substituted sy_ (E.term_of (E.closed_numeral hk)) (andE1 h') h_s)) (andE2 h')
          in move (fn w => N.true_at va (N.update vs vy w)) value_ th end))
        val th = impE (iffE2 (N.universal_at [ss, sy_, sa] (vy, va, vs))) (allInI n omega at_n)
      in allSetIs [y, a] (impI (concl h) th) end
    (* |- p is true at s, from |- PA proves p *)
    fun sound h = case concl h of
        Node (_, _, [_, p]) => impE (allE vs (impE (allE p N.arithmetic_is_sound) h)) h_s | _ => raise MKTDS "sound"
    fun refuted_ h = case concl h of         (* |- "p implies falsity" is true at s, from |- PA refutes p *)
        Node (_, _, [_, Node (_, _, [p])]) => up_to ["code_neg"] (true_ (oimp p code_bot)) (sound h) | _ => raise MKTDS "refuted_"
    (* |- "for all y, c" is true at s; prove gives |- some e is c with the numeral v for y and true at s *)
    fun some_true (c, y, k) (sub, th) =
      let val e' = case concl sub of Node (_, _, e' :: _) => e' | _ => raise MKTDS "some_true"
      in exI e (conj (A.substitution ve_ c y k) (true_ ve_)) e' (andI2 sub th) end
    fun all_true sets (y, c) (v, th) =
      let val th = allInE (allInI v numerals th) (assume (mem vk numerals))
      in impE (at_with (List.map (is_set sets) [y, c]) [y, c] truth_from_numerals) (allInI k numerals th) end
    fun no c = oimp c code_bot
    (* s an assignment, a in trees. if "a is provable" is true at s, PA proves a *)
    val true_provability_is_proved =
      let
        val ha = assume (mem va M.trees)
        val sa = set_of ha
        val t = Pr.quotation va
        val number_ = allInE Pr.number_of_quotation ha
        val (_, ct, _) = C.number_parts number_
        val (x_, f_) = (P.x_, P.f_)
        val pred = MKTDSProofFormula.predicate
        val goal = proves A.pa va
        val unproved = assume (neg goal)
        val h = assume (true_ (Pr.provable t))
        val (v_i, v_k) = (V "i1", V "k2") val (vi, vk') = (Var v_i, Var v_k)
        val (hi, hk) = (assume (mem vi numerals), assume (mem vk' numerals))
        val (ci, ck) = (E.closed_numeral hi, E.closed_numeral hk)
        val sets0 = [ss, sa, set_of ct, set_of hi, set_of hk]
        fun absent x h = E.not_free_in (is_set [] x) h
        val facts = [absent x_ ct, absent f_ ct, absent f_ ci, absent f_ ck, F.apart x_ f_, F.apart f_ x_]
        val at_i = A.forall f_ (no (A.equal vi (F.pa_pair (A.variable f_) t)))
        val pair_k = F.pa_pair vk' t
        val eq0 = A.equal vi pair_k
        fun truth sets c = N.truth_facts (sets @ sets0) vs c
        (* e' is the proof predicate at i; if it is true, i is no pair (k, t) *)
        fun not_pair (h_sub, true_e, se) =
          let
            val e' = case concl h_sub of Node (_, _, e' :: _) => e' | _ => raise MKTDS "not_pair"
            val absurd = assume (true_ eq0)
            val closed_pair = F.closed_of [ck, ct] pair_k
            val decides = allInE (allInE (MKTDSArithmeticLaws.renamed E.arithmetic_decides_equations) ci) closed_pair
            val (yes, no_) = case concl decides of Node (_, _, [p, q]) => (p, q) | _ => raise MKTDS "decides"
            val when_no = by (refuted_ (assume no_) :: absurd :: truth [] (no eq0)) (bot ())
            val when_yes = members (allInE E.closed_terms_have_values ct, fn (hg, e_t) =>
              let
                val g = element hg
                val hs = [ci, ck, ct, E.closed_numeral hg]
                val pair_ = M.code_pair vk' g
                val e_i = up_to [F.pa_pair_name] (E.Numbers.is vi (M.code_pair vk' t)) (assume yes)
                val pair_is = L.symmetric hs (L.chain hs [e_i, L.rewritten hs [e_t] (M.code_pair vk' t)])
                val both = impEs (allE e' (allInE (allInE (allInE (MKTDSArithmeticLaws.renamed MKTDSProofPairPredicate.pairs_are_decided) hi) hk) hg)) [pair_is, h_sub]
                val fact = case concl both of Node (_, _, [Node (_, _, [p, _]), _]) => p | _ => raise MKTDS "fact"
                val refuted = by (true_e :: refuted_ (impE (andE2 both) (assume (neg fact))) :: truth [se] (no e')) (bot ())
                val proved = members (assume fact, fn (hu, th) => members (th, fn (hb, th) =>
                  let val [_, n2, p] = parts 3 th
                      val same = impEs (at_with [] [g, t, element hb, va] D.equal_trees) [n2, number_, L.symmetric hs e_t]
                  in notE unproved (move (proves A.pa) same (proves_intro p)) end))
              in orE2 (by [] (disj fact (neg fact))) proved refuted end)
            val th = orE2 decides when_yes when_no
          in by (impI (true_ eq0) th :: truth [] (no eq0)) (true_ (no eq0)) end
        val matrix = no (A.equal vi (F.pa_pair (A.variable f_) t))
        val not_formula = A.forall f_ (no (A.equal (A.variable x_) (F.pa_pair (A.variable f_) t)))
        val at_x = oimp pred not_formula
        val at_each = G.put_closed x_ ci Pr.predicate_code (fn h_sub =>
          let
            val se = hd (parts 3 (open_def h_sub))
            val e' = case concl h_sub of Node (_, _, e' :: _) => e' | _ => raise MKTDS "at_each"
            val true_e = assume (true_ e')
            val inside = all_true (se :: sets0) (f_, matrix) (v_k,
                  some_true (matrix, f_, vk') (Pr.put_with facts [] sets0 (no eq0, matrix, f_, vk'), not_pair (h_sub, true_e, se)))
            val sub =          (* [WHY] for a variable first: the predicate is not opened *)
              let val v = fresh () val hv = assume (A.substitution e' (Var v) x_ vi)
                  val th = Pr.put_with facts [hv] (assume (set (Var v)) :: se :: sets0) (oimp e' at_i, oimp (Var v) not_formula, x_, vi)
              in impE (at_with [is_set [] pred] [pred] (allSetI v (impI (concl hv) th))) h_sub end
            val th = by (impI (true_ e') inside :: truth [se] (oimp e' at_i)) (true_ (oimp e' at_i))
          in some_true (at_x, x_, vi) (sub, th) end)
        val all_ = all_true sets0 (x_, at_x) (v_i, at_each)
        val h' = move true_ (unfold (body_variables (Pr.provable t)) (Pr.provable t)) h
        val th = raa_not goal (by (h' :: all_ :: truth [] (no (A.forall x_ at_x))) (bot ()))
      in Pr.given_consistency (allI s (impI (concl h_s) (allInI a M.trees (impI (concl h) th)))) end
  end
end;
