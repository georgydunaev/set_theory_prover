(* program/mktds/mktds_diagonal_predicate.ML: PA decides "the number k is that of a diagonal pair of the tree with the number i". Untrusted:
   every theorem is a value of MKTDSPedestal.thm. Choices: mktds_selector_proofs.ML.dev.md. *)
use "mktds/mktds_proof_predicate.ML";
(* the numerals i of the tree c for x_, and k for the variable w: "k is the number of a diagonal pair of c". [WHY] Any numeral k: the search for the
   least one tries numerals that are no numbers of trees *)
functor MKTDSDiagonalNumbers (val w : MKTDSLanguage.expr) =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSJudgements MKTDSCertificateLaws
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure F = MKTDSArithmeticFormulas
    structure L = MKTDSArithmeticLaws
    structure M = MKTDSArithmeticNumbers
    structure C = MKTDSTreeCodes
    structure D = MKTDSTrueNumbers
    val closed = E.closed_numeral
    fun move f e th = let val z = fresh () in impE (replace z (f (Var z)) e) th end
    fun members (th, k) = obtain th (fn (_, h) => k (andE1 h, andE2 h))
    val [vc, vd, vi, vk] = List.map (Var o V) ["c'", "d'", "i", "k'"]            (* [WHY] the definitions bind the usual names *)
    val d' = (case vd of Var x => x | _ => raise MKTDS "d'")
    val h_name = assume (M.has vc vi)
    val (hc, hi) = M.numbered h_name
    val hk = assume (mem vk A.numerals)
    val number_c = C.numeral_number (hi, h_name, hc)
    val judged = says ("says_diagonal", [vd, vc])
    val code = C.tree_code (fn u => if u = vd then vk else vi) judged               (* the term for the number of the judgement *)
    fun is c = E.shows (A.equal c code)
    val code_closed = F.closed_of [closed hk, closed hi] code
    fun opened u = up_to ["number_says_diagonal"] u
    val body = definiens (unfold (body_variables code) code)
    val tag_tree = (case says ("says_diagonal", [vd, vc]) of u => (case definiens (unfold (body_variables u) u) of Node (_, _, [p, _]) => p | _ => raise MKTDS "tag"))
  in
    val numbers = [(MKTDSCertificates.x_, hi), (w, hk)]
    val body_of_fact = conj (C.is_number vk vd) (fact_of ("says_diagonal", [vd, vc]))
    val fact = ex d' body_of_fact
    type parts = unit
    fun with_parts use = use ()
    fun with_judgement _ use = members (allInE E.closed_terms_have_values code_closed, fn (hn, e) => use (hn, L.symmetric [code_closed, closed hn] e))
    fun named_out _ _ (named, _) = named
    fun named_in _ _ (_, _, no) = no
    fun judgement_is_true (hn, e) =
      let
        val n = A.element hn
        (* n is the number of the judgement about d', if k is that of d' *)
        val number_d = assume (C.is_number vk vd)
        val own = C.number_of [number_d, number_c] judged
        val no = C.with_value own (fn (hm, k1, e1) => C.number_by (#1 (C.number_parts own), closed hn, hm, k1, L.chain [closed hn, code_closed, closed hm] [e, e1]))
        val same = MKTDSCertificateLaws.judgement_is_true (("says_diagonal", [vd, vc]), [#1 (C.number_parts number_d), hc]) (hn, no)
        val back = impI fact (obtain (assume fact) (fn (x, th) =>
          impEs (allE (Var x) (allI d' (impIs [C.is_number vk vd, fact_of ("says_diagonal", [vd, vc])] (impE (iffE2 same) (assume (fact_of ("says_diagonal", [vd, vc]))))))) [andE1 th, andE2 th]))
        val out = impI (true_number n) (D.out_numbers (assume (true_number n)) (fn (hj, no') =>
          let
            val j = A.element hj
            (* the number n of j is that of the pair (tag, (k, i)) *)
            val no' = C.with_value no' (fn (hm, k1, e1) =>
              let val hs = [closed hn, code_closed, closed hm]
              in C.number_by (#1 (C.number_parts no'), code_closed, hm, k1, L.chain hs [L.symmetric hs e, e1]) end)
            val no' = opened (C.is_number body j) no'
            (* use gets |- j' = u, where j' is the tree of the number h: |- isNumberOf(c, j'), and u is built as c is from the trees in known: theorems
               |- isNumberOf(c', t). A leaf c' with no tree in it gets a new one. *)
            fun unpack known (c, h) use =
              let val t = (case concl h of Node (_, _, [_, t]) => t | _ => raise MKTDS "unpack") in
              case List.find (fn k => (case concl k of Node (_, _, [c', _]) => c' = c | _ => false)) known of
                SOME k => let val s = (case concl k of Node (_, _, [_, s]) => s | _ => raise MKTDS "unpack")
                  in use (known, impEs (at_with [] [c, c, t, s] D.equal_trees) [h, k, L.reflexive [#2 (C.number_parts k)] c]) end
              | NONE => (case c of
                  Node ("pa_pair", _, [p, q]) => D.with_parts_of (code_is_closed p, code_is_closed q) h (fn (_, _, e, h1, h2) =>
                    unpack known (p, h1) (fn (known, e1) => unpack known (q, h2) (fn (known, e2) =>
                      use (known, move (fn w => eq t (pair (left e1) w)) e2 (move (fn w => eq t (pair w (right e2))) e1 e)))))
                | _ => use (h :: known, refl t)) end
            and code_is_closed c = F.closed_of [closed hk, closed hi] c
            and left e = (case concl e of Node (_, _, [_, t]) => t | _ => raise MKTDS "unpack")
            and right e = (case concl e of Node (_, _, [s, _]) => s | _ => raise MKTDS "unpack")
          in unpack [number_c, C.number_of [] tag_tree] (body, no') (fn (known, e) =>
               let
                 val number_x = hd known
                 val hx = #1 (C.number_parts number_x)
                 val judged' = says ("says_diagonal", [A.element hx, vc])
                 val e = move (fn w => eq j w) (sym (unfold (body_variables judged') judged')) e
                 val facts = true_facts [A.member_set hx, A.member_set hc] (move (fn w => mem w truths) e hj)
               in exI d' body_of_fact (A.element hx) (andI2 number_x (List.last facts)) end) end))
      in iffI out back end
  end
end;
structure MKTDSDiagonalPredicate = MKTDSJudgementPredicate (structure P0 = MKTDSDiagonalFormula structure K = MKTDSDiagonalNumbers (val w = MKTDSCertificates.w_));
structure MKTDSDiagonalCopyPredicate = MKTDSJudgementPredicate (structure P0 = MKTDSDiagonalCopy structure K = MKTDSDiagonalNumbers (val w = MKTDSCertificates.t_));
