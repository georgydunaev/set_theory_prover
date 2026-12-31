(* program/mktds/mktds_judgements.ML: the notion "u is a proof of a in PA" as a set of trees that a list of rules builds. Untrusted: every
   theorem is a value of MKTDSPedestal.thm. Choices: mktds_selector_proofs.ML.dev.md.

   A judgement is a tree that says one fact, such as "t is a term". true_judgements holds the judgements whose fact is true. Each rule leads
   from true judgements to a true judgement (rule_is_sound), and each true judgement is reached by a rule from judgements with smaller
   numbers (by_rules). So a formula of PA can check a finite list of judgements. *)
use "mktds/mktds_proof_rules.ML";
use "mktds/mktds_arithmetic_formulas.ML";
use "mktds/mktds_tree_order.ML";
use "mktds/mktds_set_theory.ML";
structure MKTDSJudgements =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure ST = MKTDSSetTheory
    structure K = MKTDSArithmeticBounds
    structure M = MKTDSArithmeticNumbers
    structure O = MKTDSTreeOrder
    structure R = MKTDSProofRules
    structure S = MKTDSSelectorProofs
    structure U = MKTDSSubstitutionValues
    structure V' = MKTDSMetalemmaVerifier
    val [e, p, q, t] = List.map V ["e", "p", "q", "t"]
    val [ve, vp, vq, vt] = List.map Var [e, p, q, t]
    val (trees, names, terms, pa) = (M.trees, A.names, A.terms, A.pa)
    fun tr u = mem u trees
    val variable = A.variable
    val sub_ = A.substitution
  in
    (* ---- parts of trees ---- *)
    val parts_are_trees =
      let
        val [p, q] = List.map V ["p", "q"]      (* a and b are bound in the clauses *)
        val [vp, vq] = List.map Var [p, q]
        fun says u = all_sets [p, q] (imp (eq u (pair vp vq)) (conj (tr vp) (tr vq)))
        val [sa, sb] = List.map (assume o set) [vp, vq]
        fun none u no = allSetIs [p, q] (let val e = eq u (pair vp vq) in impI e (raa (conj (tr vp) (tr vq)) (no (assume e))) end)
        val at0 = none zero (fn e => notE (impE (at_with [sa, sb] [vp, vq] MKTDSSetFacts.pair_is_not_empty) sa) (sym e))
        val at1 = none (one zero) (fn e => notE (at_with [sa, sb] [vp, vq] M.pair_is_not_one) (sym e))
        fun at2 [(h1, _), (h2, _)] =
              let val u = pair (A.element h1) (A.element h2)
                  val e = eq u (pair vp vq)
                  val (e1, e2) = pair_parts (sa :: sb :: List.map A.member_set [h1, h2]) (assume e)
              in allSetIs [p, q] (impI e (andI2 (move tr e1 h1) (move tr e2 h2))) end
          | at2 _ = raise MKTDS "parts_are_trees"
        val th = K.least_induction ("isTreeClosed", trees) says [fn _ => at0, fn _ => at1, at2]
        val h = assume (tr (pair va vb))
        val sets = List.map (assume o set) [va, vb]
      in allSetIs [a, b] (impI (concl h) (impE (at_with sets [va, vb] (allInE th h)) (refl (pair va vb)))) end
    (* the trees that a tree is built from: |- u in trees for the variables and other parts without a definition *)
    fun tree_parts sets h =
      let val u = A.element h
      in if not (O.has_variables u) then [] else case u of
          Node ("pair", _, [s, t]) =>
            let val th = impE (at_with (List.map (is_set sets) [s, t]) [s, t] parts_are_trees) h in tree_parts sets (andE1 th) @ tree_parts sets (andE2 th) end
        | Var _ => [h]
        | _ => let val (u', e) = O.view u in if u' = u then [h] else tree_parts sets (move tr e h) end end
    val terms_are_trees = K.least_induction ("isTermClosed", terms) tr
      let
        fun tree1 f [(_, SOME p)] = M.tree [p] (f (A.element p)) | tree1 _ _ = raise MKTDS "terms_are_trees"
        fun tree2 f [(_, SOME p), (_, SOME q)] = M.tree [p, q] (f (A.element p) (A.element q)) | tree2 _ _ = raise MKTDS "terms_are_trees"
      in [fn hs => M.tree [M.name_tree (#1 (hd hs))] (variable (A.element (#1 (hd hs)))), fn _ => M.tree [] A.pa_zero, tree1 A.succ, tree2 A.plus, tree2 A.times] end

    (* ---- quotations ----
       (q, c) in tree_quotations: q is the closed term that is built for the number of the tree c as c is built from ∅ and {∅}. [WHY] Not the
       numeral of this number: rules on trees can check this term, and the quotation of a pair is made from the quotations of its parts. *)
    fun quotes q c = mem (pair q c) (sy "tree_quotations" [])
    val quoted_pair = MKTDSArithmeticFormulas.pa_pair
    val () = define_form ("isTreeQuotationClosed", ["r"], conjs
      [mem (pair A.pa_zero zero) vr, mem (pair (A.succ A.pa_zero) (one zero)) vr,
       all_sets [p, a, q, b] (imps [mem (pair vp va) vr, mem (pair vq vb) vr] (mem (pair (quoted_pair vp vq) (pair va vb)) vr))])
    val () = define_term ("tree_quotations", [], class x (all r (imp (sy "isTreeQuotationClosed" [vr]) (mem vx vr))))
    val quotations = sy "tree_quotations" []
    fun quotation_clause i z sets vs ths = V'.clause quotations i z sets vs ths
    val quotation_of_zero = quotation_clause 0 (pair A.pa_zero zero) [] [] []
    val quotation_of_one = quotation_clause 1 (pair (A.succ A.pa_zero) (one zero)) [] [] []
    fun quotation_of_pair sets (h1, h2) = case (A.element h1, A.element h2) of
        (Node (_, _, [p, a]), Node (_, _, [q, b])) => quotation_clause 2 (pair (quoted_pair p q) (pair a b)) sets [p, a, q, b] [h1, h2]
      | _ => raise MKTDS "quotation_of_pair"
    (* isDiagonal(w, c): w is the pair of e and q, where q is the quotation of c, and e is c with q put for the variable with the empty name *)
    val () = define_form ("isDiagonal", ["w", "c"], ex e (ex q (conjs [eq (Var (V "w")) (pair ve vq), set vq, quotes vq vc, sub_ ve vc zero vq])))

    (* |- isDiagonal((e, q), c), from |- isSet q, |- quotes q c and |- e is c with q for the variable with the empty name *)
    fun diagonal_intro (e', q', c') hs =
      let
        fun body (e, q) = conjs [eq (pair e' q') (pair e q), set q, quotes q c', sub_ e c' zero q]
      in close_def_with [e, q] (sy "isDiagonal" [pair e' q', c']) (exI e (ex q (body (ve, vq))) e' (exI q (body (e', vq)) q' (andIs (refl (pair e' q') :: hs)))) end

    (* ---- judgements ----
       [WHY] The arguments stand in an order, and some of them several times, for which the premises of each rule have smaller numbers than its
       conclusion: a premise fits into the conclusion part by part. 0 and S(variable u) are there since "0 is put for y" and "S(y) is put for y"
       are premises of the axiom of induction. *)
    val tags = let fun next 0 t = [] | next n t = t :: next (n - 1) (pair zero t) in zero :: next 12 (one zero) end
    fun padded u = pair u (pair u (pair (pair A.pa_zero (A.succ (variable u))) (pair u u)))
    val kinds =     (* the name, the number of arguments, the body, and the facts that make it true *)
      [("says_tree", 1, fn us => hd us, fn us => []),
       ("says_name", 1, fn us => hd us, fn us => [mem (hd us) names]),
       ("says_different", 2, fn us => pair (hd us) (List.nth (us, 1)), fn us => [neg (eq (hd us) (List.nth (us, 1)))]),
       ("says_quotation", 2, fn us => pair (hd us) (List.nth (us, 1)), fn us => [quotes (hd us) (List.nth (us, 1))]),
       ("says_term", 1, fn us => hd us, fn us => [mem (hd us) terms]),
       ("says_absent", 2, fn us => pair (hd us) (List.nth (us, 1)), fn us => [not_free (hd us) (List.nth (us, 1))]),
       ("says_substitution", 4, fn [e, c, y, t] => pair c (pair y (pair t (pair e c))) | _ => raise MKTDS "kinds", fn [e, c, y, t] => [sub_ e c y t] | _ => raise MKTDS "kinds"),
       ("says_axiom", 1, fn us => padded (hd us), fn us => [mem (hd us) pa]),
       ("says_proof", 2, fn us => pair (pair (hd us) (List.nth (us, 1))) (padded (hd us)), fn us => [proof (hd us) (List.nth (us, 1)) pa]),
       ("says_diagonal", 2, fn us => let val (w, c) = (hd us, List.nth (us, 1)) in pair c (pair w (pair w (pair w c))) end,
          fn us => [sy "isDiagonal" us]),
       ("says_set_axiom", 1, fn us => padded (hd us), fn us => [mem (hd us) ST.set_axioms]),
       ("says_assumption", 1, fn us => pair (padded (hd us)) (padded (hd us)), fn us => [mem (hd us) ST.assumptions]),
       ("says_set_proof", 2, fn us => let val (w, c) = (hd us, List.nth (us, 1)) in pair (pair w (oimp w c)) (pair (padded w) (pair (padded w) c)) end, fn us => [sy "isSetProof" us])]
    fun kind s = valOf (List.find (fn (s', _, _, _) => s' = s) kinds)
    fun tag_of s = let fun at ((s', _, _, _) :: ks, t :: ts) = if s' = s then t else at (ks, ts) | at _ = raise MKTDS "tag_of" in at (kinds, tags) end
    fun says (s, us) = sy s us
    fun arguments s = List.map Var (List.take ([a, b, c, d], #2 (kind s)))
    val () = List.app (fn (s, n, body, _) => define_term (s, List.take (["a", "b", "c", "d"], n), pair (tag_of s) (body (arguments s)))) kinds
    val () = constructors := !constructors @ List.map #1 kinds
    fun facts (s, us) = List.map tr us @ #4 (kind s) us
    fun form (s, _, _, _) = let val us = arguments s in (List.map (fn Var x => x | _ => a) us, andIs_ (eq vz (says (s, us)) :: facts (s, us))) end
    and andIs_ ps = conjs ps
    fun true_kind s = "true_" ^ s          (* true_says_name(z): z is says_name(a) for a name a, and so for each kind *)
    val () = List.app (fn (k as (s, _, _, _)) => define_form (true_kind s, ["z"], R.form (form k))) kinds
    val () = define_term ("true_judgements", [], class z (ors (List.map (fn (s, _, _, _) => sy (true_kind s) [vz]) kinds)))
    val truths = sy "true_judgements" []
    fun true_ (s, us) = mem (says (s, us)) truths
    fun position s = let fun at i ((s', _, _, _) :: ks) = if s' = s then i else at (i + 1) ks | at _ [] = raise MKTDS "position" in at 0 kinds end
    (* |- the judgement is true, from its facts *)
    fun state (s, us) hs =
      let
        val ts = List.take (hs, length us)
        val sets = List.map A.member_set ts
        val u = says (s, us)
      in A.into_class (u, truths) (is_set sets u) (fn goal =>
           let
             (* the form at u: the class variable is replaced *)
             val whole = case goal of Node ("Or", _, ps) => List.nth (ps, position s) | _ => raise MKTDS "state"
             val ys = body_variables whole            (* new names at each call, so they are kept *)
             val definition = unfold ys whole
             val p = case concl definition of Node ("Eq", _, _) => raise MKTDS "state" | Node (_, _, [_, p]) => p | _ => raise MKTDS "state"
             fun body (Node ("Ex", [x], [p])) = let val (xs, p) = body p in (x :: xs, p) end | body p = ([], p)
             val (xs, p) = body p
           in by [close_def_with ys whole (R.ex_intro xs p us (andIs (refl u :: hs)))] goal end) end
    fun fact_list n th = if n = 1 then [th] else andE1 th :: fact_list (n - 1) (andE2 th)
    (* from |- u in true_judgements: goal, where use (s, us) e hs proves it for the case u = says (s, us), with |- e and the facts hs *)
    fun by_kinds h goal use =
      let
        val th = A.out_of h
        fun case_ (k as (s, n, _, _), p) =
          let
            fun go us th = if length us = n
              then let val e :: hs = fact_list (1 + length (facts (s, us))) th in use (s, us) e hs end
              else obtain th (fn (w, th) => go (us @ [Var w]) th)
          in go [] (open_def (assume p)) end
      in orE goal th (List.map case_ (ListPair.zip (kinds, case concl th of Node ("Or", _, ps) => ps | _ => raise MKTDS "by_kinds"))) end
    (* different tags *)
    fun different_tags sets (s, t) = (* |- not s = t *)
      if s = zero then (case t of Node ("pair", _, [a, b]) =>
            let val e = assume (eq s t) in notI (concl e) (notE (impE (at_with (List.map (is_set sets) [a, b]) [a, b] MKTDSSetFacts.pair_is_not_empty) (is_set sets a)) (sym e)) end
          | _ => zero_is_not_one)
      else if t = zero then turned_ (different_tags sets (t, s))
      else case (s, t) of
          (Node ("pair", _, [_, s']), Node ("pair", _, [_, t'])) =>
            let val e = assume (eq s t) in notI (concl e) (notE (different_tags sets (s', t')) (#2 (pair_parts sets e))) end
        | (Node ("pair", _, _), _) => turned_ (different_tags sets (t, s))
        | (_, Node ("pair", _, [a, b])) => let val e = assume (eq s t) in notI (concl e) (notE (at_with (List.map (is_set sets) [a, b]) [a, b] M.pair_is_not_one) (sym e)) end
        | _ => raise MKTDS "different_tags"
    and turned_ th = case concl th of Node (_, _, [Node (_, _, [s, t])]) => let val e = assume (eq t s) in notI (concl e) (notE th (sym e)) end | _ => raise MKTDS "turned_"
    val tag_theorems =
      List.map (fn (s, t) => ((s, t), different_tags [] (tag_of s, tag_of t)))
        (List.concat (List.map (fn (s, _, _, _) => List.mapPartial (fn (t, _, _, _) => if s = t then NONE else SOME (s, t)) kinds) kinds))
    fun opened_says th = up_to (List.map #1 kinds) (let val (q, _, _) = opened (List.map #1 kinds) (concl th) in q end) th
    (* the facts of a judgement that is true: a theorem for each kind. The arguments of a judgement can be read off *)
    fun arguments_equal sets (s, us, us') e =      (* |- u = u' for the arguments, from |- says (s, us) = says (s, us') *)
      let
        val e = #2 (pair_parts sets (opened_says e))
        fun go e = case concl e of
            Node (_, _, [Node ("pair", _, _), Node ("pair", _, _)]) => let val (e1, e2) = pair_parts sets e in go e1 @ go e2 end
          | _ => [e]
        val es = go e
      in List.map (fn (u, u') => valOf (List.find (fn e => concl e = eq u u') es)) (ListPair.zip (us, us')) end
    val fact_theorems =
      List.map (fn (s, n, _, _) =>
        let
          val us = arguments s
          val sets = List.map (assume o set) us
          val h = assume (true_ (s, us))
          val goal = andIs_ (facts (s, us))
          val th = by_kinds h goal (fn (s', us') => fn e => fn hs =>
            let val sets = sets @ List.map A.member_set (List.take (hs, length us')) in
              if s' <> s then
                let val (e1, _) = pair_parts sets (opened_says e)
                in raa goal (notE (#2 (valOf (List.find (fn (p, _) => p = (s, s')) tag_theorems))) e1) end
              else
                let
                  val es = arguments_equal sets (s, us, us') e
                  val zs = List.map (fn _ => fresh ()) us
                  val body = andIs_ (facts (s, List.map Var zs))
                  (* one argument after the other: u' becomes u *)
                  fun go _ [] th = th
                    | go i (e :: es) th =
                        let fun f w = List.foldl (fn ((z, v), p) => put [] v z p) body
                              (ListPair.zip (zs, List.tabulate (n, fn k => if k < i then List.nth (us, k) else if k = i then w else List.nth (us', k))))
                        in go (i + 1) es (move f (sym e) th) end
                in go 0 es (andIs hs) end end)
        in (s, allSetIs (List.map (fn Var x => x | _ => a) us) (impI (concl h) th)) end) kinds
    (* the facts from |- the judgement (s, us) is true *)
    fun true_facts sets h = case A.element h of
        Node (s, _, us) => fact_list (length (facts (s, us))) (impE (at_with (List.map (is_set sets) us) us (#2 (valOf (List.find (fn (s', _) => s' = s) fact_theorems)))) h)
      | _ => raise MKTDS "true_facts"

    (* ---- the rules ----
       A rule has n variables, which stand for trees; a conclusion; premises; and a proof of the
       fact of the conclusion from the facts of the premises. rules_of us are the parts of a rule at the terms us. *)
    type judgement = string * expr list
    type rule = {name : string, n : int, conclusion : expr list -> judgement, premises : expr list -> judgement list, prove : expr list * thm list * thm list -> thm list}
    fun put_in facts subs sets (c, y, t) = E.given sets (S.substitution_theorem_with (facts, subs) sets y t c)
    fun bad _ = raise MKTDS "rule"
    val (N, T) = (fn u => ("says_name", [u]), fn u => ("says_term", [u]))
    fun absent_ x c = ("says_absent", [x, c])
    fun put_ (e, c, y, t) = ("says_substitution", [e, c, y, t])
    fun ax u = ("says_axiom", [u])
    fun pr_ (u, a) = ("says_proof", [u, a])
    fun rule name n conclusion premises prove : rule =
      {name = name, n = n, conclusion = conclusion, premises = premises, prove = prove}
    val none = fn _ => []
    fun tree_rule name n f = rule name n (fn us => ("says_tree", [f us])) none (fn _ => [])
    fun from_name name f close = rule name 1 (fn us => N (f (hd us))) (fn us => [N (hd us)]) (fn (_, _, hs) => [close (hd hs)])
    fun one1 us = hd us
    val sets_of = List.map A.member_set
    val tree_rules = [tree_rule "tree_zero" 0 (fn _ => zero), tree_rule "tree_one" 0 (fn _ => one zero), tree_rule "tree_pair" 2 (fn us => pair (hd us) (List.nth (us, 1)))]
    val name_rules =
      [rule "name_empty" 0 (fn _ => N zero) none (fn _ => [A.empty_name]), from_name "name_bit0" (fn u => sy "bit0" [u]) A.name_bit0, from_name "name_bit1" (fn u => sy "bit1" [u]) A.name_bit1]
    (* [WHY] "x is not y" is a judgement with rules, and not a condition of the rules that need it: so each rule has only true judgements as premises *)
    fun D u v = ("says_different", [u, v])
    val difference_rules =
      let
        fun leaf name n s t = rule name n (fn us => D (s us) (t us)) none (fn (us, ts, _) => [different_tags (sets_of ts) (s us, t us)])
        fun two us = pair (hd us) (List.nth (us, 1))
        val (at0, at1) = (fn _ => zero, fn _ => one zero)
        fun part name i = rule name 4 (fn [a, b, c, d] => D (pair a b) (pair c d) | _ => bad ()) (fn us => [D (List.nth (us, i)) (List.nth (us, i + 2))])
          (fn ([a, b, c, d], ts, hs) => let val e = eq (pair a b) (pair c d) val both = pair_parts (sets_of ts) (assume e)
              in [notI e (notE (hd hs) ((if i = 0 then #1 else #2) both))] end | _ => bad ())
      in [leaf "different_zero_one" 0 at0 at1, leaf "different_one_zero" 0 at1 at0, leaf "different_zero_pair" 2 at0 two, leaf "different_pair_zero" 2 two at0,
          leaf "different_one_pair" 2 at1 two, leaf "different_pair_one" 2 two at1, part "different_first" 0, part "different_second" 1] end
    fun Q q c = ("says_quotation", [q, c])
    val quotation_rules =
      [rule "quotation_zero" 0 (fn _ => Q A.pa_zero zero) none (fn _ => [quotation_of_zero]),
       rule "quotation_one" 0 (fn _ => Q (A.succ A.pa_zero) (one zero)) none (fn _ => [quotation_of_one]),
       rule "quotation_pair" 4 (fn [p, a, q, b] => Q (quoted_pair p q) (pair a b) | _ => bad ()) (fn [p, a, q, b] => [Q p a, Q q b] | _ => bad ())
         (fn (_, ts, [h1, h2]) => [quotation_of_pair (sets_of ts) (h1, h2)] | _ => bad ())]
    fun two_terms name f close = rule name 2 (fn [a, b] => T (f a b) | _ => bad ()) (fn us => List.map T us) (fn (_, _, [h, h']) => [close h h'] | _ => bad ())
    val term_rules =
      [rule "term_variable" 1 (fn us => T (variable (one1 us))) (fn us => [N (one1 us)]) (fn (_, _, hs) => [A.variable_term (hd hs)]),
       rule "term_zero" 0 (fn _ => T A.pa_zero) none (fn _ => [A.zero_term]),
       rule "term_successor" 1 (fn us => T (A.succ (one1 us))) (fn us => [T (one1 us)]) (fn (_, _, hs) => [A.succ_term (hd hs)]),
       two_terms "term_sum" A.plus A.plus_term, two_terms "term_product" A.times A.times_term]
    fun no_free facts sets x c = E.given sets (#not_free (MKTDSSideConditions.prover (facts @ sets)) x c)
    val absence_rules =
      [rule "absent_variable" 2 (fn [x, y] => absent_ x (variable y) | _ => bad ()) (fn us => [("says_different", us)])
         (fn ([x, y], ts, hs) => [no_free hs (sets_of ts) x (variable y)] | _ => bad ()),
       rule "absent_constant" 2 (fn [x, y] => absent_ x (sy "code_const" [y]) | _ => bad ()) none (fn ([x, y], ts, _) => [no_free [] (sets_of ts) x (sy "code_const" [y])] | _ => bad ()),
       rule "absent_application" 3 (fn [x, a, b] => absent_ x (code_app a b) | _ => bad ()) (fn [x, a, b] => [absent_ x a, absent_ x b] | _ => bad ())
         (fn ([x, a, b], ts, hs) => [no_free hs (sets_of ts) x (code_app a b)] | _ => bad ()),
       rule "absent_bound" 2 (fn [x, a] => absent_ x (code_bind x a) | _ => bad ()) none (fn ([x, a], ts, _) => [no_free [] (sets_of ts) x (code_bind x a)] | _ => bad ()),
       rule "absent_binder" 3 (fn [x, y, a] => absent_ x (code_bind y a) | _ => bad ()) (fn [x, y, a] => [absent_ x a] | _ => bad ())
         (fn ([x, y, a], ts, hs) => [K.by_cases x y (fn e => move (fn w => not_free x (code_bind w a)) e (no_free [] (sets_of ts) x (code_bind x a)))
                                          (fn no => no_free (no :: hs) (sets_of ts) x (code_bind y a))] | _ => bad ())]
    val substitution_rules =
      [rule "put_variable" 2 (fn [x, t] => put_ (t, variable x, x, t) | _ => bad ()) none (fn ([x, t], ts, _) => [put_in [] [] (sets_of ts) (variable x, x, t)] | _ => bad ()),
       rule "put_absent" 3 (fn [x, t, c] => put_ (c, c, x, t) | _ => bad ()) (fn [x, t, c] => [absent_ x c] | _ => bad ())
         (fn ([x, t, c], ts, hs) => [put_in hs [] (sets_of ts) (c, x, t)] | _ => bad ()),
       rule "put_application" 6 (fn [x, t, a, b, p, q] => put_ (code_app p q, code_app a b, x, t) | _ => bad ())
         (fn [x, t, a, b, p, q] => [put_ (p, a, x, t), put_ (q, b, x, t)] | _ => bad ())
         (fn ([x, t, a, b, _, _], ts, hs) => [put_in [] hs (sets_of ts) (code_app a b, x, t)] | _ => bad ()),
       rule "put_binder" 5 (fn [x, t, y, a, p] => put_ (code_bind y p, code_bind y a, x, t) | _ => bad ())
         (fn [x, t, y, a, p] => [("says_different", [y, x]), absent_ y t, put_ (p, a, x, t)] | _ => bad ())
         (fn ([x, t, y, a, _], ts, [no, h, h']) => [put_in [turned_ no, no, h] [h'] (sets_of ts) (code_bind y a, x, t)] | _ => bad ())]
    (* ---- the axioms of PA ---- *)
    val forall = A.forall
    fun member name q ts us hs = [A.axiom_member name q (sets_of ts) us (hs @ sets_of ts @ [refl q])]
    fun propositional_rule name n f = rule name n (fn us => ax (f us)) none (fn (us, ts, _) => member "propositional_axioms" (f us) ts (List.take (us @ [hd us, hd us], 3)) [])
    fun equation_rule name (scheme, k) n =     (* n = 1: the second term occurs nowhere, and is taken 0 *)
      let fun q us = List.nth (#2 (valOf (List.find (fn (s, _) => s = scheme) A.equations)) (hd us, if n = 1 then A.pa_zero else List.nth (us, 1)), k)
      in rule name n (fn us => ax (q us)) (fn us => List.map T us)
           (fn (us, ts, hs) => let val us' = if n = 1 then us @ [A.pa_zero] else us in member scheme (q us) ts us' (if n = 1 then hs @ [A.zero_term] else hs) end) end
    val distribution = fn (y, a, b) => oimp (forall y (oimp a b)) (oimp (forall y a) (forall y b))
    val axiom_rules =
      [propositional_rule "axiom_first" 2 (fn us => sy "axiom_k" us), propositional_rule "axiom_second" 3 (fn us => sy "axiom_s" us),
       propositional_rule "axiom_classical" 1 (fn us => sy "axiom_dn" us),
       rule "axiom_instance" 4 (fn [y, c, t, e] => ax (oimp (forall y c) e) | _ => bad ()) (fn [y, c, t, e] => [N y, T t, put_ (e, c, y, t)] | _ => bad ())
         (fn (_, _, [hy, ht, hs]) => [A.instantiation_member hy ht hs] | _ => bad ()),
       rule "axiom_distribution" 3 (fn [y, a, b] => ax (distribution (y, a, b)) | _ => bad ()) (fn us => [N (hd us)])
         (fn (us as [y, a, b], ts, hs) => member "distribution_axioms" (distribution (y, a, b)) ts us hs | _ => bad ()),
       rule "axiom_vacuous" 2 (fn [y, a] => ax (oimp a (forall y a)) | _ => bad ()) (fn [y, a] => [N y, absent_ y a] | _ => bad ())
         (fn (us as [y, a], ts, hs) => member "vacuous_axioms" (oimp a (forall y a)) ts us hs | _ => bad ()),
       rule "axiom_reflexivity" 1 (fn us => ax (A.equal (hd us) (hd us))) (fn us => [T (hd us)]) (fn (us, ts, hs) => member "reflexivity_axioms" (A.equal (hd us) (hd us)) ts us hs),
       rule "axiom_replacement" 6 (fn [y, c, s, t, a, b] => ax (oimp (A.shown_context y c) (oimp (A.equal s t) (oimp a b))) | _ => bad ())
         (fn [y, c, s, t, a, b] => [N y, T s, T t, put_ (a, c, y, s), put_ (b, c, y, t)] | _ => bad ())
         (fn (us as [y, c, s, t, a, b], ts, hs) => member "replacement_axioms" (oimp (A.shown_context y c) (oimp (A.equal s t) (oimp a b))) ts us hs | _ => bad ()),
       rule "axiom_induction" 4 (fn [y, c, a, e] => ax (oimp a (oimp (forall y (oimp c e)) (forall y c))) | _ => bad ())
         (fn [y, c, a, e] => [N y, put_ (a, c, y, A.pa_zero), put_ (e, c, y, A.succ (variable y))] | _ => bad ())
         (fn (us as [y, c, a, e], ts, hs) => member "induction_axioms" (oimp a (oimp (forall y (oimp c e)) (forall y c))) ts us hs | _ => bad ()),
       equation_rule "axiom_not_zero" ("successor_axioms", 0) 1, equation_rule "axiom_injective" ("successor_axioms", 1) 2,
       equation_rule "axiom_plus_zero" ("addition_axioms", 0) 1, equation_rule "axiom_plus_successor" ("addition_axioms", 1) 2,
       equation_rule "axiom_times_zero" ("multiplication_axioms", 0) 1, equation_rule "axiom_times_successor" ("multiplication_axioms", 1) 2,
       rule "axiom_general" 2 (fn [y, a] => ax (forall y a) | _ => bad ()) (fn [y, a] => [N y, ax a] | _ => bad ())
         (fn ([y, a], ts, [hy, ha]) => [A.in_least (forall y a, pa) (is_set (sets_of ts) (forall y a)) (fn (cs, lift) => allInE (allInE (List.last cs) hy) (lift ha))] | _ => bad ())]
    val proof_rules =
      [rule "proof_axiom" 1 (fn us => pr_ (by_axiom (hd us), hd us)) (fn us => [ax (hd us)]) (fn (us, ts, hs) => [impE (at_with (sets_of ts) [pa, hd us] axiom_lemma) (hd hs)]),
       rule "proof_detachment" 4 (fn [u, v, a, c] => pr_ (by_mp u v, a) | _ => bad ()) (fn [u, v, a, c] => [pr_ (u, oimp c a), pr_ (v, c)] | _ => bad ())
         (fn ([u, v, a, c], ts, hs) => [impEs (at_with (sets_of ts) [pa, u, v, c, a] mp_lemma) hs] | _ => bad ())]
    val diagonal_rules =
      [rule "diagonal" 3 (fn [e, q, c] => ("says_diagonal", [pair e q, c]) | _ => bad ()) (fn [e, q, c] => [Q q c, put_ (e, c, zero, q)] | _ => bad ())
         (fn ([e, q, c], ts, hs) =>
              [diagonal_intro (e, q, c) (is_set (sets_of ts) q :: hs)] | _ => bad ())]
    (* ---- the axioms for sets, and their conjunctions (mktds_set_theory.ML) ---- *)
    fun sx u = ("says_set_axiom", [u])
    fun as_ u = ("says_assumption", [u])
    fun set_member name q ts us hs = [ST.axiom_member name q (sets_of ts) us (hs @ sets_of ts @ [refl q])]
    (* the axioms that PA and the set axioms share are rules for each of them *)
    fun set_scheme name n f premises scheme witnesses = rule name n (fn us => sx (f us)) premises (fn (us, ts, hs) => set_member scheme (f us) ts (witnesses us) hs)
    val set_axiom_rules =
      let
        fun propositional name n f = set_scheme name n f none "propositional_axioms" (fn us => List.take (us @ [hd us, hd us], 3))
        fun same us = us
        fun distribution_ us = case us of [y, a, b] => distribution (y, a, b) | _ => bad ()
        fun vacuous us = case us of [y, a] => oimp a (forall y a) | _ => bad ()
        fun replacement us = case us of [y, c, s, t, a, b] => oimp (A.shown_context y c) (oimp (A.equal s t) (oimp a b)) | _ => bad ()
        fun induction us = case us of [y, c, a, e] => oimp a (oimp (forall y (oimp c e)) (forall y c)) | _ => bad ()
        fun guarded us = case us of [y, c, u, e] => ST.guarded u y c e | _ => bad ()
        fun set_instance us = case us of [y, c, t, e] => ST.set_instance t y c e | _ => bad ()
        fun set_distribution us = case us of [y, a, b] => ST.set_distribution y a b | _ => bad ()
        fun set_vacuous us = case us of [y, a] => ST.set_vacuous y a | _ => bad ()
        fun general name for_sets =
          let val f = if for_sets then ST.for_all_sets else forall
          in rule name 2 (fn [y, a] => sx (f y a) | _ => bad ()) (fn [y, a] => [N y, sx a] | _ => bad ())
               (fn (_, _, [hy, ha]) => [ST.general_member for_sets hy ha] | _ => bad ()) end
      in [propositional "set_first" 2 (fn us => sy "axiom_k" us), propositional "set_second" 3 (fn us => sy "axiom_s" us), propositional "set_classical" 1 (fn us => sy "axiom_dn" us),
          set_scheme "set_distribution_numbers" 3 distribution_ (fn us => [N (hd us)]) "distribution_axioms" same,
          set_scheme "set_vacuous_numbers" 2 vacuous (fn [y, a] => [N y, absent_ y a] | _ => bad ()) "vacuous_axioms" same,
          set_scheme "set_replacement" 6 replacement (fn [y, c, s, t, a, b] => [N y, T s, T t, put_ (a, c, y, s), put_ (b, c, y, t)] | _ => bad ()) "replacement_axioms" same,
          set_scheme "set_induction" 4 induction (fn [y, c, a, e] => [N y, put_ (a, c, y, A.pa_zero), put_ (e, c, y, A.succ (variable y))] | _ => bad ()) "induction_axioms" same,
          set_scheme "set_guarded_instance" 4 guarded (fn [y, c, u, e] => [N y, N u, D u ST.bound_name, put_ (e, c, y, variable u)] | _ => bad ()) "guarded_instances" same,
          set_scheme "set_instance" 4 set_instance (fn [y, c, t, e] => [N y, T t, put_ (e, c, y, t)] | _ => bad ()) "set_instances" same,
          set_scheme "set_distribution" 3 set_distribution (fn us => [N (hd us)]) "set_distributions" same,
          set_scheme "set_vacuous" 2 set_vacuous (fn [y, a] => [N y, absent_ y a] | _ => bad ()) "set_vacuous_axioms" same,
          set_scheme "set_separation" 1 (fn us => ST.separation (hd us)) (fn us => [absent_ ST.separated (hd us)]) "separation_axioms" same,
          set_scheme "set_collection" 1 (fn us => ST.collection (hd us)) (fn us => [absent_ ST.collected (hd us)]) "collection_axioms" same,
          rule "set_single" 0 (fn _ => sx ST.set_axiom) none (fn _ => [ST.single_member]),
          general "set_general_numbers" false, general "set_general" true,
          rule "assumption_true" 0 (fn _ => as_ ST.true_code) none (fn _ => [ST.true_assumption]),
          rule "assumption_axiom" 1 (fn us => as_ (hd us)) (fn us => [sx (hd us)]) (fn (_, ts, hs) => [allInE ST.axiom_assumption (ST.coded_member (hd ts) (hd hs))]),
          rule "assumption_two" 2 (fn [a, b] => as_ (ST.both_ a b) | _ => bad ()) (fn us => List.map as_ us)
            (fn (_, _, [ha, hb]) => [allInE (allInE ST.two_assumptions ha) hb] | _ => bad ()),
          rule "set_proof" 3 (fn [u, k, c] => ("says_set_proof", [pair u k, c]) | _ => bad ()) (fn [u, k, c] => [as_ k, pr_ (u, oimp k c)] | _ => bad ())
            (fn ([u, k, c], _, hs) => [ST.set_proof_intro (u, k, c) hs] | _ => bad ())] end
    val rules : rule list = tree_rules @ name_rules @ difference_rules @ quotation_rules @ term_rules @ absence_rules @ substitution_rules @ axiom_rules @ proof_rules @ diagonal_rules @ set_axiom_rules
    (* |- the conclusion is true, from the variables as trees, and the true premises *)
    fun rule_is_sound ({conclusion, premises, prove, ...} : rule) us (ts, hs) =
      let
        val sets = sets_of ts
        fun main ((s, vs), h) = List.drop (true_facts sets h, length vs)
        val (s, vs) = conclusion us
      in state (s, vs) (List.map (M.tree ts) vs @ prove (us, ts, List.concat (List.map main (ListPair.zip (premises us, hs))))) end
    fun new_variables n = List.tabulate (n, fn _ => Var (fresh ()))
    val soundness =
      List.map (fn r as {name, n, premises, ...} : rule =>
        let
          val us = List.tabulate (n, fn i => Var (MKTDSLanguage.V ("v" ^ Int.toString i)))
          val ts = List.map (assume o tr) us
          val hs = List.map (assume o true_) (premises us)
        in (name, rule_is_sound r us (ts, hs) handle MKTDS m => raise MKTDS (name ^ ": " ^ m)) end) rules
  end
end;
