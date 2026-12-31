(* program/mktds/mktds_tower_program.ML: Example 4 of S. Artemov, arXiv:2403.12272: a program lists the axioms of the union of PA, PA + Con(PA), ..., so
   section 4.1 holds for this union. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_program_runs.ML.dev.md, "Example 4". *)
use "mktds/mktds_consistency_tower.ML";
use "mktds/mktds_proof_contexts.ML";
use "mktds/mktds_quotation_sizes.ML";
use "mktds/mktds_program_runs.ML";
use "mktds/mktds_listed_provability.ML";
use "mktds/mktds_listed_consistency.ML";
structure MKTDSTowerProgram =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSProofContexts
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure I = MKTDSIteratedConsistency
    structure J = MKTDSJudgements
    structure M = MKTDSArithmeticNumbers
    structure Pr = MKTDSProvability
    structure Q = MKTDSQuotationSizes
    structure T = MKTDSTreePrograms
    structure Tower = MKTDSConsistencyTower
    structure W = MKTDSTheoryTowers
    val (element, member_set, trees, omega) = (A.element, A.member_set, M.trees, W.omega)
    fun wrong s = raise MKTDS ("tower_program: " ^ s)
    val (quotation, programs) = (Pr.quotation, T.programs)
    val [x, a, b, u, t, w, n] = List.map V ["x", "a", "b", "u", "t", "w", "n"]
    val [vx, va, vb, vu, vt, vw, vn] = List.map Var [x, a, b, u, t, w, n]
    val [hx, ha, hb, hu, ht] = List.map (assume o is_tree) [vx, va, vb, vu, vt]
    val h0 = M.tree [] zero
    val h1 = M.tree [] (one zero)
    fun two (h, k) = M.tree [h, k] (pair (element h) (element k))
    fun leaf_fact u = T.leaf u
  in
    (* ---- codes of trees ----
       [WHY] A program cannot tell ∅ from {∅}, but the quotations of the two differ. So the programs work on codes: a leaf or a pair of two leaves is the
       code of ∅, a pair of a leaf and a pair that of {∅}, and any other pair the code of the pair of what its parts are the codes of. *)

    (* The program that gives, for (∅, x): c for the first two cases, d for the third, and else the tree made of the results for the two parts, by
       join: the run of the pair of the results |-> the run of the whole. hc, hd: |- c, d in trees *)
    fun step_run hc hd join (hs, ht) (r1, r2) (left_side, right_side) =
      let
        val (l, r) = (two (h0, two (hs, ht)), two (r1, r2))
        val whole = two (l, r)                                            (* the input of the second program of the recursion *)
        val (l_, r_) = (left whole (input whole) (l, r), right whole (input whole) (l, r))
        val st = right whole l_ (h0, two (hs, ht))
        val (first, second) = (left whole st (hs, ht), right whole st (hs, ht))
        val (z1, z2) = (left whole r_ (r1, r2), right whole r_ (r1, r2))
        val inner = choose whole second (constant whole hc, constant whole hd) right_side
      in choose whole first (inner, join whole (z1, z2)) left_side end
    fun side_of h = T.by_tree_cases h
    (* |- some p in programs. for all x in trees, claim(p, x). good: |- what the result for a leaf is; for the pairs: see use *)
    fun recursion hc hd join =
      let
        val base = constant h0 hc
        val [y1, y2] = List.map (assume o is_tree o Var o V) ["@y1", "@y2"]
        val shape = step_run hc hd join (hx, ha) (y1, y2) (Leaf (assume (leaf_fact vx)), Leaf (assume (leaf_fact va)))
        val both_ = (#program base, #program shape)
      in (T.program 6 [#program base, #program shape], both_) end
    fun at_leaf (hp, both_) hc hx l = recursion_at_leaf both_ (h0, hx) l (hc, #computes (constant (two (h0, hx)) hc))
    fun at_pair (hp, both_) hc hd join (hs, ht) ((r1, c1), (r2, c2)) sides =
      let val r = step_run hc hd join (hs, ht) (r1, r2) sides
          val () = if element (#2 both_) = program_of r then () else wrong "another program"
      in {result = #result r, computes = recursion_at_pair both_ (h0, hs, ht) (r1, c1) (r2, c2) (#result r, #computes r)} end

    (* ---- the program that decodes ---- *)
    fun pair_join whole (r1, r2) = both whole r1 r2
    val decoding = recursion h0 h1 pair_join
    val () = define_term ("tree_decoder", [], element (#1 decoding))
    val decoder = sy "tree_decoder" []
    val decoder_def = unfold [] decoder
    val decoder_is_program = move is_program (sym decoder_def) (#1 decoding)
    fun decodes e t = computes decoder (pair zero e) t
    fun is_pair e = ex_in a trees (ex_in b trees (eq e (pair va vb)))
    val () = define_form ("isEncodingOf", ["x", "t"], conjs [is_tree vx, is_tree vt, ex_in (V "a") trees (ex_in (V "b") trees (eq vx (pair va vb))), decodes vx vt])
    fun encodes e t = sy "isEncodingOf" [e, t]
    fun parts_of h = parts 4 (open_def h)
    fun paired hs ht = let val (s, t) = (element hs, element ht)
      in exInI a (ex_in b trees (eq (pair s t) (pair va vb))) hs (exInI b (eq (pair s t) (pair s vb)) ht (refl (pair s t))) end
    fun decoded c = move (fn w => computes w (pair zero (case concl c of Node (_, _, [Node (_, _, [_, Node (_, _, [Node (_, _, [_, e]), _])]), _]) => e | _ => wrong "decoded"))
                                             (case concl c of Node (_, _, [Node (_, _, [_, Node (_, _, [_, t])]), _]) => t | _ => wrong "decoded")) (sym decoder_def) c
    fun raw c = move (fn w => computes w (pair zero (case concl c of Node (_, _, [Node (_, _, [_, Node (_, _, [Node (_, _, [_, e]), _])]), _]) => e | _ => wrong "raw"))
                                         (case concl c of Node (_, _, [Node (_, _, [_, Node (_, _, [_, t])]), _]) => t | _ => wrong "raw")) decoder_def c
    fun encoding (hs, ht) (r : {result : thm, computes : thm}) =
      let val e = two (hs, ht) in close_def_with [a, b] (encodes (element e) (element (#result r))) (andIs [e, #result r, paired hs ht, decoded (#computes r)]) end
    fun decode_pair hs_ht rs sides = at_pair decoding h0 h1 pair_join hs_ht rs sides
    val leaf_decoded = at_leaf decoding h0
    val zero_side = Leaf T.zero_leaf
    val zero_result = (h0, leaf_decoded h0 T.zero_leaf)
    val zero_code = encoding (h0, h0) (decode_pair (h0, h0) (zero_result, zero_result) (zero_side, zero_side))
    val h00 = two (h0, h0)
    val h00_result = (h0, raw (List.nth (parts_of zero_code, 3)))
    val one_code = encoding (h0, h00) (decode_pair (h0, h00) (zero_result, h00_result) (zero_side, Pair (h0, h0)))
    (* codes x of s and u of t give the code (x, u) of (s, t) *)
    val pair_code =
      let
        val [s, t] = List.map V ["s", "t"] val [vs, vt] = List.map Var [s, t]
        val (k1, k2) = (assume (encodes vx vs), assume (encodes vu vt))
        val ([hx', hs, px, cx], [hu', ht, _, cu]) = (parts_of k1, parts_of k2)
        val th = members (px, fn (ha, h) => members (h, fn (hb, e) =>
          let
            val whole_x = pair (element ha) (element hb)
            val cx' = raw (move (fn w => decodes w vs) e cx)
            val r = decode_pair (two (ha, hb), hu') ((hs, cx'), (ht, raw cu)) (Pair (ha, hb), Leaf (assume (leaf_fact vu)))
          in move (fn w => encodes (pair w vu) (pair vs vt)) (sym e) (encoding (two (ha, hb), hu') r) end))
      in allIs [x, s, u, t] (impIs [concl k1, concl k2] th) end
    fun pair_of h k = case (concl h, concl k) of
        (Node (_, _, [e, s]), Node (_, _, [e', t])) => impEs (at_with [] [e, s, e', t] pair_code) [h, k] | _ => wrong "pair_of"
    val trees_have_codes =
      let
        fun claim t = ex_in x trees (encodes vx t)
        fun some h = case concl h of Node (_, _, [e, t]) => exInI x (encodes vx t) (hd (parts_of h)) h | _ => wrong "some"
      in E.induction ("isTreeClosed", trees, t, claim)
           [(0, fn _ => h0, fn _ => some zero_code), (0, fn _ => h1, fn _ => some one_code),
            (2, fn hs => two (hd hs, List.last hs), fn ps => members (#2 (hd ps), fn (_, k1) => members (#2 (List.last ps), fn (_, k2) => some (pair_of k1 k2))))] end

    (* ---- the code of a term ----
       codes: |- isEncodingOf(e, s) for some terms s; the code of u is made from them and from codes of the terms without variables, for which use gets
       variables. goal must not depend on them. use gets a function from terms to |- isEncodingOf(e, u). *)
    val quotations_of_pairs = MKTDSArithmeticLaws.renamed (allInI a trees (allInI b trees Q.quotation_of_pair))
    fun quoted_pair (hs, ht) = List.foldl (fn (h, th) => allInE th h) quotations_of_pairs [hs, ht]
    fun pair_equation u = case u of
        Node ("pair", _, _) => refl u
      | Node ("singleton", _, [Node ("singleton", _, [t])]) => sym (M.doubled t)
      | Node (_, [], _ :: _) => let val def = unfold (body_variables u) u in trans def (pair_equation (definiens def)) end
      | _ => wrong "pair_equation"
    val () = shared_trees := M.code_tree Pr.predicate_code :: !shared_trees
    fun with_codes tree_facts codes us use =
      let
        val fixed : (expr * thm) list ref = ref []
        fun known u = List.exists (fn h => case concl h of Node (_, _, [_, s]) => s = u | _ => false) codes
        fun walk leaf_ closed_ pair_ moved u =
          if known u then leaf_ u else if closed_term u then closed_ u else case u of
            Node ("pair", _, [s, t]) => pair_ (walk leaf_ closed_ pair_ moved s, walk leaf_ closed_ pair_ moved t)
          | Node ("tree_quotation", _, [s]) =>
              let val e = pair_equation s
                  val (s1, s2) = case concl e of Node (_, _, [_, Node (_, _, [s1, s2])]) => (s1, s2) | _ => wrong "quotation"
                  val e' = trans (cong quotation e) (quoted_pair (M.tree tree_facts s1, M.tree tree_facts s2))
              in moved (u, e') (walk leaf_ closed_ pair_ moved (case concl e' of Node (_, _, [_, r]) => r | _ => wrong "quotation")) end
          | _ => let val e = pair_equation u
                 in moved (u, e) (walk leaf_ closed_ pair_ moved (case concl e of Node (_, _, [_, r]) => r | _ => wrong "walk")) end
        val () = List.app (walk (fn _ => ()) (fn u => if List.exists (fn (v, _) => v = u) (!fixed) then () else fixed := (u, h0) :: !fixed) (fn _ => ()) (fn _ => fn () => ())) us
        fun go [] found = use (walk (fn u => valOf (List.find (fn h => case concl h of Node (_, _, [_, s]) => s = u | _ => false) codes))
                                    (fn u => #2 (valOf (List.find (fn (v, _) => v = u) found)))
                                    (fn (h, k) => pair_of h k)
                                    (fn (_, e) => fn h => case concl h of Node (_, _, [c, _]) => move (fn w => encodes c w) (sym e) h | _ => wrong "moved"))
                                   (List.map (hd o parts_of o #2) found)
          | go ((u, _) :: rest) found = members (allInE (MKTDSArithmeticLaws.renamed trees_have_codes) (closed_quotation_tree u), fn (_, h) => go rest ((u, h) :: found))
      in go (!fixed) [] end
    (* |- u in trees, for a term u without variables; [WHY] the definition of a quotation is no tree, so each quotation in u gets its own theorem *)
    and closed_quotation_tree u =
      let
        fun quotations (v, found) = case v of
            Node ("tree_quotation", _, [s]) => if List.exists (fn h => element h = v) found then found else quotation_tree (closed_tree s) :: found
          | Node (_, _, vs) => List.foldl quotations found vs
          | _ => found
        val inside = quotations (u, [])
      in if null inside then closed_tree u else M.tree (inside @ !shared_trees) u end
    and quotation_tree h = allInE J.terms_are_trees (E.term_of (MKTDSExtensionTrees.quotation_closed h))

    (* the runs of the parts of a term that with_codes made, from the runs of the codes of its open parts *)
    fun code_of h = case concl h of Node (_, _, [e, _]) => e | _ => wrong "code_of"
    fun value_of h = case concl h of Node (_, _, [_, t]) => t | _ => wrong "value_of"
    fun set_name h = case concl h of Node (_, _, [t]) => t | _ => wrong "set_name"
    fun code_tree h = hd (parts_of h)
    fun value_tree h = List.nth (parts_of h, 1)
    fun decodes_to h = List.nth (parts_of h, 3)

    (* ---- the code of the quotation ---- *)
    val [e, s, q1, q2, q, j, k, w'] = List.map V ["e", "s", "@q1", "@q2", "q", "j", "k", "@w"]
    val [ve, vs, vq1, vq2, vq, vj, vk, vw'] = List.map Var [e, s, q1, q2, q, j, k, w']
    fun quotes_codes q = all e (all t (imp (encodes ve vt) (gives_w q (pair zero ve) (fn w => encodes w (quotation vt)))))
    val quotation_program =       (* some q in programs. for a code e of t, q gives for (∅, e) a code of the quotation of t *)
      let
        val goal = ex_in q programs (quotes_codes vq)
        val [r1, r2] = List.map V ["@r1", "@r2"]
        val [k1, k2] = [assume (encodes (Var r1) vq1), assume (encodes (Var r2) vq2)]
        val pair_ = MKTDSArithmeticFormulas.pa_pair vq1 vq2
        fun codes_of u use = members (allInE (MKTDSArithmeticLaws.renamed trees_have_codes) u, fn (_, h) => use h)
      in
        codes_of (quotation_tree h0) (fn c0 => codes_of (quotation_tree h1) (fn c1 => with_codes [] [k1, k2] [pair_] (fn code => fn constants =>
          let
            val made = code pair_
            val template = code_of made
            val law = allIs [r1, q1, r2, q2] (impIs [concl k1, concl k2] made)
            fun join whole (z1, z2) = run_for whole [z1, z2] constants (put [] (result_of z2) r2 (put [] (result_of z1) r1 template))
            val (hc, hd') = (code_tree c0, code_tree c1)
            val program_ = recursion hc hd' join
            val p = element (#1 program_)
            fun body x t w = conjs [decodes x t, computes p (pair zero x) w, encodes w (quotation t)]
            fun claim x = ex_in t trees (ex_in w trees (body x vt vw))
            fun give x (t_, w_) facts = exInI t (ex_in w trees (body x vt vw)) t_ (exInI w (body x (element t_) vw) w_ (andIs facts))
            fun on_leaf hx l = give (element hx) (h0, hc) [decoded (leaf_decoded hx l), at_leaf program_ hc hx l, c0]
            fun open_ h use = members (h, fn (ht, h) => members (h, fn (hw, h) => use (ht, hw, parts 3 h)))
            fun node (hs, ih1) (ht, ih2) = open_ ih1 (fn (t1, w1, [d1, p1, m1]) => open_ ih2 (fn (t2, w2, [d2, p2, m2]) =>
              let
                val x = pair (element hs) (element ht)
                fun both_runs (hs, ht) (d1, p1) (d2, p2) sides =
                  (decode_pair (hs, ht) ((t1, raw d1), (t2, raw d2)) sides, at_pair program_ hc hd' join (hs, ht) ((w1, p1), (w2, p2)) sides)
                fun result_ (hs, ht) (d, r) h = give (pair (element hs) (element ht)) (#result d, #result r) [decoded (#computes d), #computes r, h]
                (* the facts on a part, as functions of the part *)
                fun facts1 a = [decodes a (element t1), computes p (pair zero a) (element w1)]
                fun facts2 b = [decodes b (element t2), computes p (pair zero b) (element w2)]
                fun with_facts fs use = impIs fs (use (assume (List.nth (fs, 0)), assume (List.nth (fs, 1))))
                fun first_leaf l = with_facts (facts1 (element hs)) (fn c1_ => impEs (T.by_tree_cases (fn b => imps (facts2 b) (claim (pair (element hs) b))) ht
                      (fn l' => with_facts (facts2 (element ht)) (fn c2_ => result_ (hs, ht) (both_runs (hs, ht) c1_ c2_ (Leaf l, Leaf l')) c0))
                      (fn (ha, hb) => let val h = two (ha, hb) in with_facts (facts2 (element h)) (fn c2_ => result_ (hs, h) (both_runs (hs, h) c1_ c2_ (Leaf l, Pair (ha, hb))) c1) end)) [d2, p2])
                fun first_pair (ha, hb) = let val h = two (ha, hb)
                  in with_facts (facts1 (element h)) (fn c1_ => result_ (h, ht) (both_runs (h, ht) c1_ (d2, p2) (Pair (ha, hb), Leaf (assume (leaf_fact (element ht)))))
                       (move (fn w => encodes (put [] (element w2) r2 (put [] (element w1) r1 template)) w) (sym (quoted_pair (t1, t2)))
                         (impEs (at_with [] [element w1, quotation (element t1), element w2, quotation (element t2)] law) [m1, m2]))) end
              in impEs (T.by_tree_cases (fn a => imps (facts1 a) (claim (pair a (element ht)))) hs first_leaf first_pair) [d1, p1] end))
            val total = E.induction ("isTreeClosed", trees, x, claim)
                  [(0, fn _ => h0, fn _ => on_leaf h0 T.zero_leaf), (0, fn _ => h1, fn _ => on_leaf h1 T.one_leaf),
                   (2, fn hs => two (hd hs, List.last hs), fn ps => node (hd ps) (List.last ps))]
            val h = assume (encodes ve vt)
            val all_ = open_ (allInE (MKTDSArithmeticLaws.renamed total) (code_tree h)) (fn (t', w', [d, c, m]) =>
              let val same = unique (List.map member_set [decoder_is_program, two (h0, code_tree h), t', value_tree h]) (d, decodes_to h)
              in gives_result p (pair zero ve) (fn w => encodes w (quotation vt)) (w', c, move (fn u => encodes (element w') (quotation u)) same m) end)
          in exInI q (quotes_codes vq) (#1 program_) (allIs [e, t] (impI (concl h) all_)) end)))
      end

    (* ---- the programs for the next formula of the iteration, and for its consistency ----
       consistency_with(a) is, for a tree a, the formula "PA does not prove a --> falsity". from_code h make: |- for the code e in h, some program gives
       for e what make says; make gets the run of the code e and that of a code of the quotation of the formula. *)
    val hs' = assume (is_tree vs)
    val said = oneg (Pr.provable (quotation (oimp vs code_bot)))
    val said_is = allInE (MKTDSArithmeticLaws.renamed (allInI a trees I.consistency_is)) hs'          (* |- consistency_with(s) = said *)
    fun from_codes goal us make =      (* |- some j in programs. for all codes e of trees s, goal(j) *)
      let
        val he = assume (encodes ve vs)
      in members (quotation_program, fn (hq, q_law) =>
          let val hw = assume (encodes vw' (quotation vs))
          in with_codes [value_tree he] [he, hw] us (fn code => fn constants =>
            let
              val ran : thm option ref = ref NONE
              val th = members (impE (at_with [] [ve, vs] (MKTDSArithmeticLaws.renamed q_law)) he, fn (hw1, h) =>
                let
                  val hx = code_tree he
                  val start = input hx
                  val r = after hx (both hx (constant hx h0) start) (hq, hw1, andE1 h)
                  val (r', facts) = make (hx, [start, r], constants) (fn u => 
                        impE (impE (allE (element hw1) (allI w' (impI (concl hw) (impI (concl he) (code u))))) (andE2 h)) he)
                in ran := SOME (#program r'); claim_result r' ve facts end)
            in exInI j (goal vj) (valOf (!ran)) (allIs [e, s] (impI (concl he) (impE (impI (is_tree vs) th) (value_tree he)))) end) end) end
    and claim_result (r : run) e_ (q, facts) = gives_result (program_of r) e_ q (#result r, #computes r, facts)
    fun next_codes j = all e (all s (imp (encodes ve vs) (gives_w j ve (fn w => encodes w (I.and_its_consistency vs)))))
    fun consistency_values j = all e (all s (imp (encodes ve vs) (gives_w j ve (fn w => eq w (I.consistency_with vs)))))
    val next_program =
      let val u = sy "code_and" [vs, said]
      in from_codes next_codes [u] (fn (hx, runs, constants) => fn code =>
           let val h = code u
               val e' = trans (unfold [] (I.and_its_consistency vs)) (cong (fn w => sy "code_and" [vs, w]) said_is)
           in (run_for hx runs constants (code_of h), (fn w => encodes w (I.and_its_consistency vs), move (encodes (code_of h)) (sym e') h)) end) end
    val consistency_program =
      from_codes consistency_values [said] (fn (hx, runs, constants) => fn code =>
        let val h = code said
            val r = after hx (both hx (constant hx h0) (run_for hx runs constants (code_of h))) (decoder_is_program, value_tree h, decodes_to h)
        in (r, (fn w => eq w (I.consistency_with vs), sym said_is)) end)

    (* ---- the program that lists the axioms ----
       For a tree x its first program gives a code of A(n), where n counts the steps to the right down to a leaf. *)
    val hn = assume (mem vn omega)
    fun has_code p x n = gives_w p (pair zero x) (fn w => encodes w (I.iterated n))
    fun lists p = conj (all_in x trees (ex_in n omega (computes p vx (I.consistency_with (I.iterated vn)))))
                       (all_in n omega (ex_in x trees (computes p vx (I.consistency_with (I.iterated vn)))))
    val axioms_have_program =          (* some p in programs. its results for trees are the formulas "PA with the axiom A(n) is consistent" *)
      members (allInE (MKTDSArithmeticLaws.renamed trees_have_codes) (M.tree [] (oimp code_bot code_bot)), fn (_, c0) =>
      members (next_program, fn (hj, j_law) => members (consistency_program, fn (hk, k_law) =>
        let
          val hc = code_tree c0
          fun second (hs, ht) (r1, r2) ((hy, c) : thm * thm) =
            let val (l, r) = (two (h0, two (hs, ht)), two (r1, r2)) val whole = two (l, r)
            in after whole (right whole (right whole (input whole) (l, r)) (r1, r2)) (hj, hy, c) end
          val [y1, y2] = List.map (assume o is_tree o Var o V) ["@y1", "@y2"]
          val p2 = #program (second (hx, ha) (y1, y2) (hb, assume (computes (element hj) (element y2) vb)))
          val both_ = (#program (constant h0 hc), p2)
          val hp = T.program 6 [#1 both_, #2 both_]
          val p = element hp
          fun at_code h e = move (fn w => encodes (code_of h) w) (sym e) h
          fun base hx l = gives_result p (pair zero (element hx)) (fn w => encodes w (I.iterated zero))
                            (hc, recursion_at_leaf both_ (h0, hx) l (hc, #computes (constant (two (h0, hx)) hc)), at_code c0 I.iteration_begins)
          (* from the results for s and t, that for t a code of A(m): the result for (s, t) is a code of A(m + 1) *)
          fun next (hs, ht) hm (r1, c1) (r2, c2, h) =
            members (impE (at_with [] [element r2, I.iterated (set_name (member_set hm))] (MKTDSArithmeticLaws.renamed j_law)) h, fn (hy, h') =>
              let val r = second (hs, ht) (r1, r2) (hy, andE1 h')
                  val x = pair (element hs) (element ht)
              in gives_result p (pair zero x) (fn w => encodes w (I.iterated (MKTDSArithmeticModel.next (set_name (member_set hm)))))
                   (hy, recursion_at_pair both_ (h0, hs, ht) (r1, c1) (r2, c2) (hy, #computes r), at_code (andE2 h') (allInE I.iteration_goes_on hm)) end)
          fun claim x = ex_in n omega (has_code p x vn)
          fun node (hs, ih1) (ht, ih2) = members (ih1, fn (_, g1) => members (g1, fn (r1, h1) => members (ih2, fn (hm, g2) => members (g2, fn (r2, h2) =>
              exInI n (has_code p (pair (element hs) (element ht)) vn) (W.next_natural hm) (next (hs, ht) hm (r1, andE1 h1) (r2, andE1 h2, andE2 h2))))))
          val each_tree = E.induction ("isTreeClosed", trees, x, claim)
                [(0, fn _ => h0, fn _ => exInI n (has_code p zero vn) W.zero_natural (base h0 T.zero_leaf)),
                 (0, fn _ => h1, fn _ => exInI n (has_code p (one zero) vn) W.zero_natural (base h1 T.one_leaf)),
                 (2, fn hs => two (hd hs, List.last hs), fn ps => node (hd ps) (List.last ps))]
          fun some n = ex_in x trees (has_code p vx n)
          val each_number = allInI n omega (W.natural_induction (n, some vn) (exInI x (has_code p vx zero) h0 (base h0 T.zero_leaf))
                (fn hm => fn ih => members (ih, fn (ht, g) => members (g, fn (r2, h2) =>
                   exInI x (has_code p vx (MKTDSArithmeticModel.next (set_name (member_set hm)))) (two (ht, ht)) (next (ht, ht) hm (r2, andE1 h2) (r2, andE1 h2, andE2 h2))))) hn)
          (* then the second program *)
          val last = T.program 5 [hk, T.program 5 [hp, T.program 4 [T.program 0 [h0], T.program 1 []]]]
          fun finished hx hm g = members (g, fn (hw, h) =>
            members (impE (at_with [] [element hw, I.iterated (set_name (member_set hm))] (MKTDSArithmeticLaws.renamed k_law)) (andE2 h), fn (hy, h') =>
              move (computes (element last) (element hx)) (andE2 h') (#computes (after hx (after hx (both hx (constant hx h0) (input hx)) (hp, hw, andE1 h)) (hk, hy, andE1 h')))))
          val left_ = allInI x trees (members (allInE (MKTDSArithmeticLaws.renamed each_tree) hx, fn (hm, g) =>
                exInI n (computes (element (last)) vx (I.consistency_with (I.iterated vn))) hm (finished hx hm g)))
          val right_ = allInI n omega (members (allInE (MKTDSArithmeticLaws.renamed each_number) hn, fn (hx', g) =>
                exInI x (computes (element (last)) vx (I.consistency_with (I.iterated vn))) hx' (finished hx' hn g)))
        in exInI u (lists vu) (last) (andI2 left_ right_) end)))

    (* ---- the union of PA, PA + Con(PA), ... is a theory that a program lists ----
       isListingOf(p, d): p is a program, and PA with the axioms that p lists has the same elements as d *)
    val vd = Var (V "d")
    val vp = Var (V "p")
    val () = define_form ("isListingOf", ["p", "d"], conj (mem vp programs) (all_set a (iff (mem va vd) (mem va (MKTDSProgramRuns.listed_theory vp)))))
    val union = image Tower.tower omega
    fun is_listing p = sy "isListingOf" [p, union]
    val union_has_listing =
      members (axioms_have_program, fn (hp, h) =>
        let
          val p = element hp
          val (each_tree, each_number) = (andE1 h, andE2 h)
          val listed = MKTDSProgramRuns.listed_theory p
          val axioms = MKTDSProgramRuns.listed_axioms p
          val sa = assume (set va)
          fun con n = I.consistency_with (I.iterated n)
          val con_set = member_set (allInE (MKTDSArithmeticLaws.renamed (allInI a trees I.consistency_tree)) (andE1 (allInE I.iteration_is_true hn)))
          val added = ex_in n omega (eq va (con vn))
          val cases = disj (mem va A.pa) added
          (* the elements of the theory n are elements of PA or added axioms *)
          val in_stage = mem va (Tower.stage vn)
          fun p_ n = imp (mem va (Tower.stage n)) cases
          val below = W.natural_induction (n, p_ vn)
                (impI (mem va (Tower.stage zero)) (orI1 added (impE (iffE1 (allSetE Tower.stages_begin sa)) (assume (mem va (Tower.stage zero))))))
                (fn hm => fn ih => let val m = element hm val t = mem va (Tower.stage (MKTDSArithmeticModel.next m))
                   in impI t (orE2 (impE (iffE1 (allSetE (allInE (MKTDSArithmeticLaws.renamed Tower.stages_go_on) hm) sa)) (assume t))
                        (impE ih (assume (mem va (Tower.stage m))))
                        (orI2 (mem va A.pa) (exInI n (eq va (con vn)) hm (assume (eq va (con m)))))) end) hn
          val h_union = assume (mem va union)
          fun stage_is n = unfold [] (Tower.stage n)
          val out_ = obtain (A.out_of h_union) (fn (_, h) => 
            let val hm = andE1 h val m = element hm
                val inside = A.into_class (va, image Tower.tower (one m)) sa (fn goal => case goal of
                  Node ("ExIn", [y], [_, p]) => exInI y p (impE (allE m MKTDSSelectorProofs.self_member) (member_set hm)) (andE2 h) | _ => wrong "union")
            in impE (allInE (MKTDSArithmeticLaws.renamed (allInI n omega below)) hm) (move (mem va) (sym (stage_is m)) inside) end)
          (* an element of the theory n is one of the union *)
          fun into_union hm h =
            let val m = element hm
            in obtain (A.out_of (move (mem va) (stage_is m) h)) (fn (x', h) =>
                 let val e = MKTDSTruthClasses.in_one (andE1 h)
                 in A.into_class (va, union) sa (fn goal => case goal of
                      Node ("ExIn", [y], [_, p]) => exInI y p hm (move (fn w => mem (pair w va) Tower.tower) e (andE2 h)) | _ => wrong "union") end) end
          val from_pa = into_union W.zero_natural (impE (iffE2 (allSetE Tower.stages_begin sa)) (assume (mem va A.pa)))
          val from_added = members (assume added, fn (hm, e) =>
            let val m = element hm
            in into_union (W.next_natural hm) (impE (iffE2 (allSetE (allInE (MKTDSArithmeticLaws.renamed Tower.stages_go_on) hm) sa)) (orI2 (mem va (Tower.stage m)) e)) end)
          (* the same for the theory that p lists *)
          val listed_is = unfold [] listed
          val h_axiom = assume (mem va axioms)
          val axiom_out = members (A.out_of h_axiom, fn (hx', c) => members (allInE (MKTDSArithmeticLaws.renamed each_tree) hx', fn (hm, c') =>
            exInI n (eq va (con vn)) hm (unique [member_set hp, member_set hx', sa, impE (allInE (MKTDSArithmeticLaws.renamed (allInI n omega (impI (eq zero zero) con_set))) hm) (refl zero)] (c, c'))))
          val axiom_in = members (assume added, fn (hm, e) => members (allInE (MKTDSArithmeticLaws.renamed each_number) hm, fn (hx', c) =>
            A.into_class (va, axioms) sa (fn goal => case goal of
              Node ("ExIn", [y], [_, q]) => exInI y q hx' (move (fn w => computes p (element hx') w) (sym e) c) | _ => wrong "axioms")))
          val h_listed = assume (mem va listed)
          val listed_out = orE2 (A.out_of (move (mem va) listed_is h_listed)) (orI1 added (assume (mem va A.pa))) (orI2 (mem va A.pa) axiom_out)
          fun listed_in th = move (mem va) (sym listed_is) (A.into_class (va, definiens listed_is) sa (fn _ => th))
          val same = iffI (impI (mem va union) (orE2 out_ (listed_in (orI1 (mem va axioms) (assume (mem va A.pa)))) (listed_in (orI2 (mem va A.pa) axiom_in))))
                          (impI (mem va listed) (orE2 listed_out from_pa from_added))
        in exI u (is_listing vu) p (close_def_with [a] (is_listing p) (andI2 hp (allSetI a same))) end)
    (* what holds for the theory that p lists holds for the union *)
    fun for_listings use =
      let
        val h = assume (is_listing vp)
        val (hp, same) = (andE1 (open_def h), andE2 (open_def h))
        val listed = MKTDSProgramRuns.listed_theory vp
        val sa = assume (set va)
        fun included (d, e, f) = let val z = fresh () val hz = assume (mem (Var z) d)
          in close_def_with [z] (sub d e) (allInI z d (impE (f (allSetE same (member_set hz))) hz)) end
      in allI (V "p") (impI (concl h) (use (hp, included (union, listed, iffE1), included (listed, union, iffE2)))) end
    fun carried s h = case (concl s, concl h) of
        (Node (_, _, [d, e]), Node (_, _, [_, c])) => impEs (at_with [] [d, e, c] (MKTDSArithmeticLaws.renamed Tower.same_theorems)) [s, h] | _ => wrong "carried"
    val union_proves_consistency_scheme =         (* all p. if p lists the union: the union proves its consistency scheme *)
      for_listings (fn (hp, _, into_) => carried into_ (allInE MKTDSListedProvability.listed_theory_proves_consistency_scheme hp))
    val union_does_not_prove_consistency =        (* all p. if p lists the union: the union does not prove its consistency as one formula *)
      for_listings (fn (hp, out_, into_) =>
        let
          val listed = MKTDSProgramRuns.listed_theory vp
          val h = assume (proves listed code_bot)
          val sane = close_def_with [] (sy "isConsistent" [listed]) (notI (concl h) (notE (open_def Tower.union_is_consistent) (carried into_ h)))
          val silent = impE (allInE MKTDSListedConsistency.listed_theory_does_not_prove_consistency hp) sane
          val formula = case concl silent of Node (_, _, Node (_, _, [_, c]) :: _) => c | _ => wrong "silent"
          val k = assume (proves union formula)
        in notI (concl k) (notE silent (carried out_ k)) end)
  end
end;
