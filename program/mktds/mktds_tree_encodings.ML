(* program/mktds/mktds_tree_encodings.ML: codes of trees, on which programs can tell all trees apart, and programs that work on them. Untrusted: every
   theorem is a value of MKTDSPedestal.thm. Choices: mktds_program_runs.ML.dev.md, "Codes of trees". *)
use "mktds/mktds_proof_contexts.ML";
use "mktds/mktds_quotation_sizes.ML";
structure MKTDSTreeEncodings =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSProofContexts
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure J = MKTDSJudgements
    structure M = MKTDSArithmeticNumbers
    structure Pr = MKTDSProvability
    structure Q = MKTDSQuotationSizes
    structure T = MKTDSTreePrograms
    val (element, member_set, trees) = (A.element, A.member_set, M.trees)
    fun wrong s = raise MKTDS ("tree_encodings: " ^ s)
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
    (* A program that goes along a tree, given by a code. P w t says what the result w for t is; c0, c1: |- P c ∅ and |- P d {∅}, with hc, hd: |- c, d in trees.
       pair_law: |- some j in programs. for all trees r1 s r2 t, if P r1 s and P r2 t, j gives for (r1, r2) some w with P w (s, t).
       |- some q in programs. for all e t, if e decodes to t, q gives for (∅, e) some w with P w t *)
    val [r1, r2] = List.map V ["@r1", "@r2"]
    val [vr1, vr2] = List.map Var [r1, r2]
    val [hr1, hr2, hq1, hq2] = List.map (assume o is_tree) [vr1, vr2, vq1, vq2]
    fun pair_step P j = List.foldr (fn (x, p) => all_in x trees p)
          (imps [P vr1 vq1, P vr2 vq2] (gives_w j (pair vr1 vr2) (fn w => P w (pair vq1 vq2)))) [r1, q1, r2, q2]
    fun follows_codes P q = all_in e trees (all_in t trees (imp (decodes ve vt) (gives_w q (pair zero ve) (fn w => P w vt))))
    fun along_trees P (hc, c0) (hd', c1) pair_law = members (pair_law, fn (hj, j_law) =>
      let
        fun unknown whole (z1, z2) = guessed whole (both whole z1 z2) hj
        val program_ = recursion hc hd' unknown
        val p = element (#1 program_)
        fun body x t w = conjs [decodes x t, computes p (pair zero x) w, P w t]
        fun claim x = ex_in t trees (ex_in w trees (body x vt vw))
        fun give x (t_, w_) facts = exInI t (ex_in w trees (body x vt vw)) t_ (exInI w (body x (element t_) vw) w_ (andIs facts))
        fun on_leaf hx l = give (element hx) (h0, hc) [decoded (leaf_decoded hx l), at_leaf program_ hc hx l, c0]
        fun open_ h use = members (h, fn (ht, h) => members (h, fn (hw, h) => use (ht, hw, parts 3 h)))
        fun node (hs, ih1) (ht, ih2) = open_ ih1 (fn (t1, w1, [d1, p1, m1]) => open_ ih2 (fn (t2, w2, [d2, p2, m2]) =>
          let
            val x = pair (element hs) (element ht)
            fun both_runs join (hs, ht) (d1, p1) (d2, p2) sides =
              (decode_pair (hs, ht) ((t1, raw d1), (t2, raw d2)) sides, at_pair program_ hc hd' join (hs, ht) ((w1, p1), (w2, p2)) sides)
            fun result_ (hs, ht) (d, r) h = give (pair (element hs) (element ht)) (#result d, #result r) [decoded (#computes d), #computes r, h]
            (* the facts on a part, as functions of the part *)
            fun facts1 a = [decodes a (element t1), computes p (pair zero a) (element w1)]
            fun facts2 b = [decodes b (element t2), computes p (pair zero b) (element w2)]
            fun with_facts fs use = impIs fs (use (assume (List.nth (fs, 0)), assume (List.nth (fs, 1))))
            fun first_leaf l = with_facts (facts1 (element hs)) (fn c1_ => impEs (T.by_tree_cases (fn b => imps (facts2 b) (claim (pair (element hs) b))) ht
                  (fn l' => with_facts (facts2 (element ht)) (fn c2_ => result_ (hs, ht) (both_runs unknown (hs, ht) c1_ c2_ (Leaf l, Leaf l')) c0))
                  (fn (ha, hb) => let val h = two (ha, hb) in with_facts (facts2 (element h)) (fn c2_ => result_ (hs, h) (both_runs unknown (hs, h) c1_ c2_ (Leaf l, Pair (ha, hb))) c1) end)) [d2, p2])
            fun first_pair (ha, hb) = let val h = two (ha, hb)
              in with_facts (facts1 (element h)) (fn c1_ => members (impEs (List.foldl (fn (h, th) => allInE th h) (MKTDSArithmeticLaws.renamed j_law) [w1, t1, w2, t2]) [m1, m2], fn (hy, k) =>
                   result_ (h, ht) (both_runs (fn whole => fn (z1, z2) => after whole (both whole z1 z2) (hj, hy, andE1 k)) (h, ht) c1_ (d2, p2)
                                      (Pair (ha, hb), Leaf (assume (leaf_fact (element ht))))) (andE2 k))) end
          in impEs (T.by_tree_cases (fn a => imps (facts1 a) (claim (pair a (element ht)))) hs first_leaf first_pair) [d1, p1] end | _ => wrong "node") | _ => wrong "node")
        val total = E.induction ("isTreeClosed", trees, x, claim)
              [(0, fn _ => h0, fn _ => on_leaf h0 T.zero_leaf), (0, fn _ => h1, fn _ => on_leaf h1 T.one_leaf),
               (2, fn hs => two (hd hs, List.last hs), fn ps => node (hd ps) (List.last ps))]
        val [he, ht] = List.map (assume o is_tree) [ve, vt]
        val h = assume (decodes ve vt)
        val all_ = open_ (allInE (MKTDSArithmeticLaws.renamed total) he) (fn (t', w', [d, c, m]) =>
          let val same = unique (List.map member_set [decoder_is_program, two (h0, he), t', ht]) (d, h)
          in gives_result p (pair zero ve) (fn w => P w vt) (w', c, move (P (element w')) same m) end | _ => wrong "all_")
      in exInI q (follows_codes P vq) (#1 program_) (allInI e trees (allInI t trees (impI (concl h) all_))) end)

    (* ---- the code of the quotation, and the number of a tree ---- *)
    fun codes_quotation w t = encodes w (quotation t)
    val quotation_program =       (* some q in programs. for a tree e that decodes to t, q gives for (∅, e) a code of the quotation of t *)
      let
        val [k1, k2] = [assume (codes_quotation vr1 vq1), assume (codes_quotation vr2 vq2)]
        fun codes_of u use = members (allInE (MKTDSArithmeticLaws.renamed trees_have_codes) u, fn (_, h) => use h)
      in codes_of (quotation_tree h0) (fn c0 => codes_of (quotation_tree h1) (fn c1 =>
           along_trees codes_quotation (code_tree c0, c0) (code_tree c1, c1)
             (let
                val pair_ = MKTDSArithmeticFormulas.pa_pair (quotation vq1) (quotation vq2)
                val hx = two (hr1, hr2)
              in with_codes [] [k1, k2] [pair_] (fn code => fn constants =>
                   let val made = code pair_
                       val r = run_for hx (leaves hx [hr1, hr2] (input hx)) constants (code_of made)
                       val th = gives_result (program_of r) (element hx) (fn w => codes_quotation w (pair vq1 vq2))
                                  (#result r, #computes r, move (encodes (code_of made)) (sym (quoted_pair (hq1, hq2))) made)
                   in exInI j (pair_step codes_quotation vj) (#program r)
                        (List.foldr (fn ((x, h), th) => allInI x trees th) (impIs [concl k1, concl k2] th) [(r1, hr1), (q1, hq1), (r2, hr2), (q2, hq2)]) end) end))) end
    (* w is a numeral, and the number of t *)
    fun has_number w t = conj (mem w A.numerals) (MKTDSTreeCodes.is_number w t)
    fun number_moved ha hb e h =       (* |- b is the number of t, from |- PA proves a = b and |- a is the number of t; ha, hb: |- a, b are closed terms *)
      MKTDSTreeCodes.with_value h (fn (hk, k, e') =>
        let val hs = [ha, hb, E.closed_numeral hk]
        in MKTDSTreeCodes.number_by (#1 (MKTDSTreeCodes.number_parts h), hb, hk, k, MKTDSArithmeticLaws.chain hs [MKTDSArithmeticLaws.symmetric hs e, e']) end)
    val number_program =          (* some q in programs. for a tree e that decodes to t, q gives for (∅, e) the number of t *)
      let
        val hx = two (hr1, hr2)
        val [k1, k2] = [assume (has_number vr1 vq1), assume (has_number vr2 vq2)]
        val (n1, n2) = (andE1 k1, andE1 k2)
        fun numeral (number as (hk, _, _)) = (allInE T.numerals_are_trees hk, andI2 hk (MKTDSTreeCodes.numeral_number number))
        val [xw, xt, xu] = List.map A.variable (MKTDSNumeralPrograms.first_names 3)
        val pair_term = MKTDSNumeralSentences.pair_term
        val pair_value = MKTDSNumeralSentences.by_values 3 (oimp (MKTDSFunctionPrograms.value_is [xw, xt] pair_term xu) (A.equal (MKTDSArithmeticFormulas.pa_pair xw xt) xu))
              (fn (_, [h]) => (fn q => MKTDSExtensionArithmetic.renamed_to q h) | _ => wrong "pair_value")
      in members (MKTDSFunctionPrograms.function_program (let val [n, m] = List.map (fn x => assume (mem (Var (V x)) A.numerals)) ["y1", "y2"] in [n, m] end) pair_term, fn pair_program =>
           along_trees has_number (numeral MKTDSTreeOrder.number_0) (numeral MKTDSTreeOrder.number_1)
             (let val [s1, s2] = leaves hx [hr1, hr2] (input hx)
                  val ran : thm option ref = ref NONE
                  val th = MKTDSSentencePrograms.with_function hx pair_program pair_term [(s1, n1), (s2, n2)] (fn ((rw, hw), h) =>
                   let
                     val cs = List.map E.closed_numeral [n1, n2, hw]
                     val e = MKTDSNumeralSentences.shown_instance pair_value cs [h]
                     val both_ = impEs (at_with [] [vr1, vr2, vq1, vq2] (MKTDSArithmeticLaws.renamed MKTDSTreeCodes.number_pair)) [andE2 k1, andE2 k2]
                     val [c1, c2, cw] = cs
                     val th = gives_result (program_of rw) (element hx) (fn w => has_number w (pair vq1 vq2))
                                (#result rw, #computes rw, andI2 hw (number_moved (MKTDSArithmeticFormulas.closed_of [c1, c2] (MKTDSArithmeticFormulas.pa_pair vr1 vr2)) cw e both_))
                   in ran := SOME (#program rw); th end)
              in exInI j (pair_step has_number vj) (valOf (!ran))
                   (List.foldr (fn ((x, h), th) => allInI x trees th) (impIs [concl k1, concl k2] th) [(r1, hr1), (q1, hq1), (r2, hr2), (q2, hq2)]) end)) end
  end
end;
