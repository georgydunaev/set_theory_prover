(* program/mktds/mktds_set_theory_program.ML: section 4.1 of S. Artemov, arXiv:2403.12272, for ZF and its extensions: a program lists the axioms of set_theory,
   and for each program p another one lists those of set_theory and the results of p. Untrusted: every theorem is a value of MKTDSPedestal.thm.
   Choices: mktds_program_runs.ML.dev.md, "ZF and its extensions". *)
use "mktds/mktds_tree_encodings.ML";
use "mktds/mktds_theory_listings.ML";
use "mktds/mktds_true_number_formula.ML";
use "mktds/mktds_truth_programs.ML";
structure MKTDSSetTheoryProgram =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSProofContexts MKTDSDecisionPrograms MKTDSTreeEncodings
         MKTDSTheoryListings
    structure A = MKTDSArithmetic
    structure M = MKTDSArithmeticNumbers
    structure S = MKTDSSetTheory
    structure T = MKTDSTreePrograms
    val (element, member_set, trees, programs) = (A.element, A.member_set, M.trees, T.programs)
    fun wrong s = raise MKTDS ("set_theory_program: " ^ s)
    val [e, s, j, p, q, x, y, l, r] = List.map V ["e", "s", "j", "p", "q", "x", "y", "@l", "@r"]
    val [ve, vs, vj, vp, vq, vx, vy, vl, vr] = List.map Var [e, s, j, p, q, x, y, l, r]
    val [hx, hl, hr] = List.map (assume o is_tree) [vx, vl, vr]
    val h0 = M.tree [] zero
    fun two (h, k) = M.tree [h, k] (pair (element h) (element k))
    fun with_first hx r = both hx (constant hx h0) r                      (* the input (∅, u) for the result u of r *)
    val coded = S.coded_axioms
    val is_axiom = fn c => mem c S.set_axioms
    val known_axiom = S.coded_member (M.tree [] S.set_axiom) S.single_member          (* an axiom, for the inputs that give no other *)
    val f0 = S.set_axiom
    (* the theorem without the four terms on which the truth formulas depend, and without the consistency of PA, which is a theorem *)
    fun for_no_terms th = List.foldl (fn (_, th) => allInE th (MKTDSArithmeticEquations.closed_numeral MKTDSArithmeticEquations.zero_numeral))
          (MKTDSOpenProvability.for_closed MKTDSExtensionTruth.closed_variables th) MKTDSExtensionTruth.closed_variables
  in
    (* ---- the code of the judgement "c is an axiom for sets" ---- *)
    fun judged c = MKTDSJudgements.says ("says_set_axiom", [c])
    fun judges j = all_in e trees (all_in s trees (imp (encodes ve vs) (gives_w j ve (fn w => encodes w (judged vs)))))
    val judgement_program =
      let
        val he = assume (encodes ve vs)
        val [h_e, h_s] = List.map (assume o is_tree) [ve, vs]
      in with_codes [h_s] [he] [judged vs] (fn code => fn constants =>
           let val made = code (judged vs)
               val r = run_for h_e [input h_e] constants (code_of made)
           in exInI j (judges vj) (#program r) (allInI e trees (allInI s trees (impI (concl he)
                (gives_result (program_of r) ve (fn w => encodes w (judged vs)) (#result r, #computes r, made))))) end) end

    (* ---- the program for set_theory ----
       For a code of c: the number of the judgement, then the proof or refutation in PA that it is a true number, then c or the axiom set_axiom. *)
    fun answers p x c = conj (imp (is_axiom c) (computes p x c)) (imp (neg (is_axiom c)) (computes p x f0))
    fun lists_set_axioms p = conj (all_in x trees (ex_in y coded (computes p vx vy))) (all_in y coded (ex_in x trees (computes p vx vy)))
    fun modus th hs ps = impEs (List.foldl (fn (h, th) => allInE th h) (MKTDSArithmeticLaws.renamed th) hs) ps
    val set_axioms_have_program = for_no_terms (
      members (judgement_program, fn (hj, j_law) => members (number_program, fn (hn, n_law) => members (MKTDSTruthPrograms.numbers_are_decided, fn decides =>
        let
          val ran : thm option ref = ref NONE
          (* use gets the program, from the tree hx of a code of c, and what it gives *)
          fun main hx hc he =
            let
              val c = element hc
              val r0 = after hx (with_first hx (input hx)) (decoder_is_program, hc, decodes_to he)
              val goal = fn p => answers p (element hx) c
            in members (modus j_law [hx, hc] [he], fn (hw1, h1) =>
               let val r1 = after hx (input hx) (hj, hw1, andE1 h1)
               in members (modus n_law [hw1, value_tree (andE2 h1)] [decodes_to (andE2 h1)], fn (_, h2) =>
                    let
                      val hq = andE1 (andE2 h2)
                      val r2 = after hx (with_first hx r1) (hn, allInE T.numerals_are_trees hq, andE1 h2)
                      val truth_ = MKTDSCertificateLaws.judgement_is_true (("says_set_axiom", [c]), [hc]) (hq, andE2 (andE2 h2))
                      fun proved k f = MKTDSSentencePrograms.shown_at_nothing [hq] (f (element hq)) k
                      fun finish flag side =
                        let val r = choose hx flag (r0, constant hx (andE1 (A.out_of known_axiom))) side in ran := SOME (#program r); r end
                    in run_program hx decides r2 [hq] [] (fn (rw, w) => by_choice hx rw w
                         (fn (flag, side, _, k) =>
                            let val r = finish flag side
                                val yes = impE (modus MKTDSTrueNumberDecision.numbers_proved_true_are_true [hq] []) (proved k MKTDSTruthSentences.is_true)
                                val c_ = impE (iffE1 truth_) yes
                            in andI2 (impI (is_axiom c) (#computes r)) (impI (neg (is_axiom c)) (raa_not (computes (program_of r) (element hx) f0) (notE (assume (neg (is_axiom c))) c_))) end)
                         (fn (flag, side, _, k) =>
                            let val r = finish flag side
                                val no = impE (modus MKTDSTrueNumberDecision.numbers_proved_untrue_are_untrue [hq] []) (proved k MKTDSTruthSentences.is_untrue)
                                val h = assume (is_axiom c)
                            in andI2 (impI (is_axiom c) (raa_not (computes (program_of r) (element hx) c) (notE no (impE (iffE2 truth_) h))))
                                     (impI (neg (is_axiom c)) (#computes r)) end)) end) end) end
          val hlr = two (hl, hr)
          fun decode h use = with_total decoder_is_program (two (h0, h)) use
          fun code_from (ha, hb) (hc, d) =
            let val h = two (ha, hb) in close_def_with [a, b] (encodes (element h) (element hc)) (andIs [h, hc, paired ha hb, d]) end
          val law = allInI l trees (allInI r trees (allInI s trees (let val d = assume (decodes (pair vl vr) vs) val hs = assume (is_tree vs)
                in impI (concl d) (main hlr hs (code_from (hl, hr) (hs, d))) end)))
          val hm = valOf (!ran)
          val law = MKTDSArithmeticLaws.renamed law
          (* a leaf as input gives set_axiom *)
          fun whole hx r side = choose hx (input hx) (constant hx (andE1 (A.out_of known_axiom)), r) side
          val shape = whole hx {program = hm, result = hx, computes = assume (computes (element hm) vx vx)} (Leaf (assume (T.leaf vx)))
          val hp = #program shape
          val p = element hp
          fun gives x = ex_in y coded (computes p x vy)
          fun result_ x hc th = exInI y (computes p x vy) hc th
          fun on_pair (ha, hb) (hc, c) = #computes (whole (two (ha, hb)) {program = hm, result = hc, computes = c} (Pair (ha, hb)))
          val f_tree = andE1 (A.out_of known_axiom)
          val each_tree = allInI x trees (T.by_tree_cases gives hx
                (fn l => result_ vx known_axiom (#computes (whole hx {program = hm, result = hx, computes = assume (computes (element hm) vx vx)} (Leaf l))))
                (fn (ha, hb) => decode (two (ha, hb)) (fn (hc, d) =>
                   let val c = element hc val x = pair (element ha) (element hb)
                       val th = modus law [ha, hb, hc] [d]
                       val goal = gives x
                       val yes = assume (is_axiom c)
                       val no = assume (neg (is_axiom c))
                   in by [impI (concl yes) (result_ x (S.coded_member hc yes) (on_pair (ha, hb) (hc, impE (andE1 th) yes))),
                          impI (concl no) (result_ x known_axiom (on_pair (ha, hb) (f_tree, impE (andE2 th) no)))] goal end)))
          val hy = assume (mem vy coded)
          val (ty, ay) = (andE1 (A.out_of hy), andE2 (A.out_of hy))
          val each_axiom = allInI y coded (members (allInE (MKTDSArithmeticLaws.renamed trees_have_codes) ty, fn (hx', he) =>
                members (List.nth (parts_of he, 2), fn (ha, h) => members (h, fn (hb, e) =>
                  let val th = modus law [ha, hb, ty] [move (fn w => decodes w vy) e (decodes_to he)]
                  in exInI x (computes p vx vy) (two (ha, hb)) (on_pair (ha, hb) (ty, impE (andE1 th) ay)) end))))
        in exInI q (lists_set_axioms vq) hp (andI2 each_tree each_axiom) end))))

    (* ---- set_theory, and its extensions by the results of a program ---- *)
    val listed_axioms = MKTDSProgramRuns.listed_axioms
    val sa = assume (set va)
    fun into_listed p h c = A.into_class (va, listed_axioms p) sa (fn goal => case goal of
          Node ("ExIn", [y], [_, q]) => exInI y q h c | _ => wrong "into_listed")
    val set_theory_has_listing =          (* some program lists the axioms of set_theory *)
      members (set_axioms_have_program, fn (hp, h) =>
        let
          val p = element hp
          val (h_axiom, h_coded, h_theory) = (assume (mem va (listed_axioms p)), assume (mem va coded), assume (mem va S.set_theory))
          val theory_is = unfold [] S.set_theory
          val cases = disj (mem va A.pa) (mem va coded)
          val out = impI (concl h_theory) (A.out_of (move (mem va) theory_is h_theory))
          val into = impI cases (move (mem va) (sym theory_is) (A.into_class (va, definiens theory_is) sa (fn _ => assume cases)))
          val to_coded = members (A.out_of h_axiom, fn (hx', c) => members (allInE (MKTDSArithmeticLaws.renamed (andE1 h)) hx', fn (hc, c') =>
                move (fn w => mem w coded) (unique [member_set hp, member_set hx', member_set hc, sa] (c', c)) hc))
          val to_listed = members (allInE (MKTDSArithmeticLaws.renamed (andE2 h)) h_coded, fn (hx', c) => into_listed p hx' c)
        in exI q (is_listing vq S.set_theory) p (listing hp S.set_theory (fn _ =>
             by [out, into, impI (concl h_axiom) to_coded, impI (concl h_coded) to_listed] (iff (mem va S.set_theory) (disj (mem va A.pa) (mem va (listed_axioms p)))))) end)
    val set_theory_extensions_have_listings =        (* all p in programs. some program lists set_theory with the results of p as further axioms *)
      let
        val h_p = assume (mem vp programs)
        val added = listed_axioms vp
        val extended = MKTDSAddedAxioms.with_axioms S.set_theory added
        val from_one = disj (mem va added) (mem va coded)
        val h_u = assume (is_tree vx)
        val [y1, y2] = List.map V ["@y1", "@y2"]
      in allInI p programs (members (set_axioms_have_program, fn (hm, h) =>
           let
             val m = element hm
             (* The program for the input (u, f): the result of p for u if f is a leaf, else that of m. On a leaf both parts are the leaf itself.
                left_, right_: the runs of the two parts; k1, k2: |- a tree, and |- it is the result of p, of m for u *)
             fun whole hx (left_, right_) (k1, c1) (k2, c2) side = choose hx right_ (after hx left_ (h_p, k1, c1), after hx left_ (hm, k2, c2)) side
             fun at_pair (hu, hf) = let val hx = two (hu, hf) in whole hx (left hx (input hx) (hu, hf), right hx (input hx) (hu, hf)) end
             fun at_leaf hx l = let val x = element hx
                   fun part i k = after hx (input hx) (T.program i [], hx, T.compute k (T.form i [], x, x) [member_set hx] [x] [l])
               in whole hx (part 2 2, part 3 4) end
             fun results hu use = with_total h_p hu (fn r1 => with_total hm hu (fn r2 => use r1 r2))
             fun guess j y = (assume (is_tree (Var y)), assume (computes j vx (Var y)))
             val l = assume (T.leaf vx)
             val hq = #program (at_leaf h_u l (guess vp y1) (guess m y2) (Leaf l))
             val new = element hq
             fun of_p (hu, c) = orI1 (mem va coded) (into_listed vp hu c)
             fun of_m (hu, c) = orI2 (mem va added) (members (allInE (MKTDSArithmeticLaws.renamed (andE1 h)) hu, fn (hc, c') =>
                   move (fn w => mem w coded) (unique [member_set hm, member_set hu, member_set hc, sa] (c', c)) hc))
             (* the result a for the input whole_ is the result y of p or m for u, where r is the run for that input *)
             fun same hx whole_ (hy, c) (r : run) c' = move (fn w => computes (case concl c of Node (_, _, [Node (_, _, [j, _]), _]) => j | _ => wrong "same") (element hx) w)
                                                    (unique [member_set hq, sa, member_set hy, member_set whole_] (#computes r, c')) c
             fun claim x = imp (computes new x va) from_one
             fun given_result x prove = let val c = assume (computes new x va) in impI (concl c) (prove c) end
             val from = T.by_tree_cases claim h_u
                   (fn l => given_result vx (fn c => results h_u (fn r1 => fn r2 => of_p (h_u, same h_u h_u r1 (at_leaf h_u l r1 r2 (Leaf l)) c))))
                   (fn (hu, hf) => T.by_tree_cases (fn f => claim (pair (element hu) f)) hf
                      (fn l => given_result (pair (element hu) (element hf)) (fn c => results hu (fn r1 => fn r2 => of_p (hu, same hu (two (hu, hf)) r1 (at_pair (hu, hf) r1 r2 (Leaf l)) c))))
                      (fn (h1, h2) => let val hf = two (h1, h2) in
                         given_result (pair (element hu) (element hf)) (fn c => results hu (fn r1 => fn r2 => of_m (hu, same hu (two (hu, hf)) r2 (at_pair (hu, hf) r1 r2 (Pair (h1, h2))) c))) end))
             val from = allInI x trees from
             val h_new = assume (mem va (listed_axioms new))
             val out = members (A.out_of h_new, fn (hx', c) => impE (allInE (MKTDSArithmeticLaws.renamed from) hx') c)
             (* the result a of p or m for u is the result for (u, ∅) or for (u, (∅, ∅)) *)
             fun reached j (hu, c) f side = results hu (fn r1 => fn r2 =>
                   let val r = at_pair (hu, f) r1 r2 side
                       val (hy, c') = if j then r1 else r2
                       val hj = if j then h_p else hm
                   in into_listed new (two (hu, f)) (move (fn w => computes new (element (two (hu, f))) w)
                        (unique [member_set hj, member_set hu, member_set hy, sa] (c', c)) (#computes r)) end)
             val (h_one, h_two) = (assume (mem va added), assume (mem va coded))
             val one_in = members (A.out_of h_one, fn (hu, c) => reached true (hu, c) h0 (Leaf T.zero_leaf))
             val two_in = members (allInE (MKTDSArithmeticLaws.renamed (andE2 h)) h_two, fn (hu, c) => reached false (hu, c) (two (h0, h0)) (Pair (h0, h0)))
             (* the elements of the two classes *)
             fun both_ways (d, same_) left_ right_ =          (* |- (a in d -> left or right), |- (left or right -> a in d), from |- d = the class of a theory with further axioms *)
               let val inside = assume (mem va d) val cases = disj left_ right_ val u = case concl same_ of Node (_, _, [_, u]) => u | _ => wrong "both_ways"
               in [impI (concl inside) (A.out_of (move (mem va) same_ inside)), impI cases (move (mem va) (sym same_) (A.into_class (va, u) sa (fn _ => assume cases)))] end
           in exI q (is_listing vq extended) new (listing hq extended (fn _ =>
                by (both_ways (extended, refl extended) (mem va S.set_theory) (mem va added) @ both_ways (S.set_theory, unfold [] S.set_theory) (mem va A.pa) (mem va coded) @
                    [impI (concl h_new) out, impI (concl h_one) one_in, impI (concl h_two) two_in])
                   (iff (mem va extended) (disj (mem va A.pa) (mem va (listed_axioms new)))))) end)) end

    (* ---- both results of section 4.1 for set_theory and for each of these extensions ---- *)
    fun for_listings d law = allI q (at_with [] [vq, d] law)            (* the law at the theory d, for every program q that lists it *)
    val set_theory_proves_consistency_scheme = for_listings S.set_theory listing_proves_consistency_scheme
    val set_theory_does_not_prove_consistency = for_listings S.set_theory listing_does_not_prove_consistency
    val extension = MKTDSAddedAxioms.with_axioms S.set_theory (listed_axioms vp)
    val set_theory_extensions_prove_consistency_scheme = allI p (for_listings extension listing_proves_consistency_scheme)
    val set_theory_extensions_do_not_prove_consistency = allI p (for_listings extension listing_does_not_prove_consistency)
  end
end;
