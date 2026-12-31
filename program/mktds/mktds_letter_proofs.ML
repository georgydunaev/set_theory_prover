(* program/mktds/mktds_letter_proofs.ML: from one proof u in PA of a formula a, a proof of the image of a for each formula of a complete extension
   that is put for the letter; its template depends on u and the names only. Untrusted: every theorem is a value of MKTDSPedestal.thm.
   Choices: mktds_invariant_statements.ML.dev.md. *)
use "mktds/mktds_arithmetic_equations.ML";
use "mktds/mktds_arithmetic_laws.ML";
use "mktds/mktds_arithmetic_bounds.ML";
use "mktds/mktds_arithmetic_numbers.ML";
use "mktds/mktds_tree_codes.ML";
use "mktds/mktds_judgements.ML";
use "mktds/mktds_judgement_rules.ML";
use "mktds/mktds_fresh_names.ML";
use "mktds/mktds_complete_extensions.ML";
use "mktds/mktds_extension_arithmetic.ML";
use "mktds/mktds_extension_truths.ML";
use "mktds/mktds_extension_rules.ML";
use "mktds/mktds_extension_proofs.ML";
use "mktds/mktds_extension_trees.ML";
use "mktds/mktds_extension_substitution.ML";
use "mktds/mktds_letter_templates.ML";
use "mktds/mktds_letter_substitution.ML";
use "mktds/mktds_letter_images.ML";
use "mktds/mktds_letter_symbols.ML";
use "mktds/mktds_letter_absence.ML";
use "mktds/mktds_letter_puts.ML";
structure MKTDSLetterProofs =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure J = MKTDSJudgements
    structure M = MKTDSArithmeticNumbers
    structure RL = MKTDSJudgementRules
    structure S = MKTDSExtensionSubstitution
    open MKTDSExtensionArithmetic MKTDSExtensionTruths MKTDSExtensionRules MKTDSExtensionProofs MKTDSExtensionTrees MKTDSLetterTemplates MKTDSLetterSubstitution
         MKTDSLetterImages MKTDSLetterSymbols MKTDSLetterAbsence MKTDSLetterPuts
    val [p, q, m] = List.map element [hp, hq, hm]
    val (trees, names, pa) = (M.trees, A.names, A.pa)
    val set_of = A.member_set
    val variable = A.variable
    val name_tree = M.name_tree
    fun says_axiom u = judgement ("says_axiom", [u])
    fun proves_ (f, a) = judgement ("says_proof", [f, a])
  in
    (* ---- axioms ---- *)
    val image_of_axiom =                (* all a in PA. if a is a tree below q, its image is an axiom in h *)
      let
        fun good u = imps [mem u trees, below_q u] (says_axiom (image u))
        val whole = class z (good vz)
        fun enter su u th = impEs (class_intro z (good vz) u) [su, th]
        fun inside h = impE (class_elim z (good vz) (element h)) h
        val symbols = ["axiom_k", "axiom_s", "axiom_dn", "code_neg"] @ A.language
        val (tx, bx) = (assume (mem vx trees), assume (below_q vx))
        (* |- good x, where x is the axiom u: rule gives |- u' is an axiom for the image u' of u *)
        fun case_ e sets names_ prove =
          let
            val u = right_side e
            val ts = J.tree_parts sets (move (fn w => mem w trees) e tx)
            val bs = below_parts symbols ts (move below_q e bx)
            val ei = image_is (ts @ names_) u
          in move (fn w => says_axiom (image w)) (sym e) (move says_axiom (sym ei) (prove {trees = ts, below = bs} (right_side ei))) end
        fun shut th = impIs [concl tx, concl bx] th
        fun find v ts = valOf (List.find (fn h => element h = v) ts) handle Option => raise MKTDS "image_of_axiom: a part"
        fun new_facts hy = [name_true (allInE new_is_name hy), tree_true (new_tree (name_tree hy))]
        fun new_point hy = tree_point_in (new_tree (name_tree hy))
        fun part_facts ts vs = List.map (fn v => image_tree (find v ts)) vs
        fun part_points ts vs = List.map (fn v => image_point (find v ts)) vs
        (* |- the substitution for the images *)
        fun put_at {trees = ts, below = bs} hy ht hs = case concl hs of
            Node (_, _, [e, c, y, t]) =>
              impEs (allE c (allE e (allInE (allInE (MKTDSArithmeticLaws.renamed put_images) hy) ht))) [not_q (below_of bs y), find e ts, find c ts, below_of bs e, hs]
          | _ => raise MKTDS "put_at"
        fun say name hs ths u = use_rule name hs ths (says_axiom u)
        fun propositional h = RL.opened_form 4 h (fn ([a, b, c], [sa, sb, sc, h]) =>
              let val sets = [sa, sb, sc]
                  fun part_ i h = case concl h of Node (_, _, ps) => List.nth (ps, i) | _ => raise MKTDS "propositional"
                  fun one name vs e = case_ e sets [] (fn {trees = ts, ...} => say name (part_points ts vs) (part_facts ts vs))
              in orE2 h (one "axiom_first" [a, b] (assume (part_ 0 h))) (orE2 (assume (part_ 1 h))
                   (one "axiom_second" [a, b, c] (assume (part_ 0 (assume (part_ 1 h))))) (one "axiom_classical" [a] (assume (part_ 1 (assume (part_ 1 h)))))) end
            | _ => raise MKTDS "propositional")
        fun instance_ h = RL.opened_form 4 h (fn ([y, c, t, e'], [hy, ht, hs, e]) =>
              case_ e (set_of hy :: A.substitution_sets hs) [hy] (fn k as {trees = ts, ...} => fn u =>
                let val hps = new_point hy :: image_point (term_tree ht) :: part_points ts [c, e']
                in by_theorem instance [(2, image t)] hps (put_at k hy ht hs :: allInE image_of_term ht :: image_tree (term_tree ht) :: new_facts hy @ part_facts ts [c, e']) (says_axiom u) end)
            | _ => raise MKTDS "instance_")
        fun distribution h = RL.opened_form 4 h (fn ([y, a, b], [hy, sa, sb, e]) =>
              case_ e [set_of hy, sa, sb] [hy] (fn {trees = ts, ...} => say "axiom_distribution" (new_point hy :: part_points ts [a, b]) (new_facts hy @ part_facts ts [a, b]))
            | _ => raise MKTDS "distribution")
        fun vacuous h = RL.opened_form 4 h (fn ([y, a], [hy, sa, no, e]) =>
              case_ e [set_of hy, sa] [hy] (fn {trees = ts, ...} => say "axiom_vacuous" (new_point hy :: part_points ts [a])
                (impE (allInE (allInE image_absent hy) (find a ts)) no :: new_facts hy @ part_facts ts [a]))
            | _ => raise MKTDS "vacuous")
        fun term_facts hts = List.concat (List.map (fn ht => [allInE image_of_term ht, image_tree (term_tree ht)]) hts)
        fun term_points hts = List.map (image_point o term_tree) hts
        fun replacement h = RL.opened_form 6 h (fn ([y, c, s, t, a, b], [hy, h1, h2, ha, hb, e]) =>
              case_ e (List.map set_of [hy, h1, h2] @ A.substitution_sets ha @ A.substitution_sets hb) [hy] (fn k as {trees = ts, ...} =>
                say "axiom_replacement" (new_point hy :: term_points [h1, h2] @ part_points ts [c, a, b])
                  (put_at k hy h1 ha :: put_at k hy h2 hb :: new_facts hy @ term_facts [h1, h2] @ part_facts ts [c, a, b]))
            | _ => raise MKTDS "replacement")
        fun induction_ h = RL.opened_form 4 h (fn ([y, c, a, e'], [hy, h0, h1, e]) =>
              case_ e (set_of hy :: A.substitution_sets h0 @ A.substitution_sets h1) [hy] (fn k as {trees = ts, ...} =>
                let
                  val next = A.succ (variable y)
                  fun with_term t th = (* the image of the term t written with symbols *)
                    case concl th of Node (_, _, [_, Node (_, _, [_, e, c, y', _])]) => move (fn w => S.puts (e, c, y', w)) (image_is [name_tree hy, hy] t) th | _ => raise MKTDS "with_term"
                in say "axiom_induction" (new_point hy :: part_points ts [c, a, e'])
                     (with_term A.pa_zero (put_at k hy A.zero_term h0) :: with_term next (put_at k hy (A.succ_term (A.variable_term hy)) h1) :: new_facts hy @ part_facts ts [c, a, e']) end)
            | _ => raise MKTDS "induction_")
        fun reflexivity h = RL.opened_form 2 h (fn ([t], [ht, e]) =>
              case_ e [set_of ht] [] (fn _ => say "axiom_reflexivity" (term_points [ht]) (term_facts [ht])) | _ => raise MKTDS "reflexivity")
        fun equations (n1, n2) h = RL.opened_form 3 h (fn ([s, t], [h1, h2, h]) =>
              RL.alternatives (says_axiom (image vx)) h [fn e => case_ e [set_of h1] [] (fn _ => say n1 (term_points [h1]) (term_facts [h1])),
                fn e => case_ e [set_of h1, set_of h2] [] (fn _ => say n2 (term_points [h1, h2]) (term_facts [h1, h2]))] | _ => raise MKTDS "equations")
        fun scheme name =
          let val t = sy name [] val h = assume (mem vx t)
              val th = (case name of
                  "propositional_axioms" => propositional | "instantiation_axioms" => instance_ | "distribution_axioms" => distribution
                | "vacuous_axioms" => vacuous | "reflexivity_axioms" => reflexivity | "replacement_axioms" => replacement | "induction_axioms" => induction_
                | "successor_axioms" => equations ("axiom_not_zero", "axiom_injective") | "addition_axioms" => equations ("axiom_plus_zero", "axiom_plus_successor")
                | "multiplication_axioms" => equations ("axiom_times_zero", "axiom_times_successor") | _ => raise MKTDS "scheme") (A.out_of h)
          in close_def_with [x] (sub t whole) (allInI x t (enter (set_of h) vx (shut th))) end
        val (y', a') = (fresh (), fresh ())
        val general =
          let
            val (hy, ha) = (assume (mem (Var y') names), assume (mem (Var a') whole))
            val u = A.forall (Var y') (Var a')
            val sets = [set_of hy, set_of ha]
            val (tu, bu) = (assume (mem u trees), assume (below_q u))
            val ts = J.tree_parts sets tu
            val bs = below_parts symbols ts bu
            val ta = find (Var a') ts
            val ax = impEs (inside ha) [ta, below_of bs (Var a')]
            val e = image_is (ts @ [hy]) u
            val th = move says_axiom (sym e) (say "axiom_general" [new_point hy, image_point ta] (ax :: image_tree ta :: new_facts hy) (right_side e))
          in allInI y' names (allInI a' whole (enter (is_set sets u) u (impIs [concl tu, concl bu] th))) end
        val closed_ = close_def_with [y', a'] (sy "isArithmeticClosed" [whole]) (andIs (List.map scheme A.scheme_names @ [general]))
      in allInI x pa (inside (A.least_in (assume (mem vx pa)) closed_)) end

    (* ---- proofs ----
       isProofTemplate(z, s, a): in each complete extension, z with x in the hole proves the image of a, for each formula x that is put for the letter *)
    val (h', m') = (V "h", V "m'")
    val () = define_form ("isProofTemplate", ["z", "s", "a"], all h' (all m' (imps [MKTDSCompleteExtensions.complete vh_, letter_formula (Var m')]
          (proves_ (sy "filled_template" [vh_, vz, Var m'], sy "letter_image" [vh_, vs, Var m', va])))))
    fun proof_template z a = sy "isProofTemplate" [z, s, a]
    val h_complete = assume (MKTDSCompleteExtensions.complete vh_)
    val _ = List.app (fn u => ignore (MKTDSTreeCodes.tree_code (fn u => u) u)) [by_axiom va, by_mp va vb]
    val shown = MKTDSFreshNames.given_consistency
    fun is_proof_template z a th =
      let val x = V "x0"          (* |- z with x in the hole proves the image of a, under what is fixed *)
      in close_def_with [h', m'] (proof_template z a) (allI h' (allI m' (allE (Var m') (allI x (impIs [concl h_complete, concl h_letter] (shown th)))))) end
    fun used_template h = impEs (alls [vh_, m] (open_def h)) [h_complete, h_letter]
    fun some_template a = ex_in z templates (proof_template vz a)
    val axioms_have_templates =
      let val h = assume (mem va pa)
          val (ta, ba) = (assume (mem va trees), assume (below_q va))
          val zu = number "by_axiom" [template_of va s]
          val tz = is_template ta
          val e = trans (filled_of "number_by_axiom" hm [tz]) (cong (fn w => symbol "by_axiom" [w]) (sym (is_image va)))
          val th = use_rule "proof_axiom" [image_point ta] [impEs (allInE image_of_axiom h) [ta, ba], image_tree ta] (proves_ (symbol "by_axiom" [image va], image va))
          val th = move (fn w => proves_ (w, image va)) (sym e) th
      in allInI a pa (impIs [concl ta, concl ba] (exInI z (proof_template vz va) (template [tz] zu) (is_proof_template zu va th))) end
    val proofs_have_templates =        (* u a tree below q that proves a in PA: a is a tree, and some template gives proofs of its images *)
      let
        val (u', a') = (fresh (), fresh ())
        fun good (u, a) = imps [mem u trees, below_q u] (conj (mem a trees) (some_template a))
        val spec = (u', a', good (Var u', Var a'))
        val whole = pairs_with (#1 spec) (#2 spec) (#3 spec)
        fun enter sets (u, a) f =
          let val (tu, bu) = (assume (mem u trees), assume (below_q u))
          in impE (#1 (in_pairs sets spec (u, a))) (impIs [concl tu, concl bu] (f (tu, bu))) end
        fun leave sets st th = impE (#2 (in_pairs sets spec st)) th
        val names_ = ["by_axiom", "by_mp"]
        fun raw_tree h = impE (#2 (opened names_ (concl h))) h
        fun parts_ sets tu bu = let val ts = J.tree_parts sets (raw_tree tu) in (ts, below_parts names_ ts bu) end
        fun find v ts = valOf (List.find (fn h => element h = v) ts) handle Option => raise MKTDS "proofs_have_templates"
        val closed_ = prove_closed whole pa
          (fn a => fn m => let val sa = set_of m in enter [sa] (by_axiom a, a) (fn (tu, bu) =>
             let val (ts, bs) = parts_ [sa] tu bu val ta = find a ts
             in andI2 ta (impEs (allInE axioms_have_templates m) [ta, below_of bs a]) end) end)
          (fn (u, v, a, b) => fn hp => fn hq' =>
             let val sets = List.map set_ [u, v, a, b]
             in enter sets (by_mp u v, b) (fn (tu, bu) =>
                  let
                    val (ts, bs) = parts_ sets tu bu
                    val r1 = impEs (leave sets (u, oimp a b) hp) [find u ts, below_of bs u]
                    val r2 = impEs (leave sets (v, a) hq') [find v ts, below_of bs v]
                    val (ti, ta) = (andE1 r1, andE1 r2)
                    val tb = find b (J.tree_parts sets ti)
                  in andI2 tb (members (andE2 r1, fn (h1, p1) => members (andE2 r2, fn (h2, p2) =>
                       let
                         val zu = number "by_mp" [element h1, element h2]
                         val (f1, f2) = (filled_point hm h1, filled_point hm h2)
                         val (t1, t2) = (allInE filled_trees h1, allInE filled_trees h2)
                         val k1 = move (fn w => proves_ (element f1, w)) (image_is [ta, tb] (oimp a b)) (used_template p1)
                         val th = by_theorem detachment [(3, image a)] [f1, f2, image_point ta, image_point tb] [t1, t2, image_tree ta, image_tree tb, k1, used_template p2]
                                    (proves_ (symbol "by_mp" [element f1, element f2], image b))
                         val th = move (fn w => proves_ (w, image b)) (sym (filled_of "number_by_mp" hm [h1, h2])) th
                       in exInI z (proof_template vz b) (template [h1, h2] zu) (is_proof_template zu b th) end))) end) end)
        val h = assume (proof vu va pa)
        val (tu, bu) = (assume (mem vu trees), assume (below_q vu))
        val (su, sa) = proof_sets h
        val th = impEs (leave [su, sa] (vu, va) (proof_member h closed_)) [tu, bu]
      in shown (allInI (V "q0") names (allInI (V "p0") names (allInI u trees (allI a (impIs [concl bu, concl h] th))))) end
  end
end;
