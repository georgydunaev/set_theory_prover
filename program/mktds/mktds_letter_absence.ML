(* program/mktds/mktds_letter_absence.ML: the images of codes keep "y is not free", "t is a term" and "e is c with t put for y". Untrusted: every
   theorem is a value of MKTDSPedestal.thm. Choices: mktds_invariant_statements.ML.dev.md. *)
use "mktds/mktds_side_conditions.ML";
use "mktds/mktds_truth_classes.ML";
use "mktds/mktds_arithmetic_equations.ML";
use "mktds/mktds_substitution_values.ML";
use "mktds/mktds_arithmetic_bounds.ML";
use "mktds/mktds_arithmetic_numbers.ML";
use "mktds/mktds_tree_order.ML";
use "mktds/mktds_judgements.ML";
use "mktds/mktds_fresh_names.ML";
use "mktds/mktds_extension_arithmetic.ML";
use "mktds/mktds_extension_truths.ML";
use "mktds/mktds_extension_rules.ML";
use "mktds/mktds_extension_proofs.ML";
use "mktds/mktds_extension_trees.ML";
use "mktds/mktds_letter_templates.ML";
use "mktds/mktds_letter_substitution.ML";
use "mktds/mktds_letter_images.ML";
use "mktds/mktds_letter_symbols.ML";
structure MKTDSLetterAbsence =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure F = MKTDSArithmeticFormulas
    structure Fr = MKTDSFreshNames
    structure J = MKTDSJudgements
    structure K = MKTDSArithmeticBounds
    structure M = MKTDSArithmeticNumbers
    structure O = MKTDSTreeOrder
    structure R = MKTDSExtensionTruth
    structure T = MKTDSTruthClasses
    structure U = MKTDSSubstitutionValues
    open MKTDSExtensionArithmetic MKTDSExtensionTruths MKTDSExtensionRules MKTDSExtensionProofs MKTDSExtensionTrees MKTDSLetterTemplates MKTDSLetterSubstitution MKTDSLetterImages
         MKTDSLetterSymbols
    val [p, q, m] = List.map element [hp, hq, hm]
    val (t, vt, z', vz') = (V "t", Var (V "t"), V "z'", Var (V "z'"))
    val (trees, names) = (M.trees, A.names)
    val set_of = A.member_set
    val variable = A.variable
    val name_tree = M.name_tree
  in
    (* ---- a variable is absent from a point that is built by symbols ---- *)
    (* |- z is not free in u; ths: this for the parts of u that are not opened, "z is not y" for the names y in u, and what is a tree *)
    fun absent_by hs ths (z, u) =
      let val goal = absent z u
          fun by_rule name more = use_rule name hs (more @ ths) goal
      in case known ths goal of
          SOME th => th
        | NONE => (case u of
            Node ("point_code_app", _, [_, a, b]) => by_rule "absent_application" [absent_by hs ths (z, a), absent_by hs ths (z, b)]
          | Node ("point_code_const", _, _) => by_rule "absent_constant" []
          | Node ("point_code_var", _, _) => by_rule "absent_variable" []
          | Node ("point_code_bind", _, [_, y, a]) => if y = z then by_rule "absent_bound" [] else by_rule "absent_binder" [absent_by hs ths (z, a)]
          | Node (_, _, _ :: _) => let val e = R.definition u in move (absent z) (sym e) (absent_by hs ths (z, definiens e)) end
          | _ => raise MKTDS "absent_by") end

    (* ---- the formula that is put for the letter ---- *)
    fun tree_true hy = truth [hy] ("says_tree", [element hy]) []
    fun name_true hy = truth [name_tree hy] ("says_name", [element hy]) [hy]
    fun differ_true (hy, hz) no = truth [hy, hz] ("says_different", [element hy, element hz]) [no]          (* |- y and z are trees, |- not y = z *)
    val wrap_tree = name_tree hp
    val body = symbol "code_true_at" [m, symbol "code_var" [wrap]]                         (* what stands behind "if p = t" *)
    val bound = right_side (point_of_tree_term [] F.n_)
    val bound_is = point_of_tree_term [] F.n_
    val bound_tree = M.tree [] F.n_
    val fixed_points = [hm, tree_point_in wrap_tree]
    fun at_point hy = tree_point_in hy
    val body_absent =                       (* all y in names. if y is not p, y is absent from the body *)
      let
        val hy = assume (mem vy names)
        val ty = name_tree hy
        val no = assume (neg (eq vy p))
        val z = tree_point vy
        val hs = at_point ty :: fixed_points
        val ths = [tree_true ty, m_tree, tree_true wrap_tree, differ_true (ty, wrap_tree) no]
        val own = two_cases (eq vy F.n_)
          (fn e => let val e' = trans (cong tree_point e) bound_is
                   in move (fn w => absent w body) (sym e') (absent_by fixed_points [m_tree, tree_true wrap_tree, move tree bound_is (tree_true bound_tree)] (bound, body)) end)
          (fn no_n => absent_by hs (impE (allInE m_absent hy) no_n :: move (is_apart z) bound_is (differ_true (ty, bound_tree) no_n) :: ths) (z, body))
      in allInI y names (impI (concl no) own) end
    val body_tree = true_tree fixed_points [m_tree, tree_true wrap_tree] body
    val body_point = point fixed_points body
    fun new_tree ht = allInE new_is_tree ht
    (* y a name, T a point with "new y is absent from T": it is absent from what stands for the letter with T *)
    val vT = Var (V "u'")
    val wrapped_absent =
      let
        val hy = assume (mem vy names)
        val tn = new_tree (name_tree hy)
        val z = tree_point (new vy)
        val (hT, tT, aT) = (point_of vT, assume (tree vT), assume (absent z vT))
        val hs = hT :: at_point tn :: fixed_points
        val w = point_wrapped vT
        val base = [tree_true tn, m_tree, tree_true wrap_tree, tT, body_tree]
        val th = two_cases (eq (new vy) p)
          (fn e => move (fn w' => absent w' w) (sym (cong tree_point e)) (absent_by (hT :: fixed_points) base (wrap, w)))
          (fn no => absent_by hs (impE (allInE body_absent (allInE new_is_name hy)) no :: differ_true (tn, wrap_tree) no :: aT :: base) (z, w))
      in allInI y names (all_points [V "u'"] (impIs [concl tT, concl aT] th)) end

    (* ---- the images of codes ---- *)
    (* induction along NotFreeIn(y, c), for |- y is a set: |- c in trees --> good c. The cases get trees, and the facts about the parts *)
    fun not_free_induction sy_ good (on_variable, on_constant, on_application, on_own, on_binder) h =
      let
        fun p' c = imp (mem c trees) (good c)
        val whole = class z (p' vz)
        fun enter su u f = let val ht = assume (mem u trees) in impEs (class_intro z (p' vz) u) [su, impI (concl ht) (f ht)] end
        fun inside h ht = impE (impE (class_elim z (p' vz) (element h)) h) ht
        fun parts_of sets ht = J.tree_parts sets (up_to ["code_var", "code_const", "code_app", "code_bind"] (mem (raw (element ht)) trees) ht)
        and raw u = case #1 (opened ["code_var", "code_const", "code_app", "code_bind"] (eq u u)) of Node (_, _, [_, v]) => v | _ => raise MKTDS "raw"
        fun find v hs = valOf (List.find (fn h => element h = v) hs) handle Option => raise MKTDS "not_free_induction"
        val every = allE whole (open_def h)
        val [c1, c2, c3, c4, c5] = (case concl every of Node (_, _, [q, _]) => conjuncts q | _ => raise MKTDS "not_free_induction")
        fun set_all q f = case q of Node ("AllSet", [x], [body]) => let val sx = set_ (Var x) in allSetI x (f (sx, body)) end | _ => raise MKTDS "set_all"
        fun all_ q f = case q of Node ("All", [x], [body]) => allI x (f (Var x, body)) | _ => raise MKTDS "all_"
        fun imp_ q f = case q of Node ("Imp", _, [a, b]) => impI a (f (assume a, b)) | _ => raise MKTDS "imp_"
        fun member q = case q of Node (_, _, [u, _]) => u | _ => raise MKTDS "member"
        val d1 = set_all c1 (fn (sx, q) => imp_ q (fn (no, q) => enter (is_set [sx] (member q)) (member q) (fn ht => on_variable (find (set_name sx) (parts_of [sx] ht), no))))
        val d2 = set_all c2 (fn (sx, q) => enter (is_set [sx] (member q)) (member q) (fn ht => on_constant (find (set_name sx) (parts_of [sx] ht))))
        val d3 = all_ c3 (fn (u, q) => all_ q (fn (v, q) => imp_ q (fn (h1, q) => imp_ q (fn (h2, q) =>
              let val sets = List.map set_of [h1, h2] in enter (is_set sets (member q)) (member q) (fn ht =>
                let val ts = parts_of sets ht val (tu, tv) = (find u ts, find v ts) in on_application ((tu, inside h1 tu), (tv, inside h2 tv)) end) end))))
        val d4 = set_all c4 (fn (sx, q) =>
              enter (is_set [sx, sy_] (member q)) (member q) (fn ht =>
                let val ts = parts_of [sx, sy_] ht in on_own (find (set_name sx) ts) end))
        val d5 = set_all c5 (fn (sx, q) => all_ q (fn (v, q) => imp_ q (fn (h1, q) =>
              let val sets = [sx, set_of h1] in enter (is_set sets (member q)) (member q) (fn ht =>
                let val ts = parts_of sets ht val tv = find v ts in on_binder (find (set_name sx) ts) (tv, inside h1 tv) end) end)))
        val th = impE every (andIs [d1, d2, d3, d4, d5])
      in impE (class_elim z (p' vz) (element th)) th end
    fun image_at hc = tree_true hc
    val image_absent =         (* y in names, c a tree. if y is not free in c, the new name of y is absent from the image of c *)
      let
        val (hy, hc) = (assume (mem vy names), assume (mem vc trees))
        val h = assume (not_free vy vc)
        val ty = name_tree hy
        val tn = new_tree ty
        val z = tree_point (new vy)
        val hz = at_point tn
        fun good c = absent z (image c)
        fun back e th = move (absent z) (sym e) th
        val base = [tree_true tn]
        val th = not_free_induction (set_of hy) good
          (fn (tx, no) =>
             let val x = element tx val tnx = new_tree tx
             in back (allInE image_of_variable tx) (absent_by [hz, at_point tnx] (tree_true tnx :: differ_true (tn, tnx) (new_apart ty tx no) :: base)
                  (z, symbol "code_var" [tree_point (new x)])) end,
           fn tx => let val e = image_is [tx] (code_const (element tx)) in back e (absent_by [hz, at_point tx] (tree_true tx :: base) (z, right_side e)) end,
           fn ((ta, ia), (tb, ib)) =>
             let val (a, b) = (element ta, element tb)
                 val (pa_, pb) = (image_point ta, image_point tb)
             in two_cases (eq a letter_sign)
                 (fn e => move (fn w => good (code_app w b)) (sym e) (back (allInE image_of_letter tb)
                      (impEs (at_points (allInE wrapped_absent hy) [pb]) [image_tree tb, ib])))
                 (fn no => back (impE (allInE (allInE image_of_application ta) tb) no)
                      (absent_by [hz, pa_, pb] ([ia, ib, image_tree ta, image_tree tb] @ base) (z, symbol "code_app" [image a, image b]))) end,
           fn ta => let val e = allInE (allInE image_of_binder ty) ta
                    in back e (absent_by [hz, image_point ta] (image_tree ta :: base) (z, right_side e)) end,
           fn tx => fn (ta, ia) =>
             let val e = allInE (allInE image_of_binder tx) ta val tnx = new_tree tx
             in back e (absent_by [hz, at_point tnx, image_point ta] (ia :: image_tree ta :: tree_true tnx :: base) (z, right_side e)) end) h
      in allInI y names (allInI c trees (impI (concl h) (impE th hc))) end

    (* ---- numbers below q ---- *)
    fun below_q u = O.below_ u q
    fun parts_below (ha, hb) h =                                              (* |- a and b are below q, from |- (a, b) is below q *)
      let val both = pair (element ha) (element hb)
          fun up first u = impEs (at_with [] [u, both, q] O.below_is_transitive) [allInE (allInE first ha) hb, h]
      in (up O.first_part_is_below (element ha), up O.second_part_is_below (element hb)) end
    val shapes = ["code_var", "code_const", "code_app", "code_bind"]
    (* from |- u is below q for u of a shape: this for the last pair of the shape, and so for its parts *)
    fun below_parts symbols (hs : thm list) h =                  (* hs: |- v in trees; gives |- v is below q for these parts v *)
      let
        fun go h = case concl h of
            Node (_, _, [u, _]) => (case List.find (fn k => element k = u) hs of
                SOME _ => [h]
              | NONE => (case u of
                  Node ("pair", _, [s, t]) => let val (h1, h2) = parts_below (M.tree hs s, M.tree hs t) h in go h1 @ go h2 end
                | _ => []))
          | _ => []
        val h' = impE (#2 (opened (symbols @ shapes) (concl h))) h
      in go h' end
    fun below_of ths u = valOf (List.find (fn h => element_of h = u) ths) handle Option => raise MKTDS "below_of"
    and element_of h = case concl h of Node (_, _, [u, _]) => u | _ => raise MKTDS "element_of"
    val h_consistent = Fr.not_below_itself
    fun not_q h = let val u = element_of h val e = assume (eq u q) in notI (concl e) (notE (allE q h_consistent) (move below_q e h)) end

    (* ---- the images of terms ---- *)
    val terms = A.terms
    fun term_tree ht = allInE J.terms_are_trees ht
    val terms_are_no_signs = K.least_induction ("isTermClosed", terms) (fn u => neg (eq u letter_sign))
      let
        fun no hs u = let val e = assume (eq u letter_sign)
                          val e' = up_to ("letter_sign" :: A.language) (eq (A.raw_term u) (definiens (R.definition letter_sign))) e
                      in notI (concl e) (case A.raw_term u of
                           Node ("code_const", _, [y]) => notE (MKTDSSideConditions.different y (case definiens (R.definition letter_sign) of Node (_, _, [y']) => y' | _ => y)) (#2 (T.as_pairs [] e'))
                         | _ => T.codes_differ (List.map (set_of o #1) hs) e') end
        fun u_ hs i = element (#1 (List.nth (hs, i)))
      in [fn hs => no hs (variable (u_ hs 0)), fn hs => no hs A.pa_zero, fn hs => no hs (A.succ (u_ hs 0)), fn hs => no hs (A.plus (u_ hs 0) (u_ hs 1)),
          fn hs => no hs (A.times (u_ hs 0) (u_ hs 1))] end
    val image_of_term =                        (* t a term: its image is one *)
      let
        fun good u = judgement ("says_term", [image u])
        fun made name ts ihs u =
          let val e = image_is ts u
              val (pts, trs) = (List.map image_point ts, List.map image_tree ts)
          in move (fn w => judgement ("says_term", [w])) (sym e) (use_rule name pts (ihs @ trs) (judgement ("says_term", [right_side e]))) end
        fun two name f [(h1, SOME i1), (h2, SOME i2)] = made name [term_tree h1, term_tree h2] [i1, i2] (f (element h1) (element h2)) | two _ _ _ = raise MKTDS "image_of_term"
      in K.least_induction ("isTermClosed", terms) good
         [fn hs => let val hy = #1 (hd hs) val hn = allInE new_is_name hy val e = allInE image_of_variable (name_tree hy)
                   in move (fn w => judgement ("says_term", [w])) (sym e) (use_rule "term_variable" [tree_point_in (name_tree hn)] [name_true hn, tree_true (name_tree hn)]
                        (judgement ("says_term", [right_side e]))) end,
          fn _ => made "term_zero" [] [] A.pa_zero,
          fn [(h, SOME i)] => made "term_successor" [term_tree h] [i] (A.succ (element h)) | _ => raise MKTDS "image_of_term",
          two "term_sum" A.plus, two "term_product" A.times] end
    val term_absent =       (* t a term, y a tree. if y is not free in t, its new name is absent from the image. [WHY] y need not be a name here; MKTDSSubstitutionValues calls it x *)
      let
        val hy = assume (mem vx trees)
        val tn = new_tree hy
        val z = tree_point (new vx)
        fun good u = imp (not_free vx u) (absent z (image u))
        val sy_ = set_of hy
        fun made hs us_ihs u =           (* u from the terms hs *)
          let val ts = List.map term_tree hs
              val h = assume (not_free vx u)
              val h' = up_to A.language (not_free vx (A.raw_term u)) h
              val sets = sy_ :: List.map set_of hs
              fun split h = case concl h of
                  Node (_, _, [_, Node ("code_app", _, [a, b])]) => let val both = U.absent_part 1 (is_set sets a :: is_set sets b :: sets) [a, b] h in split (andE1 both) @ split (andE2 both) end
                | _ => [h]
              fun absent_in ih = case concl ih of Node (_, _, [n, _]) => impE ih (valOf (List.find (fn k => concl k = n) (split h'))) | _ => raise MKTDS "term_absent"
              val e = image_is ts u
          in impI (concl h) (move (absent z) (sym e) (absent_by (at_point tn :: List.map image_point ts)
                 (tree_true tn :: List.map absent_in us_ihs @ List.map image_tree ts) (z, right_side e))) end
        fun closed_ u = let val e = image_is [] u in impI (not_free vx u) (move (absent z) (sym e) (absent_by [at_point tn] [tree_true tn] (z, right_side e))) end
      in allInI x trees (K.least_induction ("isTermClosed", terms) good
          [fn hs => let val hx = name_tree (#1 (hd hs)) val x' = element hx val tx = new_tree hx val h = assume (not_free vx (variable x'))
                    in impI (concl h) (move (absent z) (sym (allInE image_of_variable hx)) (absent_by [at_point tn, at_point tx]
                         [tree_true tn, tree_true tx, differ_true (tn, tx) (new_apart hy hx (U.absent_part 0 [sy_, set_of hx] [x'] h))] (z, symbol "code_var" [tree_point (new x')]))) end,
           fn _ => closed_ A.pa_zero, fn [(h, SOME i)] => made [h] [i] (A.succ (element h)) | _ => raise MKTDS "term_absent",
           fn [(h1, SOME i1), (h2, SOME i2)] => made [h1, h2] [i1, i2] (A.plus (element h1) (element h2)) | _ => raise MKTDS "term_absent",
           fn [(h1, SOME i1), (h2, SOME i2)] => made [h1, h2] [i1, i2] (A.times (element h1) (element h2)) | _ => raise MKTDS "term_absent"]) end
    val q_not_in_term =      (* a term below q does not have the variable q *)
      let
        val sq = set_of hq
        fun good u = imp (below_q u) (not_free q u)
        fun made hs ihs u =
          let val ts = List.map term_tree hs
              val h = assume (below_q u)
              val bs = below_parts A.language ts h
              val facts = List.map (fn (hx, ih) => impE ih (below_of bs (element hx))) (ListPair.zip (ts, ihs))
          in impI (concl h) (up_to A.language (not_free q u) (E.given (sq :: List.map set_of hs) (#not_free (MKTDSSideConditions.prover (facts @ sq :: List.map set_of hs)) q (A.raw_term u)))) end
      in K.least_induction ("isTermClosed", terms) good
          [fn hs => let val hx = name_tree (#1 (hd hs)) val x = element hx val h = assume (below_q (variable x))
                        val no = not_q (below_of (below_parts [] [hx] h) x)
                        val no' = notI (eq q x) (notE no (sym (assume (eq q x))))
                    in impI (concl h) (E.given [sq, set_of hx] (#not_free (MKTDSSideConditions.prover [no, no', sq, set_of hx]) q (variable x))) end,
           fn _ => made [] [] A.pa_zero, fn [(h, SOME i)] => made [h] [i] (A.succ (element h)) | _ => raise MKTDS "q_not_in_term",
           fn [(h1, SOME i1), (h2, SOME i2)] => made [h1, h2] [i1, i2] (A.plus (element h1) (element h2)) | _ => raise MKTDS "q_not_in_term",
           fn [(h1, SOME i1), (h2, SOME i2)] => made [h1, h2] [i1, i2] (A.times (element h1) (element h2)) | _ => raise MKTDS "q_not_in_term"] end
    val wrap_not_in_term =       (* the wrapper name is absent from the image of a term below q *)
      let val ht = assume (mem vt terms) val h = assume (below_q vt)
      in allInI t terms (impI (concl h) (move (fn w => absent (tree_point w) (image vt)) new_second
           (impE (allInE (allInE term_absent (name_tree hq)) ht) (impE (allInE q_not_in_term ht) h)))) end
  end
end;
