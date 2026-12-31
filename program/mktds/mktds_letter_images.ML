(* program/mktds/mktds_letter_images.ML: the point of a formula in which an unknown formula of a complete extension stands for the letter: its
   equations, and that it is a tree. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_invariant_statements.ML.dev.md.

   letter_image(h, s, x, c) is the value of the template of c, where x is put into the hole. Below p, q and x are fixed variables: two names and the
   formula that is put for the letter. *)
use "mktds/mktds_set_induction.ML";
use "mktds/mktds_truth_classes.ML";
use "mktds/mktds_arithmetic_bounds.ML";
use "mktds/mktds_arithmetic_numbers.ML";
use "mktds/mktds_judgements.ML";
use "mktds/mktds_extension_arithmetic.ML";
use "mktds/mktds_extension_order.ML";
use "mktds/mktds_extension_truths.ML";
use "mktds/mktds_extension_rules.ML";
use "mktds/mktds_extension_proofs.ML";
use "mktds/mktds_extension_trees.ML";
use "mktds/mktds_letter_templates.ML";
use "mktds/mktds_letter_substitution.ML";
structure MKTDSLetterImages =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure F = MKTDSArithmeticFormulas
    structure J = MKTDSJudgements
    structure K = MKTDSArithmeticBounds
    structure M = MKTDSArithmeticNumbers
    structure T = MKTDSTruthClasses
    open MKTDSExtensionArithmetic MKTDSExtensionTruths MKTDSExtensionRules MKTDSExtensionProofs MKTDSExtensionTrees MKTDSLetterTemplates MKTDSLetterSubstitution
    val (p, q, m) = (V "p0", V "q0", V "x0")
    val [vp, vq, vm] = List.map Var [p, q, m]
    val [t, z', y', w] = List.map V ["t", "z'", "y'", "w"]
    val [vt, vz', vy', vw] = List.map Var [t, z', y', w]
    val (trees, names) = (M.trees, A.names)
    val set_of = A.member_set
    val variable = A.variable
    fun name_tree h = M.name_tree h
  in
    (* |- the judgement (j, us) is true in h, from the trees ts, |- us are trees and the facts *)
    fun truth ts (j, us) facts =
      move is_true (point_of_tree_term ts (J.says (j, us))) (allInE truths_are_true (J.state (j, us) (List.map (M.tree ts) us @ facts)))
    fun absent x c = judgement ("says_absent", [x, c])
    fun is_apart x y = judgement ("says_different", [x, y])
    val () = define_form ("isLetterFormula", ["h", "m'"], conjs [mem (Var (V "m'")) points, tree (Var (V "m'")),
          all_in y names (imp (neg (eq vy F.n_)) (absent (tree_point vy) (Var (V "m'"))))])
    fun letter_formula x = sy "isLetterFormula" [vh_, x]

    (* ---- what is fixed ---- *)
    val (hp, hq) = (assume (mem vp names), assume (mem vq names))
    val h_letter = assume (letter_formula vm)
    val [hm, m_tree, m_absent] = parts 3 (open_def h_letter)
    val pair_sets = [set_of hp, set_of hq]
    val s = pair vp vq
    fun new y = swapped s y
    val sets_s = is_set pair_sets s :: pair_sets

    (* ---- the new names ---- *)
    fun name_cases y f1 f2 f3 = two_cases (eq y vp) f1 (fn n1 => two_cases (eq y vq) (f2 n1) (fn n2 => f3 (n1, n2)))
    val new_first = at_with pair_sets [vp, vq] swapped_first                                   (* new(p) = q *)
    val new_second = at_with pair_sets [vp, vq] swapped_second
    fun new_other (n1, n2) = case concl n1 of Node (_, _, [Node (_, _, [y, _])]) => impEs (allE y (at_with pair_sets [vp, vq] swapped_other)) [n1, n2] | _ => raise MKTDS "new_other"
    (* a class that contains p and q contains the new name of each member *)
    fun new_in c (h1, h2) =
      allInI y c (let val hy = assume (mem vy c) fun back e h = move (fn w => mem w c) (sym e) h
        in name_cases vy (fn e => back (trans (cong new e) new_first) h2) (fn _ => fn e => back (trans (cong new e) new_second) h1) (fn n => back (new_other n) hy) end)
    val new_is_name = new_in names (hp, hq)
    val new_is_tree = new_in trees (name_tree hp, name_tree hq)
    val new_differs =                                                       (* names that differ get different new names *)
      let
        val (hy, hz) = (assume (mem vy trees), assume (mem vz' trees))
        val no = assume (neg (eq vy vz'))
        val same = assume (eq (new vy) (new vz'))
        datatype case_ = First of thm | Second of thm * thm | Other of thm * thm
        fun by_case y f = name_cases y (fn e => f (First e)) (fn n => fn e => f (Second (n, e))) (fn n => f (Other n))
        fun value c = case c of First e => trans (cong new e) new_first | Second (_, e) => trans (cong new e) new_second | Other n => new_other n
        fun refute (c, d) =
          let val e = trans (sym (value c)) (trans same (value d))                (* the values are equal *)
          in case (c, d) of
              (First e1, First e2) => notE no (trans e1 (sym e2)) | (Second (_, e1), Second (_, e2)) => notE no (trans e1 (sym e2)) | (Other _, Other _) => notE no e
            | (First _, Second (n, e2)) => notE n (trans e2 e) | (Second (n, e1), First _) => notE n (trans e1 (sym e))
            | (First _, Other (_, n)) => notE n (sym e) | (Other (_, n), First _) => notE n e
            | (Second _, Other (n, _)) => notE n (sym e) | (Other (n, _), Second _) => notE n e end
      in allInI y trees (allInI z' trees (impI (concl no) (notI (concl same) (by_case vy (fn c => by_case vz' (fn d => refute (c, d))))))) end
    fun new_apart hy hz no = impE (allInE (allInE new_differs hy) hz) no

    (* ---- the images ---- *)
    val () = define_term ("letter_image", ["h", "s", "m'", "c"], sy "filled_template" [Var (V "h"), template_of vc vs, Var (V "m'")])
    fun image c = sy "letter_image" [vh_, s, vm, c]
    fun is_image c = unfold [] (image c)
    val x_name = F.n_
    val wrap = tree_point vp
    fun point_wrapped t = symbol "code_wrapped_at" [wrap, vm, t]
    val first_is_p = at_with pair_sets [vp, vq] first_name_is
    (* tree induction by the shapes of codes: goal for a tree c, from the same for its parts *)
    fun shape_induction p' (on_variable, on_application, on_binder, on_other) =
      let
        fun p c = imp (mem c trees) (p' c)
        val whole = class z (p vz)
        fun member sc th = impEs (class_intro z (p vz) (set_name sc)) [sc, th]
        val [sx, h1, h2, h3] = List.map assume [set vc, sy "isTransClass" [vw], sub vc vw, sub vw whole]
        fun known h = impE (class_elim z (p vz) (element h)) (allInE (open_def h3) h)
        val code_names = ["code_var", "code_app", "code_bind"]
        fun deeper e own =
          let
            val e = impE (#2 (opened code_names (concl e))) e
            fun split p = case p of Node ("pair", _, [s, u]) => (s, u) | _ => raise MKTDS "shape_induction"
            val whole = split (definiens e)
            val (_, h) = T.components h1 own whole (fn w => fn h => allInE (open_def h2) (move (mem w) (sym e) h))
          in T.components h1 own (split (#2 whole)) (fn _ => fn h' => allInE (open_def (allInE (open_def h1) h)) h') end
        val hc = assume (mem vc trees)
        fun shape xs u = some_sets xs [eq vc u]
        fun tree_of e hs = J.tree_parts hs (move (fn w => mem w trees) e hc)                (* |- the variables of c are trees *)
        fun find v hs = valOf (List.find (fn h => element h = v) hs) handle Option => raise MKTDS "shape_induction: a part"
        fun raw e = impE (#2 (opened code_names (concl e))) e
        fun back e th = move p' (sym e) th
        val (p1, p2, p3) = (shape [y] (variable vy), shape [a, b] (code_app va vb), shape [y, a] (code_bind vy va))
        val th = two_cases p1 (fn h => obtain h (fn (u, h) => let val [s1, e] = parts 2 h in back e (on_variable (find (Var u) (tree_of (raw e) [s1]))) end))
          (fn n1 => two_cases p2 (fn h => obtain h (fn (u, h) => obtain h (fn (v, h) =>
               let val [s1, s2, e] = parts 3 h
                   val ts = tree_of (raw e) [s1, s2]
                   val (ha, hb) = deeper e [s1, s2]
                   val (ta, tb) = (find (Var u) ts, find (Var v) ts)
               in back e (on_application ((ta, impE (known ha) ta), (tb, impE (known hb) tb))) end)))
             (fn n2 => two_cases p3 (fn h => obtain h (fn (u, h) => obtain h (fn (v, h) =>
                  let val [s1, s2, e] = parts 3 h
                      val ts = tree_of (raw e) [s1, s2]
                      val (_, ha) = deeper e [s1, s2]
                      val ta = find (Var v) ts
                  in back e (on_binder (find (Var u) ts) (ta, impE (known ha) ta)) end)))
                (fn n3 => on_other hc (close_def_with [y, a, b] (other vc) (andIs [n1, n2, n3])))))
        val step = member sx (impI (concl hc) th)
        val every = impE (allE whole MKTDSSetInduction.part_induction) (allSetI x (allSetE (allSetI c (allI w (impIs (List.map concl [h1, h2, h3]) step))) (set_ vx)))
      in allInI c trees (impE (impE (class_elim z (p vz) vc) (allSetE every (set_of hc))) hc) end
    fun use sets th ts = at_with (List.map (is_set sets) ts) ts th
    fun is_sign a = eq a letter_sign
    val template_is_template =          (* all c in trees. letter_template(c, (p, q)) in letter_templates *)
      let
        fun good c = mem (template_of c s) templates
        fun back e th = move (fn w => mem w templates) (sym e) th
        fun name hy = constant_template (allInE new_is_tree hy)
        val const = constant_template (move (fn w => mem w trees) (sym first_is_p) (name_tree hp))
      in shape_induction good
          (fn hy => back (use (set_of hy :: sets_s) template_of_variable [element hy, s]) (template [name hy] (variable_part s (element hy))),
           fn ((ha, ia), (hb, ib)) =>
             let val sets = set_of ha :: set_of hb :: sets_s val (u, v) = (element ha, element hb)
             in two_cases (is_sign u)
                 (fn e => move (fn w => good (code_app w v)) (sym e) (back (use sets template_of_letter [v, s])
                      (template [const, hole_template, ib] (letter_part s (template_of v s)))))
                 (fn no => back (impE (use sets template_of_application [u, v, s]) no) (template [ia, ib] (application_part (template_of u s) (template_of v s)))) end,
           fn hy => fn (ha, ia) => back (use (set_of hy :: set_of ha :: sets_s) template_of_binder [element hy, element ha, s])
                      (template [name hy, ia] (binder_part s (element hy) (template_of (element ha) s))),
           fn hc => fn h => back (impE (use (set_of hc :: sets_s) template_of_other [element hc, s]) h) (constant_template hc)) end
    fun is_template hc = allInE template_is_template hc
    val images_are_points = allInI c trees (let val hc = assume (mem vc trees) in move (fn w => mem w points) (sym (is_image vc)) (filled_point hm (is_template hc)) end)
    fun image_point hc = allInE images_are_points hc
    (* |- letter_image(c) = u, from |- letter_template(c, s) = the template number_f(z, ...) for templates z, ... *)
    fun by_template c e f hs = trans (is_image c) (trans (cong (fn w => filled w vm) e) (filled_of f hm hs))
    fun to_image c e = case concl e of Node (_, _, [_, u]) => trans e (move (fn w => eq w (image c)) (is_image c) (refl (image c))) | _ => e
    fun quoted ht = allInE (at_points filled_of_quotation [hm]) ht                                (* the value of a quotation *)
    fun rewrite_ f e th = trans th (cong f e)
    val own_wrap = trans (quoted (move (fn w => mem w trees) (sym first_is_p) (name_tree hp))) (cong tree_point first_is_p)
    fun image_back c = sym (is_image c)
    val image_of_variable = allInI y trees (
      let val hy = assume (mem vy trees) val hn = allInE new_is_tree hy
      in rewrite_ (fn w => symbol "code_var" [w]) (quoted hn)
           (by_template (variable vy) (use (set_of hy :: sets_s) template_of_variable [vy, s]) "number_code_var" [constant_template hn]) end)
    val image_of_application = allInI a trees (allInI b trees (
      let val (ha, hb) = (assume (mem va trees), assume (mem vb trees)) val no = assume (neg (is_sign va))
          val th = by_template (code_app va vb) (impE (use (set_of ha :: set_of hb :: sets_s) template_of_application [va, vb, s]) no) "number_code_app" [is_template ha, is_template hb]
          val fb = filled (template_of vb s) vm
      in impI (concl no) (rewrite_ (fn w => symbol "code_app" [image va, w]) (image_back vb) (rewrite_ (fn w => symbol "code_app" [w, fb]) (image_back va) th)) end))
    val image_of_letter = allInI b trees (
      let val hb = assume (mem vb trees)
          val const = constant_template (move (fn w => mem w trees) (sym first_is_p) (name_tree hp))
          val th = by_template (code_app letter_sign vb) (use (set_of hb :: sets_s) template_of_letter [vb, s]) "number_code_wrapped_at" [const, hole_template, is_template hb]
          val fb = filled (template_of vb s) vm
          val f1 = filled (element const) vm
          fun w3 (x, y, z) = symbol "code_wrapped_at" [x, y, z]
          val th = rewrite_ (fn w => w3 (w, filled (variable x_name) vm, fb)) own_wrap th
          val th = rewrite_ (fn w => w3 (wrap, w, fb)) (at_points filled_of_hole [hm]) th
      in rewrite_ (fn w => w3 (wrap, vm, w)) (image_back vb) th end)
    val image_of_binder = allInI y trees (allInI a trees (
      let val (hy, ha) = (assume (mem vy trees), assume (mem va trees)) val hn = allInE new_is_tree hy
          val th = by_template (code_bind vy va) (use (set_of hy :: set_of ha :: sets_s) template_of_binder [vy, va, s]) "number_code_bind" [constant_template hn, is_template ha]
          val fa = filled (template_of va s) vm
      in rewrite_ (fn w => symbol "code_bind" [tree_point (new vy), w]) (image_back va) (rewrite_ (fn w => symbol "code_bind" [w, fa]) (quoted hn) th) end))
    val image_of_other = allInI c trees (
      let val hc = assume (mem vc trees) val h = assume (other vc)
      in impI (concl h) (trans (is_image vc) (trans (cong (fn w => filled w vm) (impE (use (set_of hc :: sets_s) template_of_other [vc, s]) h)) (quoted hc))) end)
    (* what is filled in a template is a tree *)
    val filled_trees =
      let fun good z = tree (filled z vm)
          fun back e th = move tree (sym e) th
      in K.least_induction ("isTemplateClosed", templates) good
        [fn _ => back (at_points filled_of_hole [hm]) m_tree,
         fn _ => back (at_points zero_value [hm]) (rule "tree_zero"), fn _ => back (at_points one_value [hm]) (rule "tree_one"),
         fn hs => members (A.out_of (#1 (hd hs)), fn (ht, e) => move good (sym e) (back (quoted ht) (truth [ht] ("says_tree", [element ht]) []))),
         fn [(h1, SOME i1), (h2, SOME i2)] => back (filled_of "pa_pair" hm [h1, h2]) (impEs (at_points (rule "tree_pair") [filled_point hm h1, filled_point hm h2]) [i1, i2])
          | _ => raise MKTDS "filled_trees"] end
    val images_are_trees = allInI c trees (let val hc = assume (mem vc trees) in move tree (sym (is_image vc)) (allInE filled_trees (is_template hc)) end)
    fun image_tree hc = allInE images_are_trees hc
  end
end;
