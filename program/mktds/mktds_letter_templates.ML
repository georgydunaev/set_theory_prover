(* program/mktds/mktds_letter_templates.ML: terms of PA with one variable, the hole, that show how a proof is built around a formula put for the letter,
   and their values in a complete extension. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices:
   mktds_invariant_statements.ML.dev.md.

   A template is a term built by pa_pair from quotations of trees and the variable n_. filled_template(h, z, m) is the point of h that z has as its
   value if n_ has the value m. So m is only put into pairs. *)
use "mktds/mktds_arithmetic_laws.ML";
use "mktds/mktds_arithmetic_bounds.ML";
use "mktds/mktds_arithmetic_model.ML";
use "mktds/mktds_arithmetic_numbers.ML";
use "mktds/mktds_tree_codes.ML";
use "mktds/mktds_provability.ML";
use "mktds/mktds_extension_values.ML";
use "mktds/mktds_extension_points.ML";
use "mktds/mktds_extension_arithmetic.ML";
use "mktds/mktds_extension_rules.ML";
use "mktds/mktds_extension_trees.ML";
use "mktds/mktds_invariant_statements.ML";
structure MKTDSLetterTemplates =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure F = MKTDSArithmeticFormulas
    structure K = MKTDSArithmeticBounds
    structure M = MKTDSArithmeticNumbers
    structure P = MKTDSExtensionPoints
    structure Pr = MKTDSProvability
    structure R = MKTDSExtensionTruth
    structure W = MKTDSExtensionValues
    open MKTDSExtensionArithmetic MKTDSExtensionRules MKTDSExtensionTrees
    val [m, p, q, t] = List.map V ["m'", "p", "q", "t"]                      (* [WHY] the theorems of MKTDSExtensionTruth bind m *)
    val [vm, vp, vq, vt] = List.map Var [m, p, q, t]
    val trees = M.trees
    val set_of = A.member_set
    val hole = A.variable F.n_
  in
    (* ---- names ---- s is the pair of two names p and q. *)
    fun with_names p' = ex p (ex q (conjs [set vp, set vq, eq vs (pair vp vq), p']))
    val () = List.app define_term
      [("first_name_of", ["s"], class x (with_names (mem vx vp))),
       ("swapped_name", ["s", "y"], class x (with_names (disj (conj (eq vy vp) (mem vx vq))
          (conj (neg (eq vy vp)) (disj (conj (eq vy vq) (mem vx vp)) (conj (neg (eq vy vq)) (mem vx vy)))))))]
    fun first_name_of s = sy "first_name_of" [s]
    fun swapped s y = sy "swapped_name" [s, y]
    local
      val [sp, sq] = List.map set_ [vp, vq]
      val s0 = pair vp vq
      (* {x | some p', q' with (p, q) = (p', q') and r} = u, where r says "x in u" for p, q under the facts *)
      fun class_is t u facts =
        same_class t u
          (fn h => obtain (A.out_of h) (fn (_, th) => obtain th (fn (_, th) =>
             case parts 4 th of [s1, s2, e, r] => let
                 val (e1, e2) = pair_parts [sp, sq, s1, s2] e
                 fun back_ (Node (_, _, [_, Var x])) (Node (_, _, [_, Var y])) q = put [] vp x (put [] vq y q) | back_ _ _ q = q
                 val r1 = let val z = fresh () in impE (replace z (put [] (Var z) (case concl e1 of Node (_, _, [_, Var x]) => x | _ => p) (concl r)) (sym e1)) r end
                 val r2 = let val z = fresh () in impE (replace z (put [] (Var z) (case concl e2 of Node (_, _, [_, Var x]) => x | _ => q) (concl r1)) (sym e2)) r1 end
             in by (r2 :: facts (element h)) (mem (element h) u) end | _ => raise MKTDS "class_is")))
          (fn h => A.into_class (element h, t) (set_of h) (give (sp :: sq :: refl s0 :: h :: facts (element h)) [vp, vq]))
    in
      val first_name_is = allSetIs [p, q] (class_is (first_name_of s0) vp (fn _ => []))                         (* first_name_of((p, q)) = p *)
      val swapped_first = allSetIs [p, q] (class_is (swapped s0 vp) vq (fn _ => [refl vp]))
      val swapped_second = allSetIs [p, q] (class_is (swapped s0 vq) vp (fn u => [refl vq, two_cases (eq vq vp)
            (fn e => orI2 (neg (eq vq vp)) (iffI (impI (mem u vq) (move (mem u) e (assume (mem u vq)))) (impI (mem u vp) (move (mem u) (sym e) (assume (mem u vp))))))
            (fn no => orI1 (iff (mem u vq) (mem u vp)) no)]))
      val swapped_other = let val (n1, n2) = (assume (neg (eq vy vp)), assume (neg (eq vy vq)))
            in allSetIs [p, q] (allI y (impIs [concl n1, concl n2] (class_is (swapped s0 vy) vy (fn _ => [n1, n2])))) end
    end

    (* ---- templates ---- *)
    val number_pair = F.pa_pair
    val () = define_term ("constant_templates", [], class z (ex_in t trees (eq vz (Pr.quotation vt))))             (* the quotations of trees *)
    val constants = sy "constant_templates" []
    val () = define_form ("isTemplateClosed", ["r"], conjs
      [inr hole, inr A.pa_zero, inr (A.succ A.pa_zero), all_in q constants (inr vq), all_in a vr (all_in b vr (inr (number_pair va vb)))])
    val () = define_term ("letter_templates", [], class x (all r (imp (sy "isTemplateClosed" [vr]) (mem vx vr))))
    val templates = sy "letter_templates" []
    fun clause i u hs = A.in_least (u, templates) (is_set (List.map set_of hs) u) (fn (cs, lift) =>
          List.foldl (fn (h, c) => allInE c (case concl h of Node (_, _, [_, t]) => if t = templates then lift h else h | _ => h)) (List.nth (cs, i)) hs)
    val quotation_sets = fn ht => set_of (closed_number (quotation_number ht))
    fun constant_template ht =
          let val u = Pr.quotation (element ht)
          in clause 3 u [A.into_class (u, constants) (quotation_sets ht) (fn goal => case goal of
               Node (_, [x], [_, p]) => exInI x p ht (refl u) | _ => raise MKTDS "constant_template")] end
    val (hole_template, zero_template, one_template) = (clause 0 hole [], clause 1 A.pa_zero [], clause 2 (A.succ A.pa_zero) [])
    (* |- u in letter_templates, for a term u built by pa_pair and the terms number_f; hs: for its parts. A theorem for each number_f. *)
    val template_lemmas = ref [] : (string * thm) list ref
    fun template hs u = case List.find (fn h => element h = u) hs of
        SOME h => h
      | NONE => (case u of
          Node ("pa_zero", _, _) => zero_template
        | Node ("pa_succ", _, [Node ("pa_zero", _, _)]) => one_template
        | Node ("pa_pair", _, [s, t]) => clause 4 u [template hs s, template hs t]
        | Node (f, _, us) => List.foldl (fn (v, th) => allInE th (template hs v)) (MKTDSArithmeticLaws.renamed (template_lemma f (length us))) us
        | _ => raise MKTDS "template")
    and template_lemma f n = case List.find (fn (g, _) => g = f) (!template_lemmas) of
        SOME (_, th) => th
      | NONE =>
          let val xs = List.take ([p, q, t, m], n)
              val u = sy f (List.map Var xs)
              val e = R.definition u
              val th = move (fn w => mem w templates) (sym e) (template (List.map (fn x => assume (mem (Var x) templates)) xs) (definiens e))
              val th = List.foldr (fn (x, th) => allInI x templates th) th xs
          in (template_lemmas := (f, th) :: !template_lemmas; th) end

    (* ---- their values ---- *)
    val () = define_term ("filled_template", ["h", "z", "m'"], P.point (W.with_values vz (MKTDSArithmeticModel.update zero F.n_ vm)))
    fun filled z m = sy "filled_template" [vh_, z, m]
    val hm = point_of vm
    val env = R.environment_of [(F.n_, hm)]
    val values_ = R.assignment_name (#hs env)
    fun filled_is h = case concl h of                                          (* from |- z has the value n: |- filled_template(h, z, m) = n *)
        Node (_, _, [_, z, _, _]) => trans (unfold [] (filled z vm)) (#2 (R.opened_value h)) | _ => raise MKTDS "filled_is"
    fun has z = R.has_value z values_ (filled z vm)
    fun has_own h = case concl h of Node (_, _, [_, z, _, _]) => move (R.has_value z values_) (sym (filled_is h)) h | _ => raise MKTDS "has_own"
    (* |- u has a value, from |- z has its value for the parts z *)
    fun value_with sets hs u = R.value_from (fn w => List.find (fn h => (case concl h of Node (_, _, [_, w', _, _]) => w' = w | _ => false)) hs, sets, R.set_of_assignment (#hs env)) u
    fun quoted_value ht = R.closed_value (#hs env) (closed_number (quotation_number ht))
    val filled_of_quotation = all_points [m] (allInI t trees (                               (* filled_template(h, quotation(t), m) = point_of_tree(h, t) *)
          let val ht = assume (mem vt trees) in trans (filled_is (quoted_value ht)) (sym (is_tree_point vt)) end))
    val filled_of_hole = all_points [m] (filled_is (R.value env hole))
    val zero_value = all_points [m] (filled_is (R.value env A.pa_zero))
    val one_value = all_points [m] (filled_is (R.value env (A.succ A.pa_zero)))
    val templates_have_values = all_points [m] (
      let fun good z = conj (has z) (mem (filled z vm) points)
          fun result h hp = let val e = filled_is h in andI2 (has_own h) (move (fn w => mem w points) (sym e) hp) end
          fun number h = R.value_name h
          fun plain u = let val h = R.value env u in result h (point [hm] (number h)) end
      in K.least_induction ("isTemplateClosed", templates) good
          [fn _ => plain hole, fn _ => plain A.pa_zero, fn _ => plain (A.succ A.pa_zero),
           fn hs => members (A.out_of (#1 (hd hs)), fn (ht, e) => move good (sym e)
                (let val h = quoted_value ht in result h (allInE P.point_in (term_of_closed (closed_number (quotation_number ht)))) end)),
           fn [(h1, SOME i1), (h2, SOME i2)] =>
                let val h = value_with [set_of h1, set_of h2] [andE1 i1, andE1 i2] (number_pair (element h1) (element h2))
                in result h (point [andE2 i1, andE2 i2] (number h)) end
            | _ => raise MKTDS "templates_have_values"] end)
    fun filled_point hm hz = andE2 (allInE (at_points templates_have_values [hm]) hz)
    (* |- filled_template(h, number_f(z, ...), m) = point_f(h, filled_template(h, z, m), ...), for templates z, ... *)
    val filled_lemmas = ref [] : (string * thm) list ref
    fun filled_lemma f n = case List.find (fn (g, _) => g = f) (!filled_lemmas) of
        SOME (_, th) => th
      | NONE =>
          let val xs = List.take ([p, q, t, z], n)
              val hs = List.map (fn x => assume (mem (Var x) templates)) xs
              val vs = List.map (fn h => andE1 (allInE (at_points templates_have_values [hm]) h)) hs
              val th = filled_is (value_with (List.map set_of hs) vs (sy f (List.map Var xs)))
              val th = all_points [m] (List.foldr (fn (x, th) => allInI x templates th) th xs)
          in (filled_lemmas := (f, th) :: !filled_lemmas; th) end
    fun filled_of f hm hs = List.foldl (fn (h, th) => allInE th h) (MKTDSArithmeticLaws.renamed (at_points (filled_lemma f (length hs)) [hm])) hs
  end
end;
