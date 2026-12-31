(* program/mktds/mktds_letter_substitution.ML: the template of a formula c in which an unknown formula stands for the letter and two names are swapped.
   Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_invariant_statements.ML.dev.md.

   s is the pair of two names p and q. letter_template(c, s) goes through c: it swaps p and q as names of variables, and for each code_app(letter_sign, t)
   it has "for all p, if p = t', the hole is true of p", where t' is the template of t. It is defined for all sets c by recursion. *)
use "mktds/mktds_truth_classes.ML";
use "mktds/mktds_arithmetic_model.ML";
use "mktds/mktds_arithmetic_numbers.ML";
use "mktds/mktds_tree_codes.ML";
use "mktds/mktds_provability.ML";
use "mktds/mktds_extension_arithmetic.ML";
use "mktds/mktds_extension_rules.ML";
use "mktds/mktds_extension_trees.ML";
use "mktds/mktds_truth_definitions.ML";
use "mktds/mktds_letter_templates.ML";
structure MKTDSLetterSubstitution =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure C = MKTDSTreeCodes
    structure F = MKTDSArithmeticFormulas
    structure M = MKTDSArithmeticNumbers
    structure Model = MKTDSArithmeticModel
    structure Pr = MKTDSProvability
    structure T = MKTDSTruthClasses
    open MKTDSExtensionArithmetic MKTDSExtensionRules MKTDSExtensionTrees MKTDSLetterTemplates
    val [m, p, q, t, y'] = List.map V ["m'", "p", "q", "t", "y'"]
    val [vm, vp, vq, vt, vy'] = List.map Var [m, p, q, t, y']
    val trees = M.trees
    val set_of = A.member_set
    val variable = A.variable
    val row2 = Model.row2
    val hole = variable F.n_
    fun into (u, t) su prove = A.into_class (u, t) su prove
    val out = A.out_of
  in
    val letter_sign = sy "letter_sign" []
    (* code_wrapped(p, x) with the term t for n_ *)
    val () = define_term ("code_wrapped_at", ["p", "x", "t"], A.forall vp (oimp (A.equal (variable vp) vt) (MKTDSTruthDefinitions.true_at vx (variable vp))))
    val () = constructors := !constructors @ ["code_wrapped_at"]
    fun wrapped_at p x t = sy "code_wrapped_at" [p, x, t]
    (* the terms of PA for these functions of trees *)
    val () = List.app (fn u => ignore (C.tree_code (fn u => u) u)) [variable va, code_const va, code_app va vb, code_bind va vb, wrapped_at va vb vc]
    fun number f us = sy ("number_" ^ f) us

    (* ---- the recursion ---- *)
    fun some_sets xs ps = List.foldr (fn (x, p) => ex x p) (conjs (List.map (set o Var) xs @ ps)) xs
    val () = define_form ("isOtherShape", ["c"], conjs [neg (some_sets [y] [eq vc (variable vy)]), neg (some_sets [a, b] [eq vc (code_app va vb)]),
          neg (some_sets [y, a] [eq vc (code_bind vy va)])])
    fun other c = sy "isOtherShape" [c]
    fun new_name s y = Pr.quotation (swapped s y)
    fun variable_part s y = number "code_var" [new_name s y]
    fun letter_part s u = number "code_wrapped_at" [Pr.quotation (first_name_of s), hole, u]
    fun application_part u v = number "code_app" [u, v]
    fun binder_part s y u = number "code_bind" [new_name s y, u]
    val () = define_term ("letter_step", ["t", "c", "s"], class z (ors
      [some_sets [y] [eq vc (variable vy), mem vz (variable_part vs vy)],
       some_sets [b] [eq vc (code_app letter_sign vb), mem vz (letter_part vs (row2 vt vb vs))],
       some_sets [a, b] [neg (eq va letter_sign), eq vc (code_app va vb), mem vz (application_part (row2 vt va vs) (row2 vt vb vs))],
       some_sets [y, a] [eq vc (code_bind vy va), mem vz (binder_part vs vy (row2 vt va vs))],
       conj (other vc) (mem vz (Pr.quotation vc))]))
    fun step (t, c, s) = sy "letter_step" [t, c, s]
    (* the case i of a member: f gets |- isSet for the witnesses, the facts and |- z in ... *)
    fun by_cases goal th f = case concl th of
        Node ("Or", _, ps) => orE goal th (List.map (fn (i, p) =>
          let
            fun go k ws h = if k = 0 then
                  let val hs = parts (length (conjuncts (concl h))) h val n = length hs
                      val w = length ws
                  in f i (List.take (hs, w), List.take (List.drop (hs, w), n - w - 1), List.last hs) end
                else obtain h (fn (w, h) => go (k - 1) (w :: ws) h)
          in go (List.nth ([1, 1, 2, 2, 0], i - 1)) [] (assume p) end) (numbered ps))
      | _ => raise MKTDS "by_cases"
    val code_names = ["code_var", "code_const", "code_app", "code_bind"]
    val (template_row, template_equation) = Model.recursion {rows = "letter_rows", value = "letter_template", attempt = "isLetterAttempt"} step
      (Model.both_ways step (fn ({trans = hk, sub, agree, sets} : Model.use) => fn (t', c, s) => fn hz =>
        into (element hz, step (t', c, s)) (set_of hz) (fn goal => by_cases goal (out hz) (fn i => fn (ws, facts, m) =>
          let
            val z = element hz
            val ss = List.last sets
            fun deeper () =          (* the two parts of c are in the transitive class *)
              let
                val e = List.last facts
                val e = impE (#2 (opened code_names (concl e))) e
                fun split p = case p of Node ("pair", _, [s, u]) => (s, u) | _ => raise MKTDS "letter_step"
                val whole = split (definiens e)
                fun by_sub h = allInE (open_def sub) h
                val (_, h) = T.components hk (ws @ sets) whole (fn w => fn h => by_sub (move (mem w) (sym e) h))
              in T.components hk (ws @ sets) (split (#2 whole)) (fn _ => fn h' => allInE (open_def (allInE (open_def hk) h)) h') end
            val us = List.map set_name ws
          in choose i (case i of
               2 => let val (_, hb) = deeper () in give (ws @ facts @ [move (fn u => mem z (letter_part s u)) (agree hb ss) m]) us end
             | 3 => let val (ha, hb) = deeper ()
                        val (ea, eb) = (agree ha ss, agree hb ss)
                        val m = move (fn u => mem z (application_part u (left_side eb))) ea m
                    in give (ws @ facts @ [move (fn u => mem z (application_part (right_side ea) u)) eb m]) us end
             | 4 => let val (_, ha) = deeper ()
                    in give (ws @ facts @ [move (fn u => mem z (binder_part s (hd us) u)) (agree ha ss) m]) us end
             | _ => give (ws @ facts @ [m]) us) goal end))))
    fun template_of c s = sy "letter_template" [c, s]
    val rows = sy "letter_rows" []

    (* ---- the equations ---- *)
    (* |- letter_template(c, s) = u by the case i; clash j: Bot from the facts of another case j *)
    fun value_is sets (c, s) i u forth back clash =
      let val step = step (rows, c, s)
      in trans (at_with (List.map (is_set sets) [c, s]) [c, s] template_equation) (same_class step u
           (fn hz => let val goal = mem (element hz) u in by_cases goal (out hz) (fn j => fn (ws, facts, m) =>
              if i = j then forth (ws, facts, m) else raa goal (clash j (ws, facts))) end)
           (fn hz => into (element hz, step) (set_of hz) (choose i (back hz)))) end
    val [sa, sb, sc, ss, sy_] = List.map set_ [va, vb, vc, vs, vy]
    val _ = is_set [] letter_sign
    fun same_part sets e = #2 (T.as_pairs sets e)
    fun same_parts sets e = pair_parts sets (same_part sets e)
    (* Bot, from |- isOtherShape(c), if c is of the shape k with the parts ws *)
    fun not_other k hs ws o_ = let val no = List.nth (parts 3 (open_def o_), k) in case concl no of
          Node (_, _, [p]) => notE no (give hs ws p) | _ => raise MKTDS "not_other" end
    fun other_kind sets (ws, facts) = T.codes_differ (ws @ sets) (List.last facts)
    val template_of_variable =                    (* letter_template(code_var(y), s) = the variable with the swapped name *)
      let val c = variable vy val sets = [sy_, ss]
      in allSetIs [y, s] (value_is sets (c, vs) 1 (variable_part vs vy)
           (fn (ws, facts, m) => move (fn w => mem (element m) (variable_part vs w)) (sym (same_part (ws @ sets) (hd facts))) m)
           (fn hz => give [sy_, refl c, hz] [vy])
           (fn 5 => (fn (_, facts) => not_other 0 [sy_, refl c] [vy] (hd facts)) | _ => other_kind sets)) end
    val template_of_binder =
      let val c = code_bind vy va val sets = [sy_, sa, ss]
          val r1 = template_row [sa, ss] (va, vs)
          fun part w u = binder_part vs w u
          fun forth (ws, facts, m) =
            let val [y', a'] = List.map set_name ws
                val (e1, e2) = same_parts (ws @ sets) (hd facts)
                val m = move (fn w => mem (element m) (part w (row2 rows a' vs))) (sym e1) m
                val m = move (fn w => mem (element m) (part vy (row2 rows w vs))) (sym e2) m
            in move (fn w => mem (element m) (part vy w)) r1 m end
          fun back hz = give [sy_, sa, refl c, move (fn w => mem (element hz) (part vy w)) (sym r1) hz] [vy, va]
      in allSetIs [y, a, s] (value_is sets (c, vs) 4 (part vy (template_of va vs)) forth back
           (fn 5 => (fn (_, facts) => not_other 2 [sy_, sa, refl c] [vy, va] (hd facts)) | _ => other_kind sets)) end
    val template_of_application =                 (* a not the sign of the letter *)
      let val c = code_app va vb val sets = [sa, sb, ss]
          val no = assume (neg (eq va letter_sign))
          val (r1, r2) = (template_row [sa, ss] (va, vs), template_row [sb, ss] (vb, vs))
          fun forth (ws, facts, m) =
            let val [a', b'] = List.map set_name ws
                val (e1, e2) = same_parts (ws @ sets) (List.last facts)
                val m = move (fn w => mem (element m) (application_part (row2 rows w vs) (row2 rows b' vs))) (sym e1) m
                val m = move (fn w => mem (element m) (application_part (row2 rows va vs) (row2 rows w vs))) (sym e2) m
                val m = move (fn w => mem (element m) (application_part w (row2 rows vb vs))) r1 m
            in move (fn w => mem (element m) (application_part (template_of va vs) w)) r2 m end
          fun back hz =
            let val m = move (fn w => mem (element hz) (application_part w (template_of vb vs))) (sym r1) hz
                val m = move (fn w => mem (element hz) (application_part (row2 rows va vs) w)) (sym r2) m
            in give [sa, sb, no, refl c, m] [va, vb] end
      in allSetIs [a, b, s] (impI (concl no) (value_is sets (c, vs) 3 (application_part (template_of va vs) (template_of vb vs)) forth back
           (fn 5 => (fn (_, facts) => not_other 1 [sa, sb, refl c] [va, vb] (hd facts))
             | 2 => (fn (ws, facts) => notE no (#1 (same_parts (ws @ sets) (hd facts))))
             | _ => other_kind sets))) end
    val template_of_letter =
      let val c = code_app letter_sign vb val sets = [sb, ss]
          val r1 = template_row [sb, ss] (vb, vs)
          fun forth (ws, facts, m) =
            let val e2 = #2 (same_parts (ws @ sets) (hd facts))
                val m = move (fn w => mem (element m) (letter_part vs (row2 rows w vs))) (sym e2) m
            in move (fn w => mem (element m) (letter_part vs w)) r1 m end
          fun back hz = give [sb, refl c, move (fn w => mem (element hz) (letter_part vs w)) (sym r1) hz] [vb]
      in allSetIs [b, s] (value_is sets (c, vs) 2 (letter_part vs (template_of vb vs)) forth back
           (fn 5 => (fn (_, facts) => not_other 1 [is_set [] letter_sign, sb, refl c] [letter_sign, vb] (hd facts))
             | 3 => (fn (ws, facts) => notE (hd facts) (sym (#1 (same_parts (ws @ sets) (List.last facts)))))
             | _ => other_kind sets)) end
    val template_of_other =
      let val h = assume (other vc) val sets = [sc, ss]
          fun clash k (ws, facts) = not_other k (ws @ facts) (List.map set_name ws) h
      in allSetIs [c, s] (impI (concl h) (value_is sets (vc, vs) 5 (Pr.quotation vc) (fn (_, _, m) => m) (fn hz => by [h, hz])
           (fn 1 => clash 0 | 4 => clash 2 | 3 => clash 1
             | _ => (fn (ws, facts) => not_other 1 (is_set [] letter_sign :: ws @ facts) (letter_sign :: List.map set_name ws) h)))) end
    val constant_is_other =
      let val own = eq (code_const vy)
          fun no xs u = let val p = some_sets xs [own u] in notI p
                (let fun go hs h = case concl h of Node ("Ex", _, _) => obtain h (fn (_, h) => go hs h)
                       | _ => let val ps = parts (length xs + 1) h in T.codes_differ (sy_ :: List.take (ps, length xs)) (List.last ps) end in go [] (assume p) end) end
      in allSetI y (close_def_with [y', a, b] (other (code_const vy)) (andIs [no [y'] (variable vy'), no [a, b] (code_app va vb), no [y', a] (code_bind vy' va)])) end
  end
end;
