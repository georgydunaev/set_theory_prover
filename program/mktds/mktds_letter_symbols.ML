(* program/mktds/mktds_letter_symbols.ML: the image of a formula that is written with symbols, and that it keeps "y is not free". Untrusted: every
   theorem is a value of MKTDSPedestal.thm. Choices: mktds_invariant_statements.ML.dev.md.

   image_is goes through a formula and gives |- letter_image(h, (p, q), x, f(c, ...)) = point_f(h, the image of c, ...). *)
use "mktds/mktds_side_conditions.ML";
use "mktds/mktds_truth_classes.ML";
use "mktds/mktds_arithmetic_equations.ML";
use "mktds/mktds_arithmetic_laws.ML";
use "mktds/mktds_arithmetic_bounds.ML";
use "mktds/mktds_arithmetic_numbers.ML";
use "mktds/mktds_judgements.ML";
use "mktds/mktds_extension_arithmetic.ML";
use "mktds/mktds_extension_truths.ML";
use "mktds/mktds_extension_rules.ML";
use "mktds/mktds_extension_proofs.ML";
use "mktds/mktds_extension_trees.ML";
use "mktds/mktds_letter_templates.ML";
use "mktds/mktds_letter_substitution.ML";
use "mktds/mktds_letter_images.ML";
structure MKTDSLetterSymbols =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure M = MKTDSArithmeticNumbers
    structure R = MKTDSExtensionTruth
    structure T = MKTDSTruthClasses
    open MKTDSExtensionArithmetic MKTDSExtensionTruths MKTDSExtensionRules MKTDSExtensionProofs MKTDSExtensionTrees MKTDSLetterTemplates MKTDSLetterSubstitution MKTDSLetterImages
    val [p, q, m] = List.map element [hp, hq, hm]
    val (t, vt) = (V "t", Var (V "t"))
    val trees = M.trees
    val set_of = A.member_set
    val variable = A.variable
    fun is_literal u = R.is_name_code u
  in
    (* ---- the images of symbols ---- *)
    fun not_same u v = assume (neg (eq u v))
    (* the new name of a name y as a point. [WHY] That a name in the formulas is neither p nor q is a hypothesis here, and is proved for the p and q
       of a use. *)
    fun point_name y =
      if is_literal y then trans (cong tree_point (new_other (not_same y p, not_same y q))) (point_of_tree_term [] y)
      else if y = p then cong tree_point new_first else refl (tree_point (new y))
    (* |- a is not the sign of the letter *)
    fun not_letter hs a = case List.find (fn h => concl h = neg (eq a letter_sign)) hs of
        SOME h => h
      | NONE =>
          let val e = assume (eq a letter_sign)
              val sets = List.mapPartial (fn h => case concl h of Node ("In", _, _) => SOME (set_of h) | _ => NONE) hs
              fun opened_sign u = case u of Node (_, _, []) => SOME (R.definition u) | _ => NONE
              val e1 = (case opened_sign a of SOME d => trans (sym d) e | NONE => e)
              val e2 = trans e1 (R.definition letter_sign)
          in notI (concl e) (case (left_side e2, right_side e2) of
               (Node ("code_const", _, [u]), Node ("code_const", _, [v])) => notE (MKTDSSideConditions.different u v) (#2 (T.as_pairs sets e2))
             | _ => T.codes_differ sets e2) end
    (* |- u in trees; hs: for the parts that are not opened. [WHY] A theorem for each symbol: a pair of numbers names its parts more than once, so
       opened terms grow without bound. *)
    val tree_lemmas = ref [] : (string * thm) list ref
    fun tree_is hs u = case List.find (fn h => element h = u) hs of
        SOME h => h
      | NONE => if u = p then M.name_tree hp else (case u of
          Node (f, _, us as _ :: _) => if member f ["singleton", "pair", "bit0", "bit1"] then M.tree (List.map (tree_is hs) (if f = "pair" then us else [])  @ hs) u
                     else List.foldl (fn (v, th) => allInE th (tree_is hs v)) (MKTDSArithmeticLaws.renamed (tree_lemma f (length us))) us
        | Node (f, _, []) => if f = "empty_class" then M.tree [] u else tree_lemma f 0
        | _ => raise MKTDS "tree_is")
    and tree_lemma f n = case List.find (fn (g, _) => g = f) (!tree_lemmas) of
        SOME (_, th) => th
      | NONE =>
          let val xs = List.tabulate (n, fn i => V ("u" ^ Int.toString i))
              val u = sy f (List.map Var xs)
              val e = R.definition u
              val hs = List.map (fn x => assume (mem (Var x) trees)) xs
              val th = move (fn w => mem w trees) (sym e) (tree_is hs (definiens e))
              val th = List.foldr (fn (x, th) => allInI x trees th) th xs
          in (tree_lemmas := (f, th) :: !tree_lemmas; th) end
    val image_lemmas = ref [] : (string * thm) list ref
    (* |- image u = u', where u' is made of symbols point_f; hs: |- v in trees for the parts v that are not opened, and after them |- y in names for
       variables y that stand for names *)
    fun image_is hs u =
      if List.exists (fn h => element h = u) hs then refl (image u) else case u of
        Node ("code_var", _, [y]) => trans (allInE image_of_variable (tree_is hs y)) (cong (fn w => symbol "code_var" [w]) (point_name y))
      | Node ("code_const", _, [y]) => trans (impE (allInE image_of_other (tree_is hs u)) (allSetE constant_is_other (set_of (tree_is hs y)))) (point_of_tree_term hs u)
      | Node ("letter", _, []) => image_of_letter_itself ()
      | Node ("code_bind", _, [y, a]) =>
          let val e = trans (allInE (allInE image_of_binder (tree_is hs y)) (tree_is hs a)) (cong (fn w => symbol "code_bind" [w, image a]) (point_name y))
          in trans e (cong (fn w => symbol "code_bind" [right_side (point_name y), w]) (image_is hs a)) end
      | Node ("code_app", _, [a, b]) =>
          if a = letter_sign then trans (allInE image_of_letter (tree_is hs b)) (cong point_wrapped (image_is hs b)) else
          let val e = impE (allInE (allInE image_of_application (tree_is hs a)) (tree_is hs b)) (not_letter hs a)
              val ea = image_is hs a
              val e = trans e (cong (fn w => symbol "code_app" [w, image b]) ea)
          in trans e (cong (fn w => symbol "code_app" [right_side ea, w]) (image_is hs b)) end
      | Node (f, _, us) =>
          let
            fun is_name v = is_literal v orelse v = p orelse (case v of Var (V x) => String.isPrefix "name" x | _ => false)
                            orelse List.exists (fn h => concl h = mem v A.names) hs
            val kinds = List.map is_name us
            val th = MKTDSArithmeticLaws.renamed (image_lemma f kinds)
            val th = List.foldl (fn (v, th) => allInE th (tree_is hs v)) th us
            fun go done [] th = th
              | go done ((v, name_) :: more) th =
                  let val e = if name_ then point_name v else image_is hs v
                      fun rest w = List.rev done @ w :: List.map (fn (v, name_) => if name_ then tree_point (new v) else image v) more
                  in go (right_side e :: done) more (trans th (cong (fn w => symbol f (rest w)) e)) end
          in go [] (ListPair.zip (us, kinds)) th end
      | _ => raise MKTDS "image_is"
    and image_of_letter_itself () = case List.find (fn (g, _) => g = "letter") (!image_lemmas) of
        SOME (_, th) => th
      | NONE =>                                                                            (* it is code_wrapped(p, x), as a point *)
          let val u = sy "letter" []
              val [vb, vc] = List.map Var [b, c]
              val _ = point_of_tree_term [assume (mem vb trees), assume (mem vc trees)] (sy "code_wrapped" [vb, vc])
              val th = trans (cong image (R.definition u)) (image_is [] (definiens (R.definition u)))
              val (d, d') = (R.definition (right_side th), R.definition (symbol "code_wrapped" [wrap, m]))
              val th = if definiens d = definiens d' then trans th (trans d (sym d')) else raise MKTDS "image_of_letter_itself"
          in (image_lemmas := ("letter", th) :: !image_lemmas; th) end
    and image_lemma f kinds =
      let val key = f ^ String.implode (List.map (fn b => if b then #"n" else #"c") kinds)
      in case List.find (fn (g, _) => g = key) (!image_lemmas) of
          SOME (_, th) => th
        | NONE =>
            let
              (* [WHY] variables for names have their own kind of name, by which image_is knows them *)
              val xs = List.map (fn (i, name_) => V ((if name_ then "name" else "u") ^ Int.toString i)) (numbered kinds)
              val us = List.map Var xs
              val ts = List.map (fn u => assume (mem u trees)) us
              val u = sy f us
              val _ = point_of_tree_term ts u                                       (* makes the symbol point_f *)
              val e = R.definition u
              fun part (u, name_) = if name_ then tree_point (new u) else image u
              val v = symbol f (List.map part (ListPair.zip (us, kinds)))
              val body = trans (cong image e) (image_is ts (definiens e))
              val d = R.definition v
              val th = if definiens d = right_side body then trans body (sym d) else raise MKTDS ("image_lemma: " ^ f)
              val th = List.foldr (fn (x, th) => allInI x trees th) th xs
            in (image_lemmas := (key, th) :: !image_lemmas; th) end end
    (* a closed term of PA is its own image *)
    val closed_term_trees = allInI t E.closed_terms (let val h = assume (mem vt E.closed_terms) in M.code_tree (R.plain_is_code (allInE R.closed_are_plain h)) end)
    fun closed_tree h = allInE closed_term_trees h
    val image_of_closed =
      let fun good u = eq (image u) (tree_point u)
          fun same hs ihs u =                                           (* u from its parts, whose images are known *)
            let val ts = List.map closed_tree hs
                val e = image_is ts u
                val e = List.foldl (fn (ih, e) => let val old = left_side ih fun at w v = if v = old then w else case v of Node (f, xs, vs') => Node (f, xs, List.map (at w) vs') | _ => v
                                                  in move (fn w => eq (image u) (at w (right_side e))) ih e end) e ihs
            in trans e (sym (point_of_tree_term ts u)) end
      in E.closed_term_induction (V "t'", good) (same [] [] A.pa_zero) (fn (h, ih) => same [h] [ih] (A.succ (element h)))
           (fn ((h1, i1), (h2, i2)) => same [h1, h2] [i1, i2] (A.plus (element h1) (element h2)))
           (fn ((h1, i1), (h2, i2)) => same [h1, h2] [i1, i2] (A.times (element h1) (element h2))) end

    (* ---- codes that are their own images ----
       own_image_is: the same for codes without the letter, as |- letter_image(c) = point_of_tree(h, c). [WHY] It makes no symbols of points, of which the
       formula "x is a proof of r" would need hundreds. *)
    fun is_own u = eq (image u) (tree_point u)
    val own_application =
      let val (ha, hb) = (assume (mem va trees), assume (mem vb trees))
          val (no, ea, eb) = (assume (neg (eq va letter_sign)), assume (is_own va), assume (is_own vb))
          val e = impE (allInE (allInE image_of_application ha) hb) no
          val e = trans (trans e (cong (fn w => symbol "code_app" [w, image vb]) ea)) (cong (fn w => symbol "code_app" [tree_point va, w]) eb)
      in allInI a trees (allInI b trees (impIs (List.map concl [no, ea, eb]) (trans e (sym (point_of_tree_term [ha, hb] (code_app va vb)))))) end
    val own_binder =
      let val (hy, ha) = (assume (mem vy trees), assume (mem va trees))
          val (ey, ea) = (assume (eq (new vy) vy), assume (is_own va))
          val e = allInE (allInE image_of_binder hy) ha
          val e = trans (trans e (cong (fn w => symbol "code_bind" [tree_point w, image va]) ey)) (cong (fn w => symbol "code_bind" [tree_point vy, w]) ea)
      in allInI y trees (allInI a trees (impIs (List.map concl [ey, ea]) (trans e (sym (point_of_tree_term [hy, ha] (code_bind vy va)))))) end
    val own_variable =
      let val hy = assume (mem vy trees) val ey = assume (eq (new vy) vy)
      in allInI y trees (impI (concl ey) (trans (trans (allInE image_of_variable hy) (cong (fn w => symbol "code_var" [tree_point w]) ey)) (sym (point_of_tree_term [hy] (variable vy))))) end
    val own_constant = allInI y trees (let val hy = assume (mem vy trees) val u = code_const vy in
          impE (allInE image_of_other (M.tree [hy] u)) (allSetE constant_is_other (set_of hy)) end)
    val own_lemmas = ref [] : (string * thm) list ref
    fun own_name y = if is_literal y then new_other (not_same y p, not_same y q) else assume (eq (new y) y)
    (* owns: |- image v = the point of v, for the parts v that are not opened; hs: |- these are trees *)
    fun own_image_is (hs, owns) u =
      case List.find (fn e => left_side e = image u) owns of
        SOME e => e
      | NONE => (case u of
          Node ("code_var", _, [y]) => impE (allInE own_variable (tree_is hs y)) (own_name y)
        | Node ("code_const", _, [y]) => allInE own_constant (tree_is hs y)
        | Node ("code_bind", _, [y, a]) => impEs (allInE (allInE own_binder (tree_is hs y)) (tree_is hs a)) [own_name y, own_image_is (hs, owns) a]
        | Node ("code_app", _, [a, b]) =>
            impEs (allInE (allInE own_application (tree_is hs a)) (tree_is hs b)) [not_letter hs a, own_image_is (hs, owns) a, own_image_is (hs, owns) b]
        | Node (f, _, us) =>
            let val kinds = List.map (fn v => is_literal v orelse (case v of Var (V x) => String.isPrefix "name" x | _ => false)) us
                val th = List.foldl (fn (v, th) => allInE th (tree_is hs v)) (MKTDSArithmeticLaws.renamed (own_lemma f kinds)) us
            in impEs th (List.map (fn (v, name_) => if name_ then own_name v else own_image_is (hs, owns) v) (ListPair.zip (us, kinds))) end
        | _ => raise MKTDS "own_image_is")
    and own_lemma f kinds =
      let val key = f ^ String.implode (List.map (fn b => if b then #"n" else #"c") kinds)
      in case List.find (fn (g, _) => g = key) (!own_lemmas) of
          SOME (_, th) => th
        | NONE =>
            let
              val xs = List.map (fn (i, name_) => V ((if name_ then "name" else "u") ^ Int.toString i)) (numbered kinds)
              val us = List.map Var xs
              val ts = List.map (fn u => assume (mem u trees)) us
              val given_ = List.map (fn (u, name_) => assume (if name_ then eq (new u) u else is_own u)) (ListPair.zip (us, kinds))
              val u = sy f us
              val e = R.definition u
              val owns = List.mapPartial (fn (h, name_) => if name_ then NONE else SOME h) (ListPair.zip (given_, kinds))
              val th = impIs (List.map concl given_) (move is_own (sym e) (own_image_is (ts, owns) (definiens e)))
              val th = List.foldr (fn (x, th) => allInI x trees th) th xs
            in (own_lemmas := (key, th) :: !own_lemmas; th) end end
  end
end;
