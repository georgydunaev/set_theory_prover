(* program/mktds/mktds_letter_inner_formulas.ML: formulas for the letter as a complete extension sees them, where the names are points too: the first
   truth formula is one, and from x the next truth formula is one. Untrusted: every theorem is a value of MKTDSPedestal.thm.
   Choices: mktds_invariant_statements.ML.dev.md.

   [WHY] Induction inside PA can only speak of all points y, and not of the points of trees. So "no name but n_ is free in x" is said here for points. *)
use "mktds/mktds_arithmetic_bounds.ML";
use "mktds/mktds_arithmetic_numbers.ML";
use "mktds/mktds_fresh_names.ML";
use "mktds/mktds_extension_arithmetic.ML";
use "mktds/mktds_extension_truths.ML";
use "mktds/mktds_extension_rules.ML";
use "mktds/mktds_extension_inversion.ML";
use "mktds/mktds_extension_proofs.ML";
use "mktds/mktds_extension_trees.ML";
use "mktds/mktds_truth_definitions.ML";
use "mktds/mktds_invariant_statements.ML";
use "mktds/mktds_letter_images.ML";
use "mktds/mktds_letter_absence.ML";
use "mktds/mktds_letter_proofs.ML";
use "mktds/mktds_letter_statements.ML";
use "mktds/mktds_letter_formulas.ML";
structure MKTDSLetterInnerFormulas =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure F = MKTDSArithmeticFormulas
    structure Fr = MKTDSFreshNames
    structure K = MKTDSArithmeticBounds
    structure M = MKTDSArithmeticNumbers
    structure R = MKTDSExtensionTruth
    open MKTDSExtensionArithmetic MKTDSExtensionTruths MKTDSExtensionRules MKTDSExtensionInversion MKTDSExtensionProofs MKTDSExtensionTrees MKTDSTruthDefinitions
         MKTDSInvariantStatements MKTDSLetterImages MKTDSLetterAbsence MKTDSLetterProofs MKTDSLetterStatements MKTDSLetterFormulas
    val x = element hm
    val (y', h', m') = (V "y'", V "h", V "m'")
    val vy' = Var y'
    val hy = point_of vy'
    val shown = Fr.given_consistency
  in
    (* ---- a tree of h is the point of the tree u, or h knows that it differs from it ---- *)
    val same_or_different =
      let
        val h = assume (tree vy')
        fun either w v = disj (eq w v) (is_apart w v)
        fun good u = all_in y' points (imp (concl h) (either vy' (tree_point u)))
        fun kind v = case v of Node ("point_zero", _, _) => "zero" | Node ("point_pair", _, _) => "pair" | _ => "one"
        fun prove ts on_pairs u =
          let
            val e = point_of_tree_term ts u
            val v = right_side e
            val points_ = List.map tree_point_in ts
            fun at_ (f : reached) =
              let
                val e' = equation_of (#equations f) vy'
                val w = right_side e'
                val facts = List.map #2 (#premises f) @ List.map tree_true ts
                val hs = #points f @ points_
                val th = if kind w = "pair" andalso kind v = "pair" then on_pairs hs facts (w, v)
                         else if kind w = kind v then orI1 (is_apart w v) (refl w)
                         else orI2 (eq w v) (use_rule ("different_" ^ kind w ^ "_" ^ kind v) hs facts (is_apart w v))
              in move (fn w => either w (tree_point u)) (sym e') (move (either w) (sym e) th) end
          in allInI y' points (impI (concl h) (by_rules [hy] (either vy' (tree_point u)) h at_)) end
        fun impossible _ _ _ = raise MKTDS "same_or_different"
        fun part i u = case u of Node (_, _, us) => List.nth (us, i) | _ => raise MKTDS "same_or_different"
        fun pairs [(ha, SOME ia), (hb, SOME ib)] = prove [ha, hb] (fn hs => fn facts => fn (w, v) =>
              let
                fun known_ ih i = impE (allInE ih (point hs (part i w))) (valOf (known facts (tree (part i w))))
                fun apart_ name d = orI2 (eq w v) (use_rule name hs (d :: facts) (is_apart w v))
                fun cases th f g = case concl th of Node (_, _, [p, q]) => orE2 th (impI_ p f) (impI_ q g) | _ => raise MKTDS "same_or_different"
                and impI_ p f = f (assume p)
              in cases (known_ ia 1)
                   (fn e1 => cases (known_ ib 2)
                     (fn e2 => orI1 (is_apart w v) (trans (cong (fn u => symbol "pair" [u, part 2 w]) e1) (cong (fn u => symbol "pair" [part 1 v, u]) e2)))
                     (apart_ "different_second"))
                   (apart_ "different_first") end) (pair (element ha) (element hb))
          | pairs _ = raise MKTDS "same_or_different"
      in K.least_induction ("isTreeClosed", M.trees) good [fn _ => prove [] impossible zero, fn _ => prove [] impossible M.sign_one, pairs] end

    (* ---- formulas for the letter, said for points ---- *)
    val n_point = tree_point F.n_
    val () = define_form ("isInnerLetterFormula", ["h", "m'"], conjs [mem (Var m') points, tree (Var m'),
          all_in y' points (imps [tree vy', is_apart vy' n_point] (absent vy' (Var m')))])
    fun inner_formula u = sy "isInnerLetterFormula" [Var h', u]
    val h_inner = assume (inner_formula x)
    val [x_point, x_tree, x_absent] = parts 3 (open_def h_inner)
    val (ty, no) = (assume (tree vy'), assume (is_apart vy' n_point))
    fun close_inner u (hu, tu) th = close_def_with [y'] (inner_formula u) (andIs [hu, tu, allInI y' points (impIs [concl ty, concl no] th)])

    (* it is a formula for the letter also in the sense in which names are trees *)
    val inner_are_letter_formulas =
      let val hy = assume (mem vy A.names) val no = assume (neg (eq vy F.n_)) val t = M.name_tree hy
          val th = impEs (allInE x_absent (tree_point_in t)) [tree_true t, differ_true (t, M.name_tree (F.name_of F.n_)) no]
      in close_def_with [y] (letter_formula x) (andIs [x_point, x_tree, allInI y A.names (impI (concl no) th)]) end

    (* |- y' is absent from u, from facts for the parts that are not opened; that y' differs from the names in u stays as a hypothesis.
       [WHY] One lemma for each symbol: opened, the first truth formula names its parts too often. An argument that is a name gets the premise that y'
       differs from it. *)
    val name_points = List.map (fn v => (v, right_side (point_of_tree_term [] v))) F.all_names
    fun is_name u = List.exists (fn (_, v) => v = u) name_points
    val absence_lemmas = ref [] : (string * thm) list ref
    fun absent_from hs facts u = case known facts (absent vy' u) of
        SOME th => th
      | NONE =>
          let
            val goal = absent vy' u
            fun by_rule name more = use_rule name (hy :: hs) (more @ ty :: facts) goal
            fun differs v = case known facts (is_apart vy' v) of SOME th => th | NONE => assume (is_apart vy' v)
            fun is_name_here v = is_name v orelse isSome (known facts (is_apart vy' v))
          in case u of
              Node ("point_code_app", _, [_, a, b]) => by_rule "absent_application" [absent_from hs facts a, absent_from hs facts b]
            | Node ("point_code_const", _, _) => by_rule "absent_constant" []
            | Node ("point_code_var", _, [_, v]) => by_rule "absent_variable" [differs v]
            | Node ("point_code_bind", _, [_, _, a]) => by_rule "absent_binder" [absent_from hs facts a]
            | Node (f, _, _ :: us) =>
                let val kinds = List.map is_name_here us
                in by_theorem (absence_lemma f kinds) [] (hy :: hs)
                     (ty :: List.map (fn (v, name_) => if name_ then differs v else absent_from hs facts v) (ListPair.zip (us, kinds)) @ facts) goal end
            | _ => raise MKTDS "absent_from" end
    and absence_lemma f kinds =
      let val key = f ^ String.implode (List.map (fn b => if b then #"n" else #"c") kinds)
      in case List.find (fn (g, _) => g = key) (!absence_lemmas) of
          SOME (_, th) => th
        | NONE =>
            let
              val vs = List.take (leaves, length kinds)
              val us = List.map Var vs
              val u = Node (f, [], Var h' :: us)
              val given_ = List.map (assume o tree) us @ List.map (fn (v, name_) => assume (if name_ then is_apart vy' v else absent vy' v)) (ListPair.zip (us, kinds))
              val e = R.definition u
              val th = absent_from (List.map (point_of o Var) vs) given_ (definiens e)
              val th = all_points vs (impIs (List.map concl given_) (move (absent vy') (sym e) th))
            in (absence_lemmas := (key, th) :: !absence_lemmas; th) end end

    (* |- u is such a formula, for u built with the names of the formulas and w (hw: |- w in names, |- not w = n_), from |- u is a formula for the letter.
       [WHY] y is the point of one of these names, where u is known, or it differs from all of them. *)
    fun is_inner more hs facts u h =
      let
        val [u_point, u_tree, u_absent] = parts 3 (open_def h)
        val others = List.map (fn v => (F.name_of v, F.apart v F.n_)) (List.filter (fn v => v <> F.n_) F.all_names)
        fun as_symbols v = move (is_apart vy') (point_of_tree_term [] v)
        fun go [] known_ = List.foldl (fn (k, th) => cut k th) (absent_from hs (known_ @ facts) u) known_
          | go ((hv, apart_) :: names_) known_ =
              let val v = element hv
                  val th = impE (allInE (allInE same_or_different (M.name_tree hv)) hy) ty
                  val (e, d) = (assume (eq vy' (tree_point v)), assume (is_apart vy' (tree_point v)))
                  val as_point = if List.exists (fn (h, _) => element h = v) more then [d] else []
                  val as_literal = if member v F.all_names then [as_symbols v d] else []
              in orE2 th (move (fn w => absent w u) (sym e) (impE (allInE u_absent hv) apart_)) (go names_ (as_point @ as_literal @ known_)) end
      in close_inner u (u_point, u_tree) (go (more @ others) [as_symbols F.n_ no]) end
    fun for_h th = allI h' (impI (concl h_complete) (shown th))
    val first_truth_is_inner =
      let val e = point_of_tree_term [] (truth_from code_bot)
          val th = impE (allE (Var h') first_truth_is_letter_formula) h_complete
      in for_h (move inner_formula (sym e) (is_inner [] [] [] (right_side e) (move letter_formula e th))) end
    fun next_is_inner (hw, apart_) next =
      let val wrap = tree_point (element hw)
          val u = symbol "truth_from" [symbol "code_wrapped" [wrap, x]]
          val tw = M.name_tree hw
          val th = impEs (alls [Var h', x] next) [h_complete, inner_are_letter_formulas]
          val x_absent_y = impEs (allInE x_absent hy) [ty, no]
          val th = is_inner [(hw, apart_)] [x_point, tree_point_in tw] [x_absent_y, x_tree, tree_true tw] u th
      in allI h' (allI m' (allE (Var m') (allI (V "x0") (impIs [concl h_complete, concl h_inner] (shown th))))) end
    val inner_in_turn_name = next_is_inner (F.name_of turn_name, F.apart turn_name F.n_) in_turn_name
    val inner_at_each_parameter =
      let val hq' = assume (mem (Var (V "q")) Fr.parameters)
          val apart_ = valOf (List.find (fn h => concl h = neg (eq (element hq') F.n_)) (apart_from hq'))
      in allInI (V "q") Fr.parameters (next_is_inner (allInE Fr.parameters_are_names hq', apart_) (allInE at_each_parameter hq')) end
    val inner_are_letter_formulas = allI h' (allI m' (allE (Var m') (allI (V "x0") (impIs [concl h_complete, concl h_inner] (shown inner_are_letter_formulas)))))
    val same_or_different = for_h same_or_different
  end
end;
