(* program/mktds/mktds_numeral_sentences.ML: theorems of PA about the numbers of numerals and the sizes of pairs, and the way to use such theorems for given
   numerals. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_decision_programs.ML.dev.md. *)
use "mktds/mktds_open_provability.ML";
use "mktds/mktds_function_programs.ML";
use "mktds/mktds_truth_sentences.ML";
use "mktds/mktds_closed_instances.ML";
structure MKTDSNumeralSentences =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSNumeralPrograms MKTDSTruthSentences MKTDSFunctionPrograms MKTDSProofContexts
         MKTDSClosedInstances
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure F = MKTDSArithmeticFormulas
    structure N = MKTDSExtensionNumerals
    structure O = MKTDSExtensionOrder
    structure P = MKTDSExtensionPoints
    structure R = MKTDSExtensionTruth
    structure X = MKTDSExtensionArithmetic
    open MKTDSExtensionArithmetic MKTDSExtensionRules MKTDSExtensionProofs MKTDSExtensionTrees MKTDSExtensionReflection MKTDSExtensionProvability MKTDSExtensionOpenFormulas MKTDSOpenProvability
    val (element, member_set, succ, zero_, v) = (A.element, A.member_set, A.succ, A.pa_zero, A.variable)
    fun wrong _ = raise MKTDS "numeral_sentences"
  in
    (* ---- the formulas; their variables are only in equations ---- *)
    fun at_names xs ns c = List.foldr (fn ((x, n), c) => A.forall x (oimp (A.equal (v x) n) c)) c (ListPair.zip (xs, ns))
    val (v0, v1) = (F.v0, F.v1)
    fun numeral_is q n = at_names [v0, v1] [q, n] (N.code_numeral (v v0) (v v1))                      (* q is the number of the numeral of n *)

    (* ---- what "for all x, if x = n, then c" says, at n itself ---- *)
    fun intro_at q prove = case q of
        Node ("AllIn", [x], [_, Node ("Imp", _, [Node (s, _, [Var y, n]), p])]) =>
          if s = "Eq" andalso x = y then
            let val z = fresh () val e = assume (eq (Var z) n)
            in renamed_to q (allInI z points (impI (concl e) (move (fn w => put [] w x p) (sym e) (intro_at (put [] n x p) prove)))) end
          else prove q
      | _ => prove q
    fun elim_at hs h = case concl h of
        Node ("AllIn", [x], [_, Node ("Imp", _, [Node (s, _, [Var y, n]), _])]) =>
          if s = "Eq" andalso x = y then elim_at hs (impE (allInE h (point hs n)) (refl n)) else h
      | _ => h
    fun by_values n c prove = sentence n c (fn (hs, eqs) => fn q => intro_at q (fn q => prove (hs, List.map (elim_at (hs @ List.map point_theorem R.closed_variables)) eqs) q))
    val [xw, xt, xu, xy, xx] = List.map v (first_names 5)

    (* ---- the number of a numeral ---- *)
    val first_numeral = by_values 2 (oimp (value_is [xt] N.zero_numeral xw) (numeral_is xw zero_)) (fn (hs, [e]) => (fn q =>
          renamed_to q (move (fn w => N.numeral w X.zero_) e N.zero_is_numeral)) | _ => wrong)
    val next_numeral_ = N.next_numeral (v v0)
    val next_number = by_values 3 (oimp (numeral_is xw xt) (oimp (value_is [xw] next_numeral_ xu) (numeral_is xu (succ xt)))) (fn (hs as [hq, hn, _], [k, e]) => (fn q =>
          renamed_to q (move (fn w => N.numeral w (X.next (element hn))) e (impE (at_points N.next_is_numeral [hq, hn]) k))) | _ => wrong)

    (* ---- the bound ---- *)
    val pair_term = F.pa_pair (v v0) (v v1)
    val pair_is_bounded = by_values 5 (oimp (code_most xw xt) (oimp (code_most xu xy) (oimp (value_is [xt, xy] pair_term xx) (code_most (F.pa_pair xw xu) xx))))
          (fn (hs as [hw, ht, hu, hy, _], [h1, h2, e]) => (fn q =>
             renamed_to q (move (fn z => at_most (R.point_pair (element hw) (element hu)) z) e (impEs (at_points O.both_grow [hw, hu, ht, hy]) [h1, h2]))) | _ => wrong)

    val numeral_of_number =          (* for a numeral n: its quotation is the number of the numeral of n *)
      let fun goal n = N.numeral (tree_point n) (P.point n)
          val m = V "m" val tree_ = fn h => allInE MKTDSTreePrograms.numerals_are_trees h
      in E.numeral_induction (m, goal)
           (move (fn w => N.numeral w (P.point zero_)) (sym (point_of_tree_term [] zero_)) (move (fn w => N.numeral (symbol "pa_zero" []) w) (sym (P.point_value [] [] zero_)) N.zero_is_numeral))
           (fn (hm, ih) => let val n = element hm val hs = [tree_point_in (tree_ hm), point_theorem (E.closed_numeral hm)]
              in move (fn w => N.numeral w (P.point (succ n))) (sym (point_of_tree_term [tree_ hm] (succ n)))
                   (move (fn w => N.numeral (symbol "pa_succ" [tree_point n]) w) (sym (allInE P.point_of_succ (allInE E.closed_terms_are_terms (E.closed_numeral hm)))) (impE (at_points N.next_is_numeral hs) ih)) end) end

    (* ---- instances of theorems of PA, as theorems ----
       th: |- PA proves "for all y1 ... yn, if p1, ..., then c"; hs: |- the terms for the yi are closed; given_: |- PA proves p1, ... for these terms *)
    fun in_pa_known sets q parts_ = A.in_pa sets q (List.foldl (fn (h, t) => App (t, Known h)) (Known (hd parts_)) (tl parts_))
    val closed_sets = List.map member_set R.closed_variables
    fun conclusion_of h = case concl h of Node (_, _, [_, c]) => c | _ => wrong ()
    fun shown_instance (_, th) hs given_ =
      let
        val sets = List.map member_set hs @ closed_sets
        fun modus h1 h2 = case conclusion_of h1 of Node ("code_imp", _, [_, b]) => in_pa_known sets b [h1, h2] | _ => wrong ()
        fun shown_ (Ax h) = impE (at_with [is_set sets (case concl h of Node (_, _, [q, _]) => q | _ => wrong ())] [A.pa, case concl h of Node (_, _, [q, _]) => q | _ => wrong ()] proves_axiom) h
          | shown_ (Mp (s, t)) = modus (shown_ s) (shown_ t)
          | shown_ (Th (_, _, h)) = h
          | shown_ _ = wrong ()
        val h = shown_ (closed_instance [] (Th (th, th, th), conclusion_of th) hs)
      in List.foldl (fn (g, h) => modus h g) h given_ end
  end
end;
