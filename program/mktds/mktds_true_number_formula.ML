(* program/mktds/mktds_true_number_formula.ML: PA is right about true numbers: if it proves of the numeral n that n is a true number, it is one.
   Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_decision_programs.ML.dev.md, "True numbers".

   The formula code_number_is_true is made as the proof predicate is made, for the number x_ itself in place of the number of a judgement. PA decides it
   for each numeral, and it follows from code_truth. *)
use "mktds/mktds_proof_predicate.ML";
use "mktds/mktds_numeral_sentences.ML";
structure MKTDSTrueNumberFormula = MKTDSJudgementFormula (
  struct
    val inputs = [MKTDSCertificates.x_]
    val named_form = MKTDSArithmeticFormulas.Equal (MKTDSArithmeticFormulas.variable MKTDSCertificates.c_, MKTDSArithmeticFormulas.variable MKTDSCertificates.x_)
    val names = {named = "code_names_number", certificate = "code_number_certificate", predicate = "code_number_is_true"}
  end);
structure MKTDSNumbersThemselves =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSPredicateWords MKTDSCertificateLaws
  in
    val hi = number i
    val numbers = [(MKTDSCertificates.x_, hi)]
    val fact = true_number vi
    type parts = unit
    fun with_parts use = use ()
    fun with_judgement _ use = use (hi, L.reflexive [number_closed hi] vi)
    fun judgement_is_true (hc_, no) =
      let val c = element hc_
      in move (fn w => iff (true_number w) fact) (sym (M.same_numeral (hc_, hi) no)) (iffI (impI fact (assume fact)) (impI fact (assume fact))) end
    fun named_out _ _ (named, _) = named
    fun named_in _ _ (_, _, no) = no
  end
end;
structure MKTDSTrueNumberPredicate = MKTDSJudgementPredicate (structure P0 = MKTDSTrueNumberFormula structure K = MKTDSNumbersThemselves);
structure MKTDSTrueNumberDecision =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSTruthSentences MKTDSNumeralSentences
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure F = MKTDSArithmeticFormulas
    structure G = MKTDSDiagonalLemma
    structure K = MKTDSMetalemmaVerifier
    structure O = MKTDSExtensionOrder
    structure Q = MKTDSExtensionCertificates
    structure R = MKTDSExtensionTruth
    structure W = MKTDSArithmeticValues
    open MKTDSExtensionArithmetic MKTDSExtensionTruths MKTDSExtensionRules MKTDSExtensionProofs MKTDSExtensionProvability
    val element = A.element
    fun wrong s = raise MKTDS ("true_number_formula: " ^ s)
    fun right_side th = #2 (F.sides th)
    fun opened_bounded th use =
      let fun go hs th = case concl th of
              Node ("ExIn", _, _) => cut_members (th, fn (hx, th) => go (hx :: hs) (andE2 th))
            | _ => use (List.rev hs) th
      in go [] th end
    fun closed_bounded q hs prove = case (q, hs) of
        (Node (_, [x], [_, p]), h :: hs) => (case put [] (element h) x p of
            Node (_, _, [Node (_, _, [_, s, t]), rest]) => exInI x p h (andI2 (O.most_by [] (s, t)) (closed_bounded rest hs prove)) | _ => wrong "closed_bounded")
      | _ => prove q
    val predicate = MKTDSTrueNumberFormula.predicate
    val x_ = F.x_
    val n = V "n" val vn = Var n
    val hn = point_of vn
  in
    (* ---- in a complete extension ---- isSearchedTrueIn(h, a): what code_number_is_true says of a *)
    val () = define_form ("isSearchedTrueIn", ["h", "a"], right_side (R.reading (R.environment_of [(x_, point_of va)]) predicate))
    fun searched n = sy "isSearchedTrueIn" [vh_, n]
    val () = one_variable_atom ("code_number_is_true", x_, predicate) searched
    val pn = searched vn
    val ys = body_variables pn
    val body = right_side (unfold ys pn)                       (* (all y. certificate y --> least y --> not answer y) --> False *)
    val all_ = (case body of Node (_, _, [p, _]) => p | _ => wrong "body")
    val (y, (cert, least, answer)) = (case all_ of
        Node (_, [y], [_, Node (_, _, [cert, Node (_, _, [least, Node (_, _, [answer, _])])])]) => (y, (cert, least, answer)) | _ => wrong "all")
    fun at m q = put [] m y q
    val found_numbers_are_true =         (* n in points. code_number_is_true holds of n --> n is true *)
      let
        val goal = is_true vn
        val no = assume (neg goal)
        val (hc, hl, ha) = (assume cert, assume least, assume answer)
        val th = opened_bounded hc (fn [hc, ha0, hb] => (fn th =>
              let val [e, ec, own] = parts 3 th
              in opened_bounded ha (fn [hc', ha', hb'] => (fn th =>
                   let
                     val e' = trans (sym e) (andE1 th)
                     val both = impE (at_points pair_is_injective [ha0, point [hb, hc] (R.point_pair (element hb) (element hc)), ha', point [hb', hc'] (R.point_pair (element hb') (element hc'))]) e'
                     val inner = impE (at_points pair_is_injective [hb, hc, hb', hc']) (andE2 both)
                     val m = move (fn w => member_of (element hc') (w, element hb')) (sym (andE1 both)) (andE2 th)
                     val m = move (fn w => member_of (element hc') (element ha0, w)) (sym (andE1 inner)) m
                     val m = move (fn w => member_of w (element ha0, element hb)) (sym (andE2 inner)) m
                   in move is_true ec (true_intro (element hc) (ha0, hb, hc) (andIs [own, at_points O.most_itself [hc], m])) end) | _ => wrong "answer") end) | _ => wrong "certificate")
        val none = allInI y points (impIs [cert, least, answer] (notE no th))
      in all_points [n] (impI pn (raa_not goal (impE (impE (unfold ys pn) (assume pn)) none))) end
    val true_numbers_are_found =         (* n in points. n is true --> code_number_is_true holds of n *)
      let
        val h = assume (is_true vn)
        val every = assume all_
        val env = R.environment_of [(x_, hn)]
        val th = cut_members (allInE Q.correct_sets_exist hn, fn (ha0, th) => cut_members (th, fn (hb0, own) =>
          let
            val y0 = R.point_pair (element ha0) (R.point_pair (element hb0) vn)
            val hy0 = point [ha0, hb0, hn] y0
            val first = closed_bounded (at y0 cert) [hn, ha0, hb0] (fn _ => andIs [refl y0, refl vn, own])
          in with_least env (F.y_, MKTDSTrueNumberFormula.certificate F.y_) (bot ()) (hy0, renamed_to (R.says env F.y_ (MKTDSTrueNumberFormula.certificate F.y_) hy0) first)
               (fn (hm, cm, minimal) =>
               let
                 val m = element hm
                 val cm = renamed_to (at m cert) cm
                 val none_less =
                   let val [z1, z2] = [fresh (), fresh ()]
                       val (h1, h2) = (point_of (Var z1), point_of (Var z2))
                       val e = assume (eq (sum (Var z1) (next (Var z2))) m)
                       val less_ = most_intro (next (Var z1), m) h2 (trans (ring [h1, h2] (sum (next (Var z1)) (Var z2)) (sum (Var z1) (next (Var z2)))) e)
                       val no = impE (allInE minimal h1) less_
                       val said = (case concl no of Node (_, _, [p]) => assume p | _ => wrong "said")
                       val th = allInI z1 points (allInI z2 points (impI (concl e) (impI (concl said) (notE no said))))
                   in renamed_to (at m least) th end
                 val answer_ = opened_bounded cm (fn [hc, ha, hb] => (fn th =>
                   let val [e, ec, own] = parts 3 th
                       val (a, b, c) = (element ha, element hb, element hc)
                       val inside = impE (iffE2 (impEs (at_points members_are_true [ha, hb, hc, hc]) [own, at_points O.most_itself [hc]])) (move is_true (sym ec) h)
                       val y = R.point_pair a (R.point_pair b c)
                   in move (fn w => at w answer) (sym e) (closed_bounded (at y answer) [hc, ha, hb] (fn _ => andI2 (refl y) inside)) end) | _ => wrong "answer")
               in impEs (allInE every hm) [cm, none_less, answer_] end) end))
      in all_points [n] (impI (concl h) (impE (fold ys pn) (impI all_ th))) end

    (* ---- in PA ---- *)
    val [xw] = List.map A.variable (MKTDSNumeralPrograms.first_names 1)
    (* PA proves for each numeral n: if n is a true number, the instance of code_number_is_true at n; and if n is none, not this instance *)
    fun in_arithmetic answer sign prove = by_values 1 (oimp (answer xw) (A.forall x_ (oimp (A.equal (A.variable x_) xw) (sign predicate)))) prove
    val found_in_arithmetic = in_arithmetic MKTDSTruthSentences.is_true (fn p => p)
          (fn ([hw], [h]) => (fn q => renamed_to q (impE (at_points true_numbers_are_found [hw]) h)) | _ => wrong "found")
    val not_found_in_arithmetic = in_arithmetic MKTDSTruthSentences.is_untrue oneg
          (fn ([hw], [no]) => (fn q => let val p = searched (element hw)
                in renamed_to q (notI p (notE no (impE (at_points found_numbers_are_true [hw]) (assume p)))) end) | _ => wrong "not_found")
    (* For a numeral m, h: |- PA proves "m is a true number", or that it is none. PA decides the instance e at m, by the fact m in true_numbers, so PA
       would be inconsistent if the fact were another. against: the fact that is assumed; use: which half of the decision has it as its premise *)
    val m = V "m" val vm = Var m
    val fact = mem vm MKTDSTrueNumbers.true_numbers
    fun contradiction (sentence_, sign) answer against use =
      let
        val hm = assume (mem vm A.numerals)
        val h = assume (E.shows (answer vm))
        val cn = E.closed_numeral hm
        val all_ = shown_instance sentence_ [cn] [h]
        val [r_code, s_code, q_code] = [MKTDSTrueNumberFormula.r_code, MKTDSTrueNumberFormula.s_code, MKTDSTrueNumberFormula.q_code]
        val predicate_code = G.named_as (unfold [] predicate) (fn w => mem w K.codes) (MKTDSArithmeticSearch.code [r_code, s_code, q_code] (definiens (unfold [] predicate)))
        val both = G.put_closed x_ cn predicate_code (fn he =>
          let
            val e = (case concl he of Node (_, _, [e, _, _, _]) => e | _ => wrong "instance")
            val sets = [is_set [] predicate, hd (parts 3 (open_def he)), A.member_set hm]
            val (e', i) = (V "e'", V "i")
            val h_sub = assume (A.substitution (Var e') predicate x_ (Var i))
            val h_i = assume (mem (Var i) A.numerals)
            val se = hd (parts 3 (open_def h_sub))
            val general = E.given [se, is_set [] predicate, A.member_set h_i] (
              let val c = W.closes_more [is_set [] predicate, se, A.member_set h_i] (W.closes_nothing (is_set [] predicate), F.name_of x_, h_i, h_sub)
              in impE (impI (concl c) MKTDSTrueNumberPredicate.instance_is_decided) c end)
            val decided = impE (allE e (allInE (allInI i A.numerals (allI e' (impI (concl h_sub) general))) hm)) he
            val decided = impE (use decided) (assume against)
            (* what all_ says at m. [WHY] the sign "not" is opened, since put_with does not know it *)
            fun opened_sign p = if sign p = p then p else oimp p code_bot
            val first =
              let val p = fresh () val h = assume (A.substitution e (Var p) x_ vm)
                  val th = MKTDSProvability.put_with [E.not_free_in (is_set [] x_) cn] [h] (assume (set (Var p)) :: sets)
                             (oimp (A.equal vm vm) (opened_sign e), oimp (A.equal (A.variable x_) vm) (opened_sign (Var p)), x_, vm)
                  val th = up_to ["code_neg"] (A.substitution (oimp (A.equal vm vm) (sign e)) (oimp (A.equal (A.variable x_) vm) (sign (Var p))) x_ vm) th
              in impE (at_with [is_set [] predicate] [predicate] (allSetI p (impI (concl h) th))) he end
            val instance_ = Known (MKTDSArithmeticBounds.instance_of (F.name_of x_) (E.term_of cn) first)
            val at_m = A.in_pa sets (sign e) (App (App (instance_, Known all_), Known (MKTDSArithmeticLaws.reflexive [cn] vm)))
          in A.in_pa sets code_bot (if sign e = e then App (Known decided, Known at_m) else App (Known at_m, Known decided)) end)
      in (concl h, notE (open_def_with [] MKTDSArithmeticModel.arithmetic_is_consistent) both) end
    fun for_numerals th = List.foldl (fn (_, th) => allInE th (E.closed_numeral E.zero_numeral)) (MKTDSOpenProvability.for_closed R.closed_variables (allInI m A.numerals th)) R.closed_variables
    val numbers_proved_true_are_true =       (* n in numerals. if PA proves "n is a true number", it is one *)
      let val (h, th) = contradiction (found_in_arithmetic, fn p => p) MKTDSTruthSentences.is_true (neg fact) andE2
      in for_numerals (impI h (raa_not fact th)) end
    val numbers_proved_untrue_are_untrue =   (* n in numerals. if PA proves "n is no true number", it is none *)
      let val (h, th) = contradiction (not_found_in_arithmetic, oneg) MKTDSTruthSentences.is_untrue fact andE1
      in for_numerals (impI h (notI fact th)) end
  end
end;
