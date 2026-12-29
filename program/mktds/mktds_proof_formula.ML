(* program/mktds/mktds_proof_formula.ML: the formula "x is the number of a proof and of its last formula".
   Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_selector_proofs.ML.dev.md.

   A certificate for x is a number y of a triple (a, b, c), where c is the number of the judgement "u proves a'" for the pair (u, a') with the
   number x, and the set that a and b name has each number n up to c exactly if a rule gives n from smaller members. The formula says that the
   least certificate for x has c in its set.

   The functor MKTDSJudgementFormula makes such a formula for each kind of judgement, from a formula that says that c_ is the number of the
   judgement about the numbers that the variables inputs have. *)
use "mktds/mktds_true_numbers.ML";
signature MKTDS_JUDGEMENT =
sig
  val inputs : MKTDSLanguage.expr list                                   (* the names of the free variables of the formula *)
  val named_form : MKTDSArithmeticFormulas.form
  val names : {named : string, certificate : string, predicate : string}      (* of the symbols for the formulas *)
end;
structure MKTDSCertificates =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSJudgements
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure N = MKTDSArithmeticSets
    structure F = MKTDSArithmeticFormulas
    structure T = MKTDSArithmeticTruth
    structure W = MKTDSArithmeticValues
    structure C = MKTDSTreeCodes
    structure G = MKTDSRuleFormulas
    structure D = MKTDSTrueNumbers
    structure Q = MKTDSArithmeticSearch
    structure V' = MKTDSMetalemmaVerifier
    val (numerals, variable) = (A.numerals, A.variable)
    fun not_free x c = sy "NotFreeIn" [x, c]
    fun holds c s = sy "holds" [c, s]
    val vp = Var (V "p")
  in
    val (x_, y_, z_, u_, n_, a_, b_, c_, q_) = (F.x_, F.y_, F.z_, F.u_, F.n_, F.a_, F.b_, F.c_, F.q_)
    val (f_, g_) = (F.v0, F.v1)
    val code_step = D.code_step

    (* ---- code_step is a code, and x_, y_, z_ and u_ are not free in it ---- *)
    fun atoms form = case form of
        F.Known (c, _, _, _) => [c] | F.Equal _ => [] | F.Not p => atoms p
      | F.And (p, q) => atoms p @ atoms q | F.Or (p, q) => atoms p @ atoms q | F.All (_, _, p) => atoms p | F.Some (_, _, p) => atoms p
    fun rule_form r = G.rule_form G.env_numbers r
    fun of_step p f =        (* |- p(code_step), from |- p(the code of the rule r), and how it goes on to "or" *)
      let fun go [r] = f r | go (r :: rs) = or_ (r, rs) (f r, go rs) | go [] = raise MKTDS "of_step"
          and or_ (r, rs) (h1, h2) = #1 p (G.rule_code r, D.any rs) (h1, h2)
      in up_to D.step_symbols (#2 p code_step) (go rules) end
    fun rule_fact p r th = up_to (G.rule_symbol r :: G.short_symbols) (p (G.rule_code r)) th
    val step_code =
      let fun p u = mem u V'.codes
      in of_step (fn _ => fn (h1, h2) => allInE (allInE (F.in_codes "code_or") h1) h2, p) (fn r => rule_fact p r (F.form_code [] (rule_form r))) end
    val (w_, t_) = (F.w_, F.t_)
    val absent_names = [x_, y_, z_, u_, w_, t_]
    val checked_absences =         (* for these names x: with |- NotFreeIn(x, p), |- NotFreeIn(x, code_checked(p)) *)
      List.map (fn x =>
        let val (sp, no) = (assume (set vp), assume (not_free x vp))
            val th = F.form_absent [sp] [no] x (G.checked_form vp)
        in (x, allSetI (V "p") (impI (concl no) (up_to ["code_checked"] (not_free x (G.code_checked vp)) th))) end) [x_, y_, u_, w_, t_]
    val step_absences =
      List.map (fn x =>
        let
          fun atom c = case c of
              Node (_, _, [p]) => impE (at_with [is_set [] p] [p] (#2 (valOf (List.find (fn (y, _) => y = x) checked_absences)))) (F.absent_of [] [] x p)
            | _ => raise MKTDS "step_absences"
          fun absent r = let val form = rule_form r val hs = if x = z_ then [] else List.map atom (atoms form) in F.form_absent [] hs x form end
        in (x, of_step (fn (p, q) => fn (h1, h2) => impEs (at_with (List.map (is_set []) [x, p, q]) [x, p, q] (#2 (F.lemma "code_or"))) [h1, h2], not_free x)
                 (fn r => rule_fact (not_free x) r (absent r))) end) absent_names
    fun step_absent x = #2 (valOf (List.find (fn (y, _) => y = x) step_absences))

    (* ---- the formulas ---- *)
    (* code_step in an environment with numerals for n_, a_ and b_ *)
    fun environment_for_step (env : F.environment) numbers =
      let val nums = List.map A.element numbers val s = #s env
      in close_def_with [] (sy "isRuleEnvironment" (s :: nums)) (andIs (List.map (F.place env) F.places @ [G.checking_environment env numbers])) end
    val step = F.Known (code_step, step_code, step_absent z_, fn env =>
      let
        val numbers = List.map (fn x => assume (mem (A.element (#2 (F.value_of env (variable x)))) numerals)) [n_, a_, b_]
        val u = holds code_step (#s env)
        val d = impE (at_with [] (#s env :: List.map A.element numbers) D.step_is_decided) (environment_for_step env numbers)
      in andI2 d (iffI (impI u (assume u)) (impI u (assume u))) end)
    fun member_form x = F.Some (q_, a_, F.Equal (A.times (N.member_modulus (variable x) (variable b_)) (variable q_), variable a_))
    val correct_form = F.All (n_, c_, F.And (F.Or (F.Not step, member_form n_), F.Or (F.Not (member_form n_), step)))
    (* y is the variable of the triple: y_, or u_ in the copy that code_least needs *)
    fun triple y p = F.Some (c_, y, F.Some (a_, y, F.Some (b_, y,
          F.And (F.Equal (variable y, F.pa_pair (variable a_) (F.pa_pair (variable b_) (variable c_))), p))))
    val answer_form = triple y_ (member_form c_)
    val () = List.app define_term
      [("code_some_triple", ["y", "p"], F.code (triple vy (F.Known (vp, step_code, step_code, fn _ => step_code)))),
       ("code_in_set", ["y"], F.code (member_form vy)),
       ("code_is_correct", [], sy F.bounded_all [n_, z_, variable c_, sy "code_and"
          [sy "code_or" [oneg code_step, sy "code_in_set" [n_]], sy "code_or" [oneg (sy "code_in_set" [n_]), code_step]]]),
       ("code_answer", [], sy "code_some_triple" [y_, sy "code_in_set" [c_]])]
    val shared_symbols = ["code_answer", "code_some_triple", "code_is_correct", "code_in_set"]
    val answer = sy "code_answer" []
    val () = constructors := !constructors @ shared_symbols
    fun set_as def th = let val z = fresh () in impE (replace z (set (Var z)) (sym def)) th end
  end
end;

functor MKTDSJudgementFormula (K : MKTDS_JUDGEMENT) =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes
    structure F = MKTDSArithmeticFormulas
    structure V' = MKTDSMetalemmaVerifier
    fun not_free x c = sy "NotFreeIn" [x, c]
  in
    open MKTDSCertificates
    val (inputs, names) = (K.inputs, K.names)
    fun certificate_form y = triple y (F.And (K.named_form, correct_form))
    val () = List.app define_term
      [(#named names, [], F.code K.named_form),
       (#certificate names, ["y"], sy "code_some_triple" [vy, sy "code_and" [sy (#named names) [], sy "code_is_correct" []]])]
    val certificate_symbols = [#certificate names, #named names]
    val () = constructors := !constructors @ certificate_symbols
    fun certificate y = sy (#certificate names) [y]
    fun folded p q th = up_to (certificate_symbols @ shared_symbols) (p q) th        (* |- p(q), from p of the code without these symbols *)
    val parts_of = [(certificate y_, certificate_form y_), (certificate u_, certificate_form u_), (answer, answer_form)]
    val [r_code, s_code, q_code] = List.map (fn (c, form) => folded (fn u => mem u V'.codes) c (F.form_code [] form)) parts_of
    fun absent x (c, form) = folded (not_free x) c (F.form_absent [] [step_absent x] x form)
    (* the formula, with the variables inputs *)
    val least_certificate = sy "code_least" [y_, z_, u_, certificate y_, certificate u_, answer]
    val () = define_term (#predicate names, [], least_certificate)
    val () = constructors := !constructors @ [#predicate names]
    val predicate = sy (#predicate names) []
    (* [WHY] code_least has six arguments, too many for the lemmas of is_set *)
    fun least_is_set sets t = let val def = unfold (body_variables t) t in set_as def (is_set sets (definiens def)) end
    val () = set_lemmas := (#predicate names, set_as (unfold [] predicate) (least_is_set [] least_certificate)) :: !set_lemmas
  end
end;

(* the formula for proofs: x_ has the number of the pair of a proof and its formula *)
structure MKTDSProofFormula = MKTDSJudgementFormula (
  local
    open MKTDSProofCodes MKTDSCertificates
    structure F = MKTDSArithmeticFormulas
  in
    val inputs = [x_]
    val named_form = F.Some (f_, x_, F.Some (g_, x_, F.And (F.Equal (F.variable x_, F.pa_pair (F.variable f_) (F.variable g_)),
          F.Equal (F.variable c_, MKTDSTreeCodes.tree_code (fn MKTDSLanguage.Var x => if x = a then F.variable f_ else F.variable g_ | _ => raise MKTDSLanguage.MKTDS "named_form") (MKTDSJudgements.says ("says_proof", [va, vb]))))))
    val names = {named = "code_names_judgement", certificate = "code_certificate", predicate = "code_proof_predicate"}
  end);

(* the formula for the diagonal: the variable w has the number of a pair (e, q) and x_ that of c, where e is c with its quotation q put for the
   variable with the empty name. Two copies, with other names for the variable w: code_least needs both *)
functor MKTDSDiagonalInput (val w : MKTDSLanguage.expr val suffix : string) : MKTDS_JUDGEMENT =
struct
  local
    open MKTDSProofCodes MKTDSCertificates
    structure F = MKTDSArithmeticFormulas
  in
    val inputs = [w, x_]
    val named_form = F.Equal (F.variable c_, MKTDSTreeCodes.tree_code (fn u => if u = va then F.variable w else F.variable x_) (MKTDSJudgements.says ("says_diagonal", [va, vb])))
    val names = {named = "code_names_diagonal" ^ suffix, certificate = "code_diagonal_certificate" ^ suffix, predicate = "code_diagonal" ^ suffix}
  end
end;
structure MKTDSDiagonalFormula = MKTDSJudgementFormula (MKTDSDiagonalInput (val w = MKTDSCertificates.w_ val suffix = ""));
structure MKTDSDiagonalCopy = MKTDSJudgementFormula (MKTDSDiagonalInput (val w = MKTDSCertificates.t_ val suffix = "_copy"));
