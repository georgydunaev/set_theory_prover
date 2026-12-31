(* program/mktds/mktds_variable_lists.ML: terms that list the values of the free variables of a formula. Untrusted: every theorem is a value of
   MKTDSPedestal.thm. Choices: mktds_formula_levels.ML.dev.md.

   A list is 0, or the pair of (the quotation of a name y, the variable y) and a list; y is not n_, the variable of the truth formulas. The term has the
   variables of the names in it. For values of these variables, its value is a list that gives them (mktds_evaluation_truth.ML). *)
use "mktds/mktds_sigma_truth.ML";
structure MKTDSVariableLists =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure F = MKTDSArithmeticFormulas
    structure Fr = MKTDSFreshNames
    structure K = MKTDSArithmeticBounds
    structure L = MKTDSFormulaLevels
    structure M = MKTDSArithmeticNumbers
    structure Model = MKTDSArithmeticModel
    structure P = MKTDSExtensionPoints
    structure Pr = MKTDSProvability
    structure R = MKTDSExtensionTruth
    structure V' = MKTDSMetalemmaVerifier
    open MKTDSExtensionArithmetic MKTDSExtensionRules MKTDSExtensionTrees MKTDSExtensionNumerals MKTDSEvaluationFormulas MKTDSEvaluationTruth
         MKTDSValuesAgreement
    val zero = MKTDSProofCodes.zero
    val (c, e, m, r, s, t, y, z) = (V "c'", V "e'", V "m'", V "r'", V "s'", V "t'", V "y'", V "z'")
    val [vc, ve, vm, vr, vs, vt, vy, vz] = List.map Var [c, e, m, r, s, t, y, z]
    val (set_of, row, update, n_) = (A.member_set, Model.row, Model.update, F.n_)
    val sz = assume (set vz)
    fun wrong s = raise MKTDS ("variable lists: " ^ s)
    fun entry q y t = F.pa_pair (F.pa_pair q (A.variable y)) t
  in
    val () = List.app define_term
      [("longer_list", ["y", "t"], entry (Pr.quotation (Var (V "y"))) (Var (V "y")) (Var (V "t"))),
       ("listed_names", [], class (V "y") (conj (mem (Var (V "y")) R.plain) (neg (eq (Var (V "y")) n_))))]
    fun longer_list y t = sy "longer_list" [y, t]
    val listed_names = sy "listed_names" []
    val () = define_form ("isVariableListClosed", ["r"], let val (y, t, vr) = (V "y", V "t", Var (V "r")) in
      conj (mem A.pa_zero vr) (all_in y listed_names (all_in t vr (mem (longer_list (Var y) (Var t)) vr))) end)
    val () = define_term ("variable_lists", [], least "isVariableListClosed")
    val lists = sy "variable_lists" []
    val () = define_form ("coversVariablesOf", ["t", "c"], let val z = V "z" in all_set z
          (imp (not_free (Var z) (Var (V "t"))) (not_free (Var z) (Var (V "c")))) end)
    fun covers t c = sy "coversVariablesOf" [t, c]

    (* ---- members ---- *)
    fun listed_parts hy = let val th = A.out_of hy in (andE1 th, andE2 th) end              (* |- y in plain_names and |- not y = n_ *)
    fun name_of_listed hy = #1 (R.plain_name (#1 (listed_parts hy)))
    fun is_listed (hy, no) = A.into_class (element hy, listed_names) (set_of hy) (fn goal => by [hy, no] goal)
    val hy = assume (mem vy listed_names)
    val sy_ = set_of hy
    val y_tree = M.name_tree (name_of_listed hy)
    fun is_longer p th = move p (sym (unfold [] (longer_list vy vt))) th
    (* a theorem for each closed term q, used for the quotation of y. [WHY] the tools for codes know closed terms only as variables *)
    val hq = hd R.closed_variables
    val q = element hq
    fun at_quotation th = allInE (allInI (case q of Var x => x | _ => wrong "q") E.closed_terms th) (quotation_closed y_tree)
    val longer_is_set = allInI y listed_names (allSetI t (is_longer set (at_quotation (is_set [set_of hq, sy_, assume (set vt)] (entry q vy vt)))))
    fun set_of_longer (hy, st) = case concl st of Node (_, _, [_]) => allSetE (allInE longer_is_set hy) st | _ => wrong "set_of_longer"
    val empty_list = A.in_least (A.pa_zero, lists) (is_set [] A.pa_zero) (fn (cs, _) => hd cs)
    fun one_more (hy, ht) = A.in_least (longer_list (element hy) (element ht), lists) (set_of_longer (hy, set_of ht))
          (fn (cs, lift) => allInE (allInE (List.last cs) hy) (lift ht))
    (* |- all t in variable_lists. p(t): step gets |- t in variable_lists and |- p(t), for the variables y and t of this file.
       [WHY] not K.least_induction: a longer list is a set only because y is a tree, which has a quotation *)
    fun list_induction p at_0 step =
      let
        val x = fresh ()
        val body = conj (mem (Var x) lists) (p (Var x))
        val whole = class x body
        fun into u su own = impEs (class_intro x body u) [su, own]
        val h = assume (mem vt whole)
        val both = impE (class_elim x body vt) h
        val u = longer_list vy vt
        val more = into u (set_of_longer (hy, set_of h)) (andI2 (one_more (hy, andE1 both)) (step (andE1 both, andE2 both)))
        val closed_ = close_def_with [y, t] (sy "isVariableListClosed" [whole])
              (andI2 (into A.pa_zero (is_set [] A.pa_zero) (andI2 empty_list at_0)) (allInI y listed_names (allInI t whole more)))
      in allInI t lists (andE2 (impE (class_elim x body vt) (A.least_in (assume (mem vt lists)) closed_))) end
    val lists_are_terms =                              (* t in variable_lists: a term over the plain names, without the variable n_ *)
      let
        fun p t = conj (mem t L.plain_terms) (not_free n_ t)
        fun step (_, h) =
          let val (hy1, no) = listed_parts hy
              val q_plain = L.plain_term (allInE E.closed_terms_are_terms hq) (R.over [] q)
              val ht = assume (mem vt L.plain_terms)
              val h_no = assume (not_free n_ vt)
              val u = entry q vy vt
              val no' = notI (eq n_ vy) (notE no (sym (assume (eq n_ vy))))
              val th = andI2 (L.plain_term_of [hy1, q_plain, ht] u) (L.absent_from [hy1, q_plain, ht, no', E.not_free_in (is_set [] n_) hq, h_no] n_ u)
          in is_longer p (at_quotation (impE (allInE (allInI t L.plain_terms (impI (concl h_no) th)) (andE1 h)) (andE2 h))) end
      in list_induction p (andI2 (L.plain_term_of [] A.pa_zero) (L.absent_from [] n_ A.pa_zero)) step end
    fun term_of_list ht = andE1 (allInE lists_are_terms ht)                                (* |- t in plain_terms *)
    fun without_n ht = andE2 (allInE lists_are_terms ht)                                   (* |- n_ is not free in t *)

    (* ---- the free variables of a list ---- *)
    val symbols = F.pa_pair_name :: A.language
    val longer_has_the_names =                         (* z is not free in the longer list --> not z = y, and z is not free in t *)
      let
        val h = assume (not_free vz (entry q vy vt))
        val sets = [set_of hq, sy_, assume (set vt)]
        fun part i built us h = V'.part_of V'.not_free_parts [vz] i built (sz :: sets) us h
        fun free_parts h = case concl h of
            Node (_, _, [_, Node ("code_app", _, [a, b])]) =>
              let val both = part 1 V'.built_app [a, b] h in free_parts (andE1 both) @ free_parts (andE2 both) end
          | _ => [h]
        val all_ = free_parts (impE (#2 (opened symbols (concl h))) h)
        fun fact p = case List.find (fn th => concl th = p) all_ of SOME th => th | NONE => wrong "longer_has_the_names"
        val th = andI2 (part 0 V'.built_var [vy] (fact (not_free vz (A.variable vy)))) (fact (not_free vz vt))
        val th = allSetI t (allSetI z (at_quotation (impI (concl h) th)))
        val at_z = allSetE (allSetE th (assume (set vt))) sz
        fun p w = imp (not_free vz w) (conj (neg (eq vz vy)) (not_free vz vt))
      in allInI y listed_names (allSetI t (allSetI z (is_longer p at_z))) end
    val longer_has_no_others =                         (* not z = y, and z is not free in t --> z is not free in the longer list *)
      let val ht = assume (mem vt L.plain_terms) val no = assume (neg (eq vz vy)) val h = assume (not_free vz vt)
          val th = L.absent_from [#1 (listed_parts hy), hq, ht, sz, no, E.not_free_in sz hq, h] vz (entry q vy vt)
          val th = allInI t L.plain_terms (allSetI z (impIs [concl no, concl h] (at_quotation th)))
          val at_z = allSetE (allInE th ht) sz
      in allInI y listed_names (allInI t L.plain_terms (allSetI z (is_longer (fn w => imps [concl no, concl h] (not_free vz w)) at_z))) end
    fun names_of_longer (hy, st, sz) h = let val th = impE (allSetE (allSetE (allInE longer_has_the_names hy) st) sz) h in (andE1 th, andE2 th) end
    fun not_in_longer (hy, ht, sz) (no, h) = impEs (allSetE (allInE (allInE longer_has_no_others hy) ht) sz) [no, h]
  end
end;
