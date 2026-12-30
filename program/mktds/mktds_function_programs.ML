(* program/mktds/mktds_function_programs.ML: for a term f(v0, v1, ...) of PA, one program gives for numerals n0, n1, ... the numeral q with f(n0, n1, ...) = q,
   and a proof of this in PA. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_decision_programs.ML.dev.md. *)
use "mktds/mktds_truth_programs.ML";
structure MKTDSFunctionPrograms =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSProofContexts MKTDSDecisionPrograms MKTDSNumeralPrograms
         MKTDSBoundedQuantifiers MKTDSQuantifierPrograms MKTDSLayerPrograms MKTDSStepPrograms MKTDSTableContexts MKTDSTruthTables
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure F = MKTDSArithmeticFormulas
    structure M = MKTDSArithmeticNumbers
    structure T = MKTDSTreePrograms
    val (element, member_set, trees, numerals) = (A.element, A.member_set, M.trees, A.numerals)
    val equal = A.equal
    fun wrong _ = raise MKTDS "function_programs"
    fun use_ th ts hs = impEs (at_with [] ts th) hs
    fun tree_of h = allInE T.numerals_are_trees h
    val [x', n', q0, z'] = List.map V ["x", "n'", "q0", "z"]
    val [vx', vn', vq0, vz'] = List.map Var [x', n', q0, z']
  in
    (* ---- a numeral q with a proof of f(q) in PA ---- *)
    fun shown c u = under base zero c u
    fun found f w = ex_in q0 numerals (ex_in u trees (conj (eq w (pair vq0 vu)) (shown (f vq0) vu)))
    fun found_result hi f (rq : run, hq) (ru : run, h) =
      let val rw = both hi rq ru val w = result_of rw val (q, u1) = (element hq, result_of ru)
          fun inner q u = conj (eq w (pair q u)) (shown (f q) u)
      in (rw, exInI q0 (ex_in u trees (inner vq0 vu)) hq (exInI u (inner q vu) (#result ru) (andI2 (refl w) h))) end
    fun with_found hi (r : run) h use = members (h, fn (hq, h) => members (h, fn (hu, h) =>
      let val r' = renamed_result (andE1 h) r val two = (tree_of hq, hu)
      in use ((left hi r' two, hq), (right hi r' two, andE2 h)) end))

    (* ---- f(n0, n1, ...) = q, as "for all v0, if v0 = n0, for all v1, if v1 = n1, ...: f(v0, v1, ...) = q" ---- *)
    fun at_values ns c = List.foldr (fn ((x, n), c) => A.forall x (oimp (equal (A.variable x) n) c)) c (ListPair.zip (F.places, ns))
    fun value_is ns f q = at_values ns (equal f q)
    fun input_at ns = List.foldl (fn ((x, n), u) => pair u (equal (A.variable x) n)) zero (ListPair.zip (F.places, ns))
    val all_trees_ = close_def_with [z'] (sub trees trees) (allInI z' trees (assume (mem vz' trees)))
    fun into_value_layer hx hn y d =
      let val (x1, n1) = (element hx, element hn)
          val u = pair x1 (equal (A.variable y) n1)
          val su = is_set [member_set hx, member_set hn] u
      in A.into_class (u, value_layer d y) su (fn goal => case goal of
           Node (_, [a], [_, q]) => (case q of Node (_, [b], _) => exInI a q hx (case put [] x1 a q of Node (_, _, [_, q']) => exInI b q' hn (refl u) | _ => wrong ()) | _ => wrong ())
         | _ => wrong ()) end
    (* a level: |- isContext(m), |- d is a class of trees, and the values of the variables so far *)
    type value_level = {own : thm list, values : (thm * thm) list}
    fun subject h = case concl h of Node (_, _, us) => us | _ => wrong ()
    fun value_level_after x ({own as [hc, hd_], values} : value_level) =
      let val (m, d) = (hd (subject hc), hd (subject hd_))
          val hx = inner_name_of x
          val given = own @ [hx]
          fun lifted_ (i, v) = (i, use_ lifted_value [m, d, x, hd (subject i)] (given @ [i, absent_term x (i, v), v]))
      in {own = [impE (allE m (allInE (MKTDSArithmeticLaws.renamed layer_is_context) (F.name_of x))) hc, use_ value_layer_is_domain [d, x] [hd_, hx]],
          values = (inner_known x, use_ new_value [m, d, x] given) :: List.map lifted_ values} end
      | value_level_after _ _ = wrong ()
    (* from |- c under (((zero, v0 = n0), v1 = n1), ...) in the layers to |- "for all v0, ..." at zero *)
    fun out_of_values contexts constants hns hc h =
      let
        val ts = List.map tree_of hns @ constants
        fun go [] h hc = nothing_in (M.tree [] zero) hc (nothing_out (M.tree [] zero) hc h)
          | go ((ctx, x, n) :: more) h hc =
              let val ns = List.rev (List.map #3 more)
                  val hx = M.tree ts (input_at ns)
                  val hh = M.tree ts (equal (A.variable x) n)
                  val h' = out_of_layer [program_of_context ctx, allInE names_are_trees (F.name_of x), hx, hh, hc] h
                  val c' = case concl h' of Node (_, _, [_, _, c, _]) => c | _ => wrong ()
              in go more h' (M.tree (hc :: ts) c') end
      in go (List.rev (ListPair.map (fn (ctx, (x, hn)) => (ctx, x, element hn)) (contexts, ListPair.zip (F.places, hns)))) h hc end
    (* a closed term r, where only |- r in closed_terms is known: its value is a constant, so it can stand in f *)
    val closed_values = List.map (fn hr =>
      let val r = element hr val term = E.term_of hr
          val inner_ = close_def_with [] (inner_term r) (andIs (term :: List.map (fn x => E.not_free_in (is_set [] x) hr) term_names))
          val value_ = open_context h_context (fn opened => members (allInE E.closed_terms_have_values hr, fn (hn, h) =>
                with_sentence opened (M.tree [allInE MKTDSJudgements.terms_are_trees term, tree_of hn] (equal r (element hn)), h) (fn (law, _) => some_evaluator r (fn (hi, _) => fn done =>
                  derive_in (place_of hi (input hi) [] [] opened) law (fn j => done (value_result hi (vm, vx, r) (constant hi (tree_of hn), hn) (#proof j, #holds j)))))))
      in (inner_, domain_all value_) end) MKTDSExtensionTruth.closed_variables
    fun occurs t u = t = u orelse (case u of Node (_, _, us) => List.exists (occurs t) us | _ => false)
    fun closed_values_in own f = List.mapPartial (fn (i, v) => case (concl i, List.map (hd o subject) own) of
        (Node (_, _, [r]), [m, d]) => if occurs r f then SOME (i, use_ v [m, d] own) else NONE | _ => wrong ()) closed_values
    (* |- some k in programs. for all numerals hns, k gives for them a numeral q with value_is hns f q *)
    fun function_program hns f =
      let
        val start : value_level = {own = [context0, all_trees_], values = closed_values_in [context0, all_trees_] f}
        val xs = List.take (F.places, length hns)
        val levels = List.rev (List.foldl (fn (x, l :: ls) => value_level_after x l :: l :: ls | (_, []) => []) [start] xs)
        val {own, values} = List.last levels
        val (inner_, value_) = term_of_ own values f
        val tf = term_tree inner_          (* [WHY] by M.tree pa_pair would be opened, and names its parts more than once *)
        val ns = List.map element hns
        val u = input_at ns
        val d0 = trees
        val (h_in, _) = List.foldl (fn ((x, hn), (h, d)) => (into_value_layer h hn x d, value_layer d x)) (M.tree [] zero, trees) (ListPair.zip (xs, hns))
        val contexts = List.map (hd o #own) levels
        val names_ = List.map (fn x => allInE names_are_trees (F.name_of x)) xs
        val th = members (open_def value_, fn p =>
          exists_program hns [] (tuple ns) (found (value_is ns f)) (fn (hi, rns) => fn done =>
            run_program hi p (run_for hi rns names_ u) [h_in] [] (fn (r, h) =>
              with_value hi r h (fn ((rq, hq), (ru, h)) =>
                let val hc = M.tree (tf :: tree_of hq :: names_) (equal f (element hq))
                in done (found_result hi (value_is ns f) (rq, hq) (ru, out_of_values contexts names_ hns hc h)) end))))
      in th end
  end
end;
