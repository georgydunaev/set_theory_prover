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
    val [x', n', q0, z'] = List.map V ["x", "n'", "q0", "z"]
    val [vx', vn', vq0, vz'] = List.map Var [x', n', q0, z']
  in
    (* ---- a numeral q with a proof of f(q) in PA ---- *)
    fun shown c u = under base zero c u
    fun found f w = numeral_and_proof (q0, u) (base, zero, f) w
    fun found_result hi f = numeral_result hi (q0, u) (base, zero, f)

    (* ---- f(n0, n1, ...) = q, as "for all v0, if v0 = n0, for all v1, if v1 = n1, ...: f(v0, v1, ...) = q" ---- *)
    fun at_values ns c = List.foldr (fn ((x, n), c) => A.forall x (oimp (equal (A.variable x) n) c)) c (ListPair.zip (F.places, ns))
    fun value_is ns f q = at_values ns (equal f q)
    fun input_at ns = List.foldl (fn ((x, n), u) => pair u (equal (A.variable x) n)) zero (ListPair.zip (F.places, ns))
    val all_trees_ = close_def_with [z'] (sub trees trees) (allInI z' trees (assume (mem vz' trees)))
    (* from |- c under (((zero, v0 = n0), v1 = n1), ...) in the layers to |- "for all v0, ..." at zero *)
    fun out_of_values contexts constants hns hc h =
      let
        val ts = List.map tree_of hns @ constants
        fun go [] h hc = nothing_in (M.tree [] zero) hc (nothing_out (M.tree [] zero) hc h)
          | go ((ctx, x, n) :: more) h hc =
              let val ns = List.rev (List.map #3 more)
                  val hx = M.tree ts (input_at ns)
                  val hh = M.tree ts (equal (A.variable x) n)
                  val h' = out_of_layer [program_of_context ctx, M.name_tree (F.name_of x), hx, hh, hc] h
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
      in (inner_, for_settings [] [] value_) end) MKTDSExtensionTruth.closed_variables
    fun closed_values_in own f = List.mapPartial (fn (i, v) =>
          if MKTDSClosedInstances.occurs (set_name i) f then SOME (i, by_law v (context_and_inputs own) [own]) else NONE) closed_values
    (* |- some k in programs. for all numerals hns, k gives for them a numeral q with value_is hns f q *)
    fun function_program hns f =
      let
        val start = setting_intro context0 all_trees_
        val xs = List.take (F.places, length hns)
        val levels = levels_after {setting = start, values = closed_values_in start f} xs
        val {setting, values} = List.last levels
        val (inner_, value_) = term_of_ setting values f
        val tf = term_tree inner_          (* [WHY] by M.tree pa_pair would be opened, and names its parts more than once *)
        val ns = List.map element hns
        val u = input_at ns
        val (h_in, _) = List.foldl (fn ((x, hn), (h, d)) => (into_value_layer d (F.name_of x) h hn, value_layer d x)) (M.tree [] zero, trees) (ListPair.zip (xs, hns))
        val contexts = List.map (fn {setting, ...} => andE1 (open_def setting)) levels
        val names_ = List.map (fn x => M.name_tree (F.name_of x)) xs
        val th = members (open_def value_, fn p =>
          exists_program hns [] (tuple ns) (found (value_is ns f)) (fn (hi, rns) => fn done =>
            run_program hi p (run_for hi rns names_ u) [h_in] [] (fn (r, h) =>
              with_value hi r h (fn ((rq, hq), (ru, h)) =>
                let val hc = M.tree (tf :: tree_of hq :: names_) (equal f (element hq))
                in done (found_result hi (value_is ns f) (rq, hq) (ru, out_of_values contexts names_ hns hc h)) end))))
      in th end
  end
end;
