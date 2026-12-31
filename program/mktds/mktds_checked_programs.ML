(* program/mktds/mktds_checked_programs.ML: a program decides code_checked(t) for a term t with a value, in a context with a table of the smaller numbers. Untrusted:
   every theorem is a value of MKTDSPedestal.thm. Choices: mktds_decision_programs.ML.dev.md. *)
use "mktds/mktds_layer_programs.ML";
structure MKTDSCheckedPrograms =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSProofContexts MKTDSDecisionPrograms MKTDSNumeralPrograms
         MKTDSComparisonPrograms MKTDSEquationPrograms MKTDSBoundedQuantifiers MKTDSQuantifierPrograms
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure F = MKTDSArithmeticFormulas
    structure G = MKTDSRuleFormulas
    structure M = MKTDSArithmeticNumbers
    structure T = MKTDSTreePrograms
    val (element, member_set, trees, pa, programs, numerals) = (A.element, A.member_set, M.trees, A.pa, T.programs, A.numerals)
    val (plus, times, succ, equal, zero_) = (A.plus, A.times, A.succ, A.equal, A.pa_zero)
    val [m, k, n, w, t'] = List.map V ["m", "k", "n", "w", "t'"]
    val [vm, vk, vn, vw, vt'] = List.map Var [m, k, n, w, t']
    open MKTDSLayerPrograms
  in
    (* code_checked(t) for a term t with a value: PA proves t = n --> code_checked(n) --> code_checked(t), and the same for the negations *)
    val [xw, xt, xu] = List.map A.variable (first_names 3)
    fun over_two th = A.generalised (F.name_of F.w_) (A.generalised (F.name_of F.t_) th)
    val (checked_moves, unchecked_moves) =     (* for all w, t: w = t --> code_checked(w) --> code_checked(t) *)
      let
        val name = F.name_of
        fun way f =
          let val c = f (G.code_checked xu)
              fun put_ t = put_by atom_names [] [] (f (G.code_checked t), c, F.u_, t)
              val q = oimp (equal xw xt) (oimp (f (G.code_checked xw)) (f (G.code_checked xt)))
          in (M.tree [] (forall_all (first_names 2) q), over_two (A.replacement (name F.u_) (A.variable_term (name F.w_)) (A.variable_term (name F.t_)) (put_ xw) (put_ xt))) end
      in (way (fn c => c), way oneg) end
    val turned_equation = sentence 2 (oimp (equal xw xt) (equal xt xw)) (fn (hs, [e]) => (fn _ => sym e) | _ => wrong)
    val checked_is_decidable =
      let
        val bound_names = F.z_ :: outer_names
        val outer_absent = List.map (fn x => assume (not_free x vt')) outer_names
        val c = G.code_checked vt'
        val arg_p : argument = let val {term, absent, sets} = term_argument h_term in {term = term, absent = absent @ outer_absent, sets = sets} end
        fun numeral_ hn : argument = let val {term, absent, sets} = numeral_argument hn in
              {term = term, absent = absent @ List.map (fn x => E.not_free_in (is_set [] x) (E.closed_numeral hn)) bound_names, sets = sets} end
        val th = open_context h_context (fn opened => with_sentence opened turned_equation (fn l0 =>
          with_sentence opened checked_moves (fn l1 => with_sentence opened unchecked_moves (fn l2 =>
          let fun rule_ f l = rule_with opened [hn] [tt] [equal vt' vn, f (G.code_checked vn)] (f c) (fn [e, h] =>
                    detached (instantiated_by atom_names l [numeral_ hn, arg_p]) [detached (instantiated l0 [term_argument h_term, numeral_argument hn]) [e], h] | _ => wrong ())
          in members (rule_ (fn c => c) l1, fn r1 => members (rule_ oneg l2, fn r2 => members (open_def evaluable_, fn t_program => members (open_def h_lookup, fn lookup_program =>
               some_decision c (fn hi => fn done =>
                 let val rx = input hi val (is_yes, is_no) = answers (vm, vx, c)
                 in evaluate hi rx t_program (fn (n1, u1) => run_program hi lookup_program (both hi rx (#1 n1)) [hxd, #2 n1] [] (fn (r, h) =>
                      two_ways hi r h (by_rule hi rx r1 [n1] [u1] is_yes, by_rule hi rx r2 [n1] [u1] is_no) done)) end))))) end))))
      in for_settings [t'] (h_term :: outer_absent @ [evaluable_, h_lookup]) th end
  end
end;
