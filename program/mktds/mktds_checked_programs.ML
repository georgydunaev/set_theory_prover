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
    fun no_ x c = sy "NotFreeIn" [x, c]
    val [m, k, n, w, t'] = List.map V ["m", "k", "n", "w", "t'"]
    val [vm, vk, vn, vw, vt'] = List.map Var [m, k, n, w, t']
    open MKTDSLayerPrograms
  in
    (* code_checked(t) for a term t with a value: PA proves t = n --> code_checked(n) --> code_checked(t), and the same for the negations *)
    val [xw, xt, xu] = List.map A.variable (first_names 3)
    val atom_names = "pa_pair" :: checked_names @ formula_names
    fun raw_atom u = case #1 (opened atom_names (eq u u)) of Node (_, _, [_, v]) => v | _ => wrong ()
    fun put_atom facts sets (e, c, y, t) =
      E.given sets (up_to atom_names (A.substitution e c y t) (MKTDSSelectorProofs.substitution_theorem_with (facts, []) sets y (raw_atom t) (raw_atom c)))
    fun over_two th = A.generalised (F.name_of F.w_) (A.generalised (F.name_of F.t_) th)
    val (checked_moves, unchecked_moves) =     (* for all w, t: w = t --> code_checked(w) --> code_checked(t) *)
      let
        val name = F.name_of
        fun way f =
          let val c = f (G.code_checked xu)
              fun put_ t = put_atom [] [] (f (G.code_checked t), c, F.u_, t)
              val q = oimp (equal xw xt) (oimp (f (G.code_checked xw)) (f (G.code_checked xt)))
          in (forall_all (first_names 2) q, over_two (A.replacement (name F.u_) (A.variable_term (name F.w_)) (A.variable_term (name F.t_)) (put_ xw) (put_ xt))) end
      in (way (fn c => c), way oneg) end
    val turned_equation = sentence 2 (oimp (equal xw xt) (equal xt xw)) (fn (hs, [e]) => (fn _ => sym e) | _ => wrong)
    fun instantiated_atom (s, c) (args : argument list) =
      let val facts = List.concat (List.map #absent args) val sets = List.concat (List.map #sets args)
          fun go s _ [] = s
            | go s (Node ("code_forall", _, [y, body])) ({term, ...} :: more) = let val t = element term val e = put_code y t body
                in go (Mp (Ax (A.instantiation_member (F.name_of y) term (put_atom facts sets (e, body, y, t))), s)) e more end
            | go _ _ _ = wrong ()
      in go s c args end
    fun closed_tree_theorem (c, th) = (M.tree [] c, th)
    val checked_is_decidable =
      let
        val bound_names = F.z_ :: outer_names
        val outer_absent = List.map (fn x => assume (no_ x vt')) outer_names
        val c = G.code_checked vt'
        val arg_p : argument = let val {term, absent, sets} = term_argument h_term in {term = term, absent = absent @ outer_absent, sets = sets} end
        fun numeral_ hn : argument = let val {term, absent, sets} = numeral_argument hn in
              {term = term, absent = absent @ List.map (fn x => E.not_free_in (is_set [] x) (E.closed_numeral hn)) bound_names, sets = sets} end
        val th = open_context h_context (fn opened => with_sentence opened turned_equation (fn l0 =>
          with_sentence opened (closed_tree_theorem checked_moves) (fn l1 => with_sentence opened (closed_tree_theorem unchecked_moves) (fn l2 =>
          let fun rule_ f l = rule_with opened [hn] [tt] [equal vt' vn, f (G.code_checked vn)] (f c) (fn [e, h] =>
                    detached (instantiated_atom l [numeral_ hn, arg_p]) [detached (instantiated l0 [term_argument h_term, numeral_argument hn]) [e], h] | _ => wrong ())
          in members (rule_ (fn c => c) l1, fn r1 => members (rule_ oneg l2, fn r2 => members (open_def evaluable_, fn he => members (open_def h_lookup, fn (hl, l_law) =>
               some_decision c (fn hi => fn done =>
                 let val rx = input hi
                 in evaluate hi rx he (fn (n1, u1) => run_program hi (hl, l_law) (both hi rx (#1 n1)) [hxd, #2 n1] [] (fn (r, h) =>
                      two_ways hi r h (by_rule hi rx r1 [n1] [u1] (hyes, first_of (vm, vx, c, oneg c)), by_rule hi rx r2 [n1] [u1] (hno, second_of (vm, vx, c, oneg c))) done)) end))))) end))))
      in allIs [m, d, t'] (impIs (List.map concl ([h_context, h_domain, h_term] @ outer_absent @ [evaluable_, h_lookup])) th) end
  end
end;
