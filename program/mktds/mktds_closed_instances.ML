(* program/mktds/mktds_closed_instances.ML: a theorem of PA "for all w_, t_, ...: c" with closed terms for its variables, as a step of a derivation in a
   context. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_decision_programs.ML.dev.md. *)
use "mktds/mktds_search_sentences.ML";
structure MKTDSClosedInstances =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSProofContexts MKTDSDecisionPrograms MKTDSNumeralPrograms
         MKTDSLayerPrograms MKTDSTruthTables
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure F = MKTDSArithmeticFormulas
    structure J = MKTDSJudgements
    structure M = MKTDSArithmeticNumbers
    structure R = MKTDSExtensionTruth
    val (element, member_set) = (A.element, A.member_set)
    fun no_ x c = sy "NotFreeIn" [x, c]
    fun wrong _ = raise MKTDS "closed_instances"
  in
    val open_names = ["pa_pair", "code_at_most", "code_exists"] @ checked_names @ formula_names
    fun raw_open u = case #1 (opened open_names (eq u u)) of Node (_, _, [_, v]) => v | _ => wrong ()
    (* [WHY] all other symbols stay as they are. The names that a sentence binds first are not free in them; each such fact is proved once *)
    val absences_ = ref [] : (expr * thm) list ref
    fun is_closed h = case h of Var x => Option.map (fn h => h) (List.find (fn h => element h = Var x) R.closed_variables) | _ => NONE
    fun absent_symbol x u =
      let val q = no_ x u in case List.find (fn (p, _) => p = q) (!absences_) of
          SOME (_, th) => SOME th
        | NONE => (let val closed_ = List.map (E.not_free_in (is_set [] x)) R.closed_variables
                       val th = E.given (List.map member_set R.closed_variables) (MKTDSExtensionReflection.absent_in (MKTDSProofFormula.step_absent x :: closed_) x u)
                   in (absences_ := (q, th) :: !absences_; SOME th) end handle MKTDS _ => NONE) end
    fun bound_names u = case u of
        Node ("code_bind", _, [x, u]) => x :: bound_names u
      | Node ("code_var", _, [x]) => [x]
      | Node (_, _, us) => List.concat (List.map bound_names us)
      | _ => []
    fun symbols_in u = case u of
        Node ("code_app", _, us) => List.concat (List.map symbols_in us)
      | Node ("code_bind", _, [_, u]) => symbols_in u
      | Node ("code_var", _, _) => [] | Node ("code_const", _, _) => [] | Var _ => []
      | _ => [u]
    fun closed_facts names hs = List.concat (List.map (fn hc => List.map (fn x => E.not_free_in (is_set [] x) hc) names) hs)
    fun distinct xs = List.rev (List.foldl (fn (x, ys) => if List.exists (fn y => y = x) ys then ys else x :: ys) [] xs)
    fun occurs t u = t = u orelse (case u of Node (_, _, us) => List.exists (occurs t) us | _ => false)
    (* hs: |- t in closed_terms *)
    fun put_open facts sets (e, c, y, t) =
      let val names = distinct (y :: bound_names (raw_open c))
          val more = List.mapPartial (fn u => absent_symbol y u) (symbols_in (raw_open c)) @ closed_facts names (facts @ List.filter (fn h => occurs (element h) c) R.closed_variables)
      in E.given sets (up_to open_names (A.substitution e c y t) (MKTDSSelectorProofs.substitution_theorem_with (more, []) (sets @ List.map member_set R.closed_variables) y (raw_open t) (raw_open c))) end
    fun closed_instance parts (s, c) hs =
      let val facts = parts @ hs val sets = List.map member_set (parts @ hs)
          fun go s _ [] = s
            | go s (Node ("code_forall", _, [y, body])) (h :: more) = let val t = element h val e = put_code y t body
                in go (Mp (Ax (A.instantiation_member (F.name_of y) (E.term_of h) (put_open facts sets (e, body, y, t))), s)) e more end
            | go _ _ _ = wrong ()
      in go s c hs end
  end
end;
