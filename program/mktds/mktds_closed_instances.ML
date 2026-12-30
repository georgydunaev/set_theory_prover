(* program/mktds/mktds_closed_instances.ML: a theorem of PA "for all w_, t_, ...: c" with closed terms for its variables, as a step of a derivation in a
   context. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_decision_programs.ML.dev.md. *)
use "mktds/mktds_layer_programs.ML";
structure MKTDSClosedInstances =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSProofContexts MKTDSDecisionPrograms MKTDSNumeralPrograms
         MKTDSLayerPrograms
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure F = MKTDSArithmeticFormulas
    structure R = MKTDSExtensionTruth
    val (element, member_set) = (A.element, A.member_set)
    fun no_ x c = sy "NotFreeIn" [x, c]
    fun wrong _ = raise MKTDS "closed_instances"
  in
    val open_names = ["pa_pair", "code_at_most", "code_exists"] @ checked_names @ formula_names
    fun raw_open u = case #1 (opened open_names (eq u u)) of Node (_, _, [_, v]) => v | _ => wrong ()
    (* [WHY] all other symbols stay as they are. The names that a sentence binds first are not free in them; each such fact is proved once *)
    val absences_ = ref [] : (expr * thm) list ref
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
    (* |- x is not free in c, for closed terms hs in c; c is without code_step *)
    fun absent_with hs x c =
      E.given (List.map member_set hs) (MKTDSExtensionReflection.absent_in (closed_facts [x] hs) x c)
    (* hs: |- t in closed_terms *)
    fun put_open facts sets (e, c, y, t) =
      let val raw = raw_open c
          val names = distinct (y :: bound_names raw)
          val more = List.mapPartial (fn u => absent_symbol y u) (symbols_in raw) @ closed_facts names (facts @ List.filter (fn h => occurs (element h) c) R.closed_variables)
      in E.given sets (up_to open_names (A.substitution e c y t) (MKTDSSelectorProofs.substitution_theorem_with (more, []) (sets @ List.map member_set R.closed_variables) y (raw_open t) raw)) end
    fun closed_instance parts (s, c) hs =
      let val facts = parts @ hs val sets = List.map member_set (parts @ hs)
          fun go s _ [] = s
            | go s (Node ("code_forall", _, [y, body])) (h :: more) = let val t = element h val e = put_code y t body
                in go (Mp (Ax (A.instantiation_member (F.name_of y) (E.term_of h) (put_open facts sets (e, body, y, t))), s)) e more end
            | go _ _ _ = wrong ()
      in go s c hs end
    (* ---- |- c is a tree, for the largest parts c of a formula that have no variable but the closed ones ----
       [WHY] With them as constants a program for the formula is short, and nothing of them is opened. *)
    val constant_trees = ref [] : (expr * thm) list ref
    fun constant_tree u = case List.find (fn (v, _) => v = u) (!constant_trees) of
        SOME (_, h) => h
      | NONE => let val h = MKTDSExtensionReflection.plain_tree (R.over [] u) in (constant_trees := (u, h) :: !constant_trees; h) end
    fun is_constant u = case u of
        Var _ => List.exists (fn h => element h = u) R.closed_variables
      | Node (_, _, us) => List.all is_constant us
    fun constant_parts u =
      if is_constant u then [constant_tree u] else case u of
          Node ("code_forall", _, [_, c]) => constant_parts c
        | Node (_, _, us) => List.concat (List.map constant_parts us)
        | Var _ => []
    (* the same for a derivation s of c from the formulas ps *)
    fun derivation_parts (ps, s) =
      let fun formulas s = case s of Ax h => [case concl h of Node (_, _, [q, _]) => q | _ => wrong ()] | Mp (s, t) => formulas s @ formulas t | _ => []
      in List.concat (List.map constant_parts (ps @ formulas s)) end
  end
end;
