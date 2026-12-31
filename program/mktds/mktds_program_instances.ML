(* program/mktds/mktds_program_instances.ML: one program for all instances of a theorem of PA "for all p1, ..., pn: a". Untrusted: every theorem is a value of
   MKTDSPedestal.thm. Choices: mktds_truth_program_statements.ML.dev.md.

   The theorem is fixed, the terms t1, ..., tn are inputs of the program. The program puts the instantiation axioms together from the terms.
   Here is also how |- "a' is a with t for p" is proved for formulas with symbols, whose arguments are variables for codes: by one lemma for each symbol. *)
use "mktds/mktds_truth_program_statements.ML";
use "mktds/mktds_rule_programs.ML";
structure MKTDSProgramInstances =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure F = MKTDSArithmeticFormulas
    structure Fr = MKTDSFreshNames
    structure K = MKTDSArithmeticBounds
    structure M = MKTDSArithmeticNumbers
    structure N = MKTDSExtensionNumeralSums
    structure R = MKTDSExtensionTruth
    structure RP = MKTDSRulePrograms
    structure S = MKTDSTruthProgramStatements
    structure TP = MKTDSTreeProofs
    structure VL = MKTDSVariableLists
    val (element, member_set) = (A.element, A.member_set)
    fun wrong s = raise MKTDS ("program_instances: " ^ s)
    val put_ = A.substitution
    fun occurs t u = t = u orelse (case u of Node (_, _, us) => List.exists (occurs t) us | _ => false)
    fun known facts p = List.find (fn th => concl th = p) facts
    val [p', t'] = List.map V ["@p", "@t"]
    val [vp', vt'] = List.map Var [p', t']
  in
    val () = constructors := !constructors @ ["code_has_entry", "code_value_is"]
    (* [WHY] is_set finds for itself that symbols with at most four arguments give sets; code_has_entry has one with five in it *)
    val () = let val xs = List.map V ["p", "q", "r", "s", "t"] val u = sy "code_all_true" (List.map Var xs)
      in set_lemmas := ("code_all_true", allSetIs xs (move set (sym (R.definition u)) (is_set [] (definiens (R.definition u))))) :: !set_lemmas end

    (* so that a program has it as one constant *)
    val () = MKTDSProgramSteps.shared_trees := MKTDSExtensionReflection.plain_tree (R.over [] (sy "code_has_entry" [])) :: !MKTDSProgramSteps.shared_trees

    (* ---- a symbol f of codes: lemmas about f(u1, ..., un) ----
       The arguments at the places of names stay as they are. A lemma has as premises what is needed: about names (not n = p), about closed symbols, and about
       the arguments. [WHY] The premises are the hypotheses that are left when the definition of f has been followed, so no list of them is written. *)
    fun name_places f = if f = "bounded_all" orelse f = "bounded_ex" then 2 else
          if List.exists (fn g => g = f) ["code_forall", "code_exists", "code_bind", "code_var", "code_const"] then 1 else 0
    fun arguments f n = List.tabulate (n, fn i => V ((if i < name_places f then "@n" else "@u") ^ Int.toString i))
    fun result (Var (V s)) = Var (V (s ^ "'")) | result _ = wrong "result"                         (* the argument with t for p *)
    fun is_code_argument (Var (V s)) = String.isPrefix "@u" s | is_code_argument _ = false
    (* |- the set hypotheses and then all others become premises *)
    fun as_lemma xs th =
      let val hs = List.filter (fn h => case h of Node ("isSet", _, _) => false | _ => true) (hyps th)
      in allSetIs xs (impIs hs th) end
    val lemmas = ref [] : ((string * bool) * thm) list ref
    fun with_ th ts hs = impEs (at_with (List.map (is_set []) ts) ts th) hs
    (* |- p is not free in u, for the variables of a lemma *)
    fun absent_inside u = case u of
        Node ("code_app", _, [a, b]) => with_ TP.absent_application [vp', a, b] [absent_inside a, absent_inside b]
      | Node ("code_bind", _, [y, a]) => with_ TP.absent_binder [vp', y, a] [absent_inside a]
      | Node ("code_const", _, [y]) => with_ MKTDSExtensionReflection.absent_constant [vp', y] []
      | Node ("code_var", _, [y]) => let val no = assume (neg (eq y vp'))
          in E.given [] (#not_free (MKTDSSideConditions.prover [no, assume (set vp'), is_set [] y]) vp' u) end
      | Node (_, _, []) => assume (not_free vp' u)
      | Node (f, _, us) => at_symbol (fn premise => absent_or_other premise) (absent_lemma (f, length us)) (vp' :: us)
      | _ => assume (not_free vp' u)
    and absent_or_other premise = case premise of
        Node ("NotFreeIn", _, [_, u]) => absent_inside u | _ => assume premise
    (* a lemma at the terms ts; prove gives its premises *)
    and at_symbol prove th ts =
      let fun go th = case concl th of Node ("Imp", _, [p, _]) => go (impE th (prove p)) | _ => th
      in go (at_with (List.map (is_set []) ts) ts th) end
    and absent_lemma (f, n) = case List.find (fn (k, _) => k = (f, true)) (!lemmas) of
        SOME (_, th) => th
      | NONE =>
          let val xs = arguments f n
              val u = sy f (List.map Var xs)
              val e = R.definition u
              val th = as_lemma (p' :: xs) (move (not_free vp') (sym e) (absent_inside (definiens e)))
          in (lemmas := ((f, true), th) :: !lemmas; th) end
    (* |- isSubstitution(u', u, p, t), for the variables of a lemma *)
    fun put_inside u =
      if not (List.exists is_code_argument (variables_of u)) then with_ TP.put_absent [vp', vt', u] [absent_inside u] else case u of
        Var _ => assume (put_ (result u) u vp' vt')
      | Node ("code_app", _, [a, b]) => let val (h1, h2) = (put_inside a, put_inside b)
          in with_ TP.put_application [vp', vt', a, b, result_of h1, result_of h2] [h1, h2] end
      | Node ("code_bind", _, [y, a]) => let val h = put_inside a
          in with_ TP.put_binder [vp', vt', y, a, result_of h] [assume (neg (eq y vp')), assume (not_free y vt'), h] end
      | Node (f, _, us) => at_symbol put_or_other (put_lemma (f, length us))
            (vp' :: vt' :: us @ List.map (result_of o put_inside) (List.drop (us, name_places f)))
      | _ => wrong "put_inside"
    and put_or_other premise = case premise of
        Node ("isSubstitution", _, [_, u, _, _]) => put_inside u
      | Node ("NotFreeIn", _, [y, u]) => if y = vp' then absent_inside u else assume premise
      | _ => assume premise
    and result_of h = case concl h of Node (_, _, [e, _, _, _]) => e | _ => wrong "result_of"
    and variables_of u = case u of Var _ => [u] | Node (_, _, us) => List.concat (List.map variables_of us) | _ => []
    and put_lemma (f, n) = case List.find (fn (k, _) => k = (f, false)) (!lemmas) of
        SOME (_, th) => th
      | NONE =>
          let val xs = arguments f n
              val us = List.map Var xs
              val vs = List.drop (us, name_places f)
              val u = sy f us
              val u' = sy f (List.take (us, name_places f) @ List.map result vs)
              val (e, e') = (R.definition u, R.definition u')
              val th = put_inside (definiens e)
              val () = if result_of th = definiens e' then () else wrong ("put_lemma: " ^ f)
              val th = move (fn w => put_ w u vp' vt') (sym e') (move (fn w => put_ (definiens e') w vp' vt') (sym e) th)
              fun name (Var x) = x | name _ = wrong "name"
              val th = as_lemma (p' :: t' :: xs @ List.map (name o result) vs) th
          in (lemmas := ((f, false), th) :: !lemmas; th) end

    (* ---- terms that are put for variables ----
       term: |- t in pa_terms; absent x: |- the name x is not free in t *)
    type argument = {term : thm, absent : expr -> thm}
    val list_name = S.list_name
    val own_parameters =                               (* |- the name is a parameter, for the names of S *)
      let fun more 0 _ = [] | more k h = let val h' = Fr.next_parameter h in h' :: more (k - 1) h' end
      in Fr.first_is_parameter :: more (length S.own_names) Fr.first_is_parameter end
    fun is_parameter x = List.find (fn h => element h = x) own_parameters
    fun name_theorem x = case is_parameter x of SOME h => allInE Fr.parameters_are_names h | NONE => F.name_of x
    (* |- the set hypotheses of th are taken away, if facts has them. [WHY] the prover for side conditions assumes that each variable is a set *)
    fun under_sets facts th = E.given (List.filter (fn h => (case concl h of Node ("isSet", _, _) => member (concl h) (hyps th) | _ => false)) facts) th
    (* |- not x = y, for given names, or by facts *)
    fun differ facts x y = under_sets facts (#different (MKTDSSideConditions.prover facts) x y)
    fun closed_argument h : argument = {term = E.term_of h, absent = fn x => E.not_free_in (is_set [] x) h}               (* h: |- t in closed_terms *)
    fun quotation_argument hy : argument = closed_argument (MKTDSExtensionTrees.quotation_closed (M.name_tree hy))        (* hy: |- y in names *)
    (* the variable y, from |- y in names and facts: |- not y = x, for the names x that are asked for *)
    fun variable_argument facts hy : argument =
      let val all_ = member_set hy :: facts
      in {term = A.variable_term hy, absent = fn x => under_sets all_ (#not_free (MKTDSSideConditions.prover all_) x (A.variable (element hy)))} end
    val list_argument = variable_argument [] (name_theorem list_name)
    (* t in truth_terms: a term without n_ and without the parameters but list_name; so without the names of S *)
    fun free_argument h : argument =
      let val [ht, no_n, no] = parts 3 (A.out_of h)
          fun absent x = if x = F.n_ then no_n else case is_parameter x of
              SOME hx => by [allInE no hx, differ [] x list_name] (not_free x (element h)) | NONE => wrong "free_argument: another name"
      in {term = ht, absent = absent} end
    val plain_has_no_parameter =                       (* all p in parameters, c in plain_codes. p is not free in c *)
      let val p = V "p'" val c = V "c'"
          val (hp, hc) = (assume (mem (Var p) Fr.parameters), assume (mem (Var c) R.plain_codes))
          val others = Fr.other_names (Var p)
          val hx = assume (mem vx R.plain)
          val (h1, h2) = R.plain_name hx
          val no = notI (eq vx (Var p)) (notE h2 (move (fn w => mem w Fr.parameters) (sym (assume (eq vx (Var p)))) hp))
          val more = close_def_with [x] (sub R.plain others) (allInI x R.plain (Fr.other_member h1 no))
          val hc' = allInE (impE (at [R.plain, others] Fr.codes_over_more) more) hc
      in allInI p Fr.parameters (allInI c R.plain_codes (allInE (at_with [member_set hp] [Var p] Fr.unused_is_absent) hc')) end
    val closed_absences = ref [] : (expr * thm) list ref
    (* |- z is not free in u, from the assumptions |- not z = y, for the names y that are free in u. [WHY] a name z that is an input of a program may be the
       name of any variable of u, also of one that is bound inside u *)
    val z_ = V "@z" val vz_ = Var z_
    val assumed_absences = ref [] : (expr * thm) list ref
    fun assumed_absent u = case List.find (fn (v, _) => v = u) (!assumed_absences) of
        SOME (_, th) => th
      | NONE =>
          let
            fun set_of_part t = if R.is_name_code t then is_set [] t else member_set (R.over [] t)
            fun use th us hs = impEs (at_with (assume (set vz_) :: List.map set_of_part (tl us)) us th) hs
            val th = case u of
                Node ("code_app", _, [a, b]) => use TP.absent_application [vz_, a, b] [assumed_absent a, assumed_absent b]
              | Node ("code_bind", _, [y, a]) => two_cases (eq vz_ y)
                    (fn e => move (fn w => not_free vz_ (code_bind w a)) e (use TP.absent_own_binder [vz_, a] []))
                    (fn no => use TP.absent_binder [vz_, y, a] [impE (impI (concl no) (assumed_absent a)) no])
              | Node ("code_const", _, [y]) => use MKTDSExtensionReflection.absent_constant [vz_, y] []
              | Node ("code_var", _, [y]) => #not_free (MKTDSSideConditions.prover [assume (neg (eq vz_ y)), assume (set vz_)]) vz_ u
              | Node (f, _, us) => (case (SOME (#2 (F.lemma f)) handle MKTDS _ => NONE) of
                    SOME th => use th (vz_ :: us) (List.map assumed_absent us)
                  | NONE => let val e = R.definition u in move (not_free vz_) (sym e) (assumed_absent (definiens e)) end)
              | _ => wrong "assumed_absent"
          in (assumed_absences := (u, th) :: !assumed_absences; th) end
    (* |- x is not free in u, for an input x: differ gives |- not x = y for the free names y of u *)
    fun absent_input facts differ x u =
      let val th = assumed_absent u
          val nos = List.filter (fn h => h <> set vz_) (hyps th)
          fun name_ no = case no of Node (_, _, [Node (_, _, [_, y])]) => y | _ => wrong "absent_input"
      in impEs (allSetE (allSetI z_ (impIs nos th)) (is_set facts x)) (List.map (differ x o name_) nos) end
    (* ---- the same for given terms ----
       facts: |- the name x is not free in u, |- not x = y, and |- isSet u, for the parts that are not opened; args: terms with all they are without *)
    val universal_ = sy "universal_sign" []
    fun absent_from (facts, args) x u = case known facts (not_free x u) of SOME th => th | NONE =>
          (case List.find (fn {term, ...} : argument => element term = u) args of
              SOME {absent, ...} => under_sets facts (absent x)
            | NONE => (case u of
                Node ("code_var", _, [y]) => under_sets facts (#not_free (MKTDSSideConditions.prover facts) x u)
              | Node ("code_forall", _, [y, a]) => if x = y then move (not_free x) (sym (R.definition u))
                    (impEs (at_with (List.map (is_set facts) [x, code_app universal_ a]) [x, code_app universal_ a] TP.absent_own_binder) [])
                    else by_lemma (facts, args) x u
              | Node ("code_app", _, [a, b]) => impEs (at_with (List.map (is_set facts) [x, a, b]) [x, a, b] TP.absent_application)
                    [absent_from (facts, args) x a, absent_from (facts, args) x b]
              | Node ("code_const", _, [y]) => at_with (List.map (is_set facts) [x, y]) [x, y] MKTDSExtensionReflection.absent_constant
              | Node (_, _, []) => (case x of Var _ => absent_input facts (differ facts) x u | _ => closed_absent x u)
              | Node (_, _, _ :: _) => by_lemma (facts, args) x u
              | _ => wrong "absent_from: nothing is known"))
    (* a closed symbol: over the plain names it has no parameter; other names are looked for in its definition *)
    and closed_absent x u = let val q = not_free x u in case known (List.map #2 (!closed_absences)) q of
        SOME th => th
      | NONE => let val th = case is_parameter x of
                        SOME hx => allInE (allInE (MKTDSArithmeticLaws.renamed plain_has_no_parameter) hx) (R.over [] u)
                      | NONE => move (not_free x) (sym (R.definition u)) (absent_from ([], []) x (definiens (R.definition u)))
                in (closed_absences := (q, th) :: !closed_absences; th) end end
    and by_lemma known_ x u = case u of
        Node (f, _, us) => solved known_ (fn _ => wrong "by_lemma") (absent_lemma (f, length us)) (x :: us) | _ => wrong "by_lemma"
    and solved (facts, args) put_in th ts =
      let fun prove p = case p of
              Node ("Not", _, [Node (_, _, [y, z])]) => (case known facts p of SOME th => th | NONE => differ facts y z)
            | Node ("NotFreeIn", _, [y, u]) => absent_from (facts, args) y u
            | Node ("isSubstitution", _, [_, u, _, _]) => put_in u
            | _ => wrong "solved"
          fun go th = case concl th of Node ("Imp", _, [p, _]) => go (impE th (prove p)) | _ => th
      in go (at_with (List.map (is_set facts) ts) ts th) end
    fun replaced p t u = if u = A.variable p then t else case u of Node (f, xs, us) => Node (f, xs, List.map (replaced p t) us) | _ => u
    (* |- isSubstitution(u', u, p, t), for the argument with the term t *)
    fun put_for (facts, args) p (arg : argument) u =
      let val t = element (#term arg) val v = A.variable p
          val known_ = (facts, arg :: args)
          fun lemma th ts hs = impEs (at_with (List.map (is_set facts) ts) ts th) hs
          fun go u =
            if u = v then under_sets facts (K.put_with [] [] (is_set facts p :: is_set facts t :: facts) (t, v, p, t))
            else if not (occurs v u) then lemma TP.put_absent [p, t, u] [absent_from known_ p u] else case u of
              Node (f, _, us) => solved known_ go (put_lemma (f, length us)) (p :: t :: us @ List.map (replaced p t) (List.drop (us, name_places f)))
            | _ => wrong "put_for"
      in go u end

    (* ---- instances ----
       th: |- PA proves "for all p1, ..., pn: a", closed. The derivation of a with the terms of args for p1, ..., pn, and this formula *)
    fun facts_of facts args = facts @ List.map (fn {term, ...} : argument => member_set term) args
    fun instance_of facts th args =
      let val all_ = (facts_of facts args, args)
          fun go s c [] = (s, c)
            | go s (Node ("code_forall", _, [p, c])) ((arg as {term, ...}) :: more) =
                let val h = put_for all_ p arg c
                in go (RP.App (RP.Axiom (A.instantiation_member (name_theorem p) term h), s)) (result_of h) more end
            | go _ _ _ = wrong "instance_of"
      in go (RP.Theorem th) (case concl th of Node (_, _, [_, c]) => c | _ => wrong "no theorem") args end
    (* |- some k in programs. for all hs, if side, k gives for the tuple of the hs a proof in PA of c, the instance with the terms of args *)
    fun instances hs side facts th args c =
      let val (s, c') = instance_of (facts @ List.map member_set hs) th args
      in if c = c' then RP.proof_rule hs side [] c s else wrong "instances: another formula" end

    fun exactly q th = if concl th = q andalso null (hyps th) then th else wrong "exactly: not the statement"

    (* ---- fixed theorems ---- *)
    fun in_pa q s = A.in_pa [] q s
    (* |- PA proves "for all q1, ..., qn: a", from "for all y1, ..., yn: a" with other names: a has the names qi free nowhere *)
    fun at_names qs th =                               (* |- PA proves a, with the names q for y1, ..., yn *)
      let val args = List.map (variable_argument [] o name_theorem) qs
          fun go th [] = th
            | go th (arg :: more) = (case concl th of
                Node (_, _, [_, Node ("code_forall", _, [p, c])]) =>
                  let val h = put_for ([], args) p arg c
                  in go (in_pa (result_of h) (App (Known (A.proved (A.instantiation_member (name_theorem p) (#term arg) h)), Known th))) more end
              | _ => wrong "at_names")
      in go th args end
    fun generalised_over qs th = List.foldr (fn (q, th) => A.generalised (name_theorem q) th) th qs
    fun with_names qs th = generalised_over qs (at_names qs th)
    (* |- PA proves "for all q1, ..., qn: a", for names q of S: ys are plain names for them, the formula made by c from the variables, and prove gets
       what it says in each complete extension *)
    val plain_places = [F.x_, F.t_] @ F.more_names @ List.drop (F.places, 7)          (* [WHY] code_has_entry binds the others *)
    fun parameter_theorem n c prove =
      let val ys = List.take (plain_places, n)
          val (_, th) = N.by_points (List.foldr (fn (y, c) => A.forall y c) (c (List.map A.variable ys)) ys) prove
      in with_names (List.take (S.own_names, n)) th end
    (* classes of inputs *)
    val truth_terms_are_trees = let val h = assume (mem vx S.terms_) in allInI x S.terms_ (allInE RP.terms_are_trees (hd (parts 3 (A.out_of h)))) end
    val closed_terms_are_trees = let val h = assume (mem vx S.closed_terms) in allInI x S.closed_terms (allInE RP.terms_are_trees (E.term_of h)) end
    val object_names_are_trees = let val h = assume (mem vx S.object_names) in allInI x S.object_names (M.name_tree (VL.name_of_listed h)) end
    val () = List.app RP.add_class [truth_terms_are_trees, closed_terms_are_trees, object_names_are_trees]
    (* |- not y = p, for y in object_names and the parameters p *)
    fun apart_from_parameters hy =
      let val (_, no) = R.plain_name (#1 (VL.listed_parts hy)) val y = element hy
      in #2 (VL.listed_parts hy) :: List.map (fn hp => notI (eq y (element hp))
            (notE no (move (fn w => mem w Fr.parameters) (sym (assume (eq y (element hp)))) hp))) own_parameters end
  end
end;
