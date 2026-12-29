(* program/mktds/mktds_extension_inversion.ML: each true number of a complete extension is reached by a rule from smaller true numbers, and
   induction along the rules. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_complete_extensions.ML.dev.md. *)
use "mktds/mktds_extension_rules.ML";
structure MKTDSExtensionInversion =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes
    structure A = MKTDSArithmetic
    structure F = MKTDSArithmeticFormulas
    structure J = MKTDSJudgements
    structure P = MKTDSExtensionPoints
    structure R = MKTDSExtensionTruth
    structure O = MKTDSExtensionOrder
    open MKTDSExtensionArithmetic MKTDSExtensionTruths MKTDSExtensionRules
    val element = A.element
    val points = P.points
    fun point_of v = assume (mem v points)
    fun move f e th = let val z = fresh () in impE (replace z (f (Var z)) e) th end
    fun members (th, k) = obtain th (fn (_, h) => k (andE1 h, andE2 h))
    val n = V "n"
    val hn = point_of (Var n)
    fun conjuncts q = case q of Node ("And", _, [p, q]) => p :: conjuncts q | _ => [q]
  in
    (* ---- the rule that reaches a true number ----
       reached_by_R(h, n): the rule R leads to n from smaller true numbers *)
    fun by_rule name n = sy ("reached_by_" ^ name) [vh_, n]
    val reached_forms = List.map (fn (r : J.rule, i) =>
      let val q = #2 (F.sides i)
          val () = define_form ("reached_by_" ^ #name r, ["h", "n"], q)
          val u = by_rule (#name r) (Var n)
          fun names q = case q of Node ("ExIn", [x], [_, Node (_, _, [_, q])]) => x :: names q | _ => []
      in F.iff_trans i (iffI (fold (names q) u) (unfold (names q) u)) end) rules_reach
    (* |- p1 or p2 or ... --> q1 or q2 or ..., from the theorems p <-> q *)
    fun each_implied (i :: is) = let val (p, q) = F.sides i val hp = impE (iffE1 i) (assume p) in case is of
          [] => impI p hp
        | _ => let val rest = each_implied is
                   val (p', q') = (case concl rest of Node (_, _, [p', q']) => (p', q') | _ => raise MKTDS "each_implied")
               in impI (disj p p') (orE2 (assume (disj p p')) (orI1 q' hp) (orI2 q (impE rest (assume p')))) end end
      | each_implied [] = raise MKTDS "each_implied"
    val some_rule =          (* n is true --> one of the rules reaches n *)
      let val all_ = each_implied reached_forms
          val goal = (case concl all_ of Node (_, _, [_, q]) => q | _ => raise MKTDS "some_rule")
          val h = assume (is_true (Var n))
      in all_points [n] (impI (concl h) (with_correct goal (impE all_ (impE (iffE1 any_rule) h)))) end

    (* ---- equations between numbers of pairs ---- *)
    exception Clash of thm                                             (* |- False *)
    (* the equations between variables and terms that follow from |- s = t; hs: |- u in points for the variables *)
    fun solve hs e =
      let val (s, t) = (case concl e of Node (_, _, [s, t]) => (s, t) | _ => raise MKTDS "solve")
          fun is_var u = case u of Var _ => true | _ => false
      in if s = t then [] else if is_var s orelse is_var t then [e] else
        let
          val (e1, e2) = (O.view s, O.view t)
          val e' = trans (trans (sym e1) e) e2
          fun is u = point hs u
          fun small part (a, b) e = notE (part (at_points pair_is_not_small [is a, is b])) e
        in case concl e' of
             Node (_, _, [Node ("point_pair", _, [_, a, b]), Node ("point_pair", _, [_, c, d])]) =>
               let val both = impE (at_points pair_is_injective (List.map is [a, b, c, d])) e' in solve hs (andE1 both) @ solve hs (andE2 both) end
           | Node (_, _, [Node ("point_pair", _, [_, a, b]), t]) => raise Clash (small (if t = zero_ then andE1 else andE2) (a, b) e')
           | Node (_, _, [s, Node ("point_pair", _, [_, a, b])]) => raise Clash (small (if s = zero_ then andE1 else andE2) (a, b) (sym e'))
           | Node (_, _, [s, t]) => if s = t then [] else
                raise Clash (notE (at_points P.next_not_zero [zero_point]) (if t = zero_ then e' else sym e'))
           | _ => raise MKTDS "solve" end end
    fun occurs x u = case u of Var y => x = y | Node (_, _, us) => List.exists (occurs x) us | _ => false
    (* the variables ws replaced as the equations es say: the equations that remain, and the facts *)
    fun eliminate hs ws (es, kept, facts) = case es of
        [] => (List.rev kept, facts)
      | e :: es =>
          let
            val (s, t) = (case concl e of Node (_, _, [s, t]) => (s, t) | _ => raise MKTDS "eliminate")
            fun inner u = case u of Var x => List.exists (fn w => w = x) ws | _ => false
            fun replaced (x, e) = (* |- x = u: u for x *)
              let fun f th = if occurs x (concl th) then let val z = fresh () in impE (replace z (put [] (Var z) x (concl th)) e) th end else th
              in eliminate hs ws (List.map f es, List.map f kept, List.map f facts) end
          in if s = t then eliminate hs ws (es, kept, facts)
             else case (inner t, inner s, s, t) of
               (true, _, _, Var x) => replaced (x, sym e)
             | (_, true, Var y, _) => replaced (y, e)
             | (_, _, Var _, _) => eliminate hs ws (es, e :: kept, facts)
             | (_, _, _, Var _) => eliminate hs ws (es, sym e :: kept, facts)
             | _ => eliminate hs ws (solve hs e @ es, kept, facts)
          end

    (* ---- the cases of a true judgement ---- *)
    type reached = {rule : string, points : thm list, premises : (thm * thm) list, equations : thm list}
    (* goal, from th: |- reached_by_R(h, j), where use gets the points for the variables of the rule R that the equations leave, the premises as pairs
       of |- p < j and |- p is true, and equations x = u for variables x of j *)
    fun with_rule name hs goal th use =
      let
        fun go ws hs' th = case concl th of
            Node ("ExIn", _, _) => members (th, fn (hw, th) => go (element hw :: ws) (hw :: hs') (andE2 th))
          | q =>
            let
              val e :: facts = parts (length (conjuncts q)) th
              fun both f = let val h = open_def_with [] f in [andE1 h, andE2 h] end
              val ws' = List.mapPartial (fn Var x => SOME x | _ => NONE) ws
              val th = (let val (es, facts) = eliminate (hs' @ hs) ws' (solve (hs' @ hs) e, [], List.concat (List.map both facts))
                            fun pairs (a :: b :: more) = (a, b) :: pairs more | pairs _ = []
                        in use {rule = name, points = List.rev hs', premises = pairs facts, equations = es} end)
                       handle Clash no => raa goal no
            in List.foldl (fn (h, th) => cut h th) th hs' end
          handle Bind => raise MKTDS "with_rule"
      in go [] [] (open_def th) end
    fun kind_of name = case #conclusion (rule_content name) of Node (f, _, _) => String.extract (f, 6, NONE) | _ => raise MKTDS "kind_of"
    val kind_names = List.map (fn (name, _) => (name, kind_of name)) rules_lead
    (* for each kind of judgement: if it is true for x, y, ..., one of the rules of the kind reaches it *)
    val rules_of_kinds = List.map (fn (kind, k, _, _) =>
      let
        val xs = List.take ([a, b, c, d], k)
        val hs = List.map (point_of o Var) xs
        val j = number_says (kind, List.map Var xs)
        val own = List.filter (fn (_, k) => k = kind) kind_names
        val goal = List.foldr (fn ((name, _), NONE) => SOME (by_rule name j) | ((name, _), SOME q) => SOME (disj (by_rule name j) q)) NONE own
        val goal = valOf goal
        fun members_of q = case q of Node ("Or", _, [u, v]) => u :: members_of v | _ => [q]
        fun into q p th = if q = p then th else case q of Node ("Or", _, [u, v]) => if u = p then orI1 v th else orI2 u (into v p th) | _ => raise MKTDS "into"
        val h = assume (is_true j)
        fun case_ (name, kind') p =
          let val hp = assume p in if kind' = kind then into goal p hp else with_rule name hs goal hp (fn _ => raise MKTDS ("rules_of_kinds: " ^ name)) end
        fun elim [r] th = cut_with th (case_ r (concl th))
          | elim (r :: rs) th = (case concl th of Node (_, _, [p, q]) => orE2 th (case_ r p) (elim rs (assume q)) | _ => raise MKTDS "rules_of_kinds")
          | elim [] _ = raise MKTDS "rules_of_kinds"
        and cut_with th' th = impE (impI (concl th') th) th'
      in (kind, all_points xs (impI (concl h) (elim kind_names (impE (at_points some_rule [point hs j]) h)))) end) J.kinds
    (* goal, from |- the judgement is true: use proves it for each rule of the kind. hs: |- u in points for the variables of the judgement *)
    fun by_rules hs goal h use =
      let
        val (kind, us) = (case concl h of Node (_, _, [_, Node (f, _, _ :: us)]) => (String.extract (f, 6, NONE), us) | _ => raise MKTDS "by_rules")
        val some = impE (at_points (#2 (valOf (List.find (fn (k, _) => k = kind) rules_of_kinds))) (List.map (point hs) us)) h
        fun case_ p = let val hp = assume p in case p of
            Node (f, _, _) => with_rule (String.extract (f, 11, NONE)) hs goal hp use | _ => raise MKTDS "by_rules" end
        fun elim th = case concl th of
            Node ("Or", _, [p, q]) => orE2 th (case_ p) (elim (assume q))
          | p => impE (impI p (case_ p)) th
      in elim some end

    (* ---- induction along the rules ----
       |- all xs in points. the judgement (kind, xs) is true --> says, where c is the formula for says, with the variables xs, taken from F.places.
       prove gets the points, |- the judgement is true, and ih: from the points us, |- j(us) < j(xs) and |- j(us) is true to |- says(us) *)
    fun rule_induction (kind, xs, c) prove =
      let
        val env = R.environment_of []
        val vs = List.map A.variable xs
        val body = oimp (A.equal (A.variable F.n_) (sy ("number_" ^ kind) vs)) (oimp (code_truth (A.variable F.n_)) c)
        val whole = List.foldr (fn (x, c) => A.forall x c) body xs
        fun at_args th hs = List.foldl (fn (h, th) => allInE th h) th hs
        val names = List.map (fn _ => fresh ()) xs
        val hxs = List.map (point_of o Var) names
        fun says_at hs target = (* target at the points hs *)
          (case List.foldl (fn (h, q) => case q of Node ("AllIn", [x], [_, q]) => put [] (element h) x q | _ => raise MKTDS "rule_induction") target hs of
             Node (_, _, [_, Node (_, _, [_, q])]) => q | _ => raise MKTDS "rule_induction")
        val th = strong_induction env (F.n_, whole) (fn (hm, below) =>
          let
            val m = element hm
            val target = R.says env F.n_ whole hm
            val j = number_says (kind, List.map element hxs)
            val e = assume (eq m j)
            val ht = assume (is_true m)
            val ht' = move is_true e ht
            fun ih (hs, less_, true_) =
              let val j' = element (point hs (number_says (kind, List.map element hs)))
              in impEs (at_args (impE (allInE below (point hs j')) (move (fn w => less j' w) (sym e) less_)) hs) [refl j', true_] end
            val th = prove (hxs, ht', ih)
            val th = renamed_to (says_at hxs target) th
          in renamed_to target (all_points names (impIs [concl e, concl ht] th)) end)
        val h = assume (is_true (number_says (kind, List.map element hxs)))
        val hj = point hxs (number_says (kind, List.map element hxs))
      in all_points names (impI (concl h) (impEs (at_args (allInE th hj) hxs) [refl (element hj), h])) end
  end
end;
