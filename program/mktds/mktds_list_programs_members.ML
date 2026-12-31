(* program/mktds/mktds_list_programs_members.ML: the members of a list of names, its term, and the formula that says its values. No programs. Untrusted: every
   theorem is a value of MKTDSPedestal.thm. Choices: mktds_truth_program_statements.ML.dev.md.

   listed_terms and known_values(s) are functions on the lists of names, given as least classes of pairs. For each of the two: a member is there for
   each list, there is only one, and the member for a longer list comes from the one for the shorter list. *)
use "mktds/mktds_truth_program_statements.ML";
structure MKTDSListMembers =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure F = MKTDSArithmeticFormulas
    structure Fr = MKTDSFreshNames
    structure M = MKTDSArithmeticNumbers
    structure R = MKTDSExtensionTruth
    structure SP = MKTDSSelectorProofs
    structure T = MKTDSTruthProgramStatements
    structure VL = MKTDSVariableLists
    val [f, g, l, p, t] = List.map V ["f", "g", "l", "p", "t"]
    val [vf, vg, vl, vp, vt] = List.map Var [f, g, l, p, t]
    val (element, set_of, given) = (A.element, A.member_set, E.given)
    val (names, lists, terms_, quotation, variable) = (T.object_names, T.name_lists, T.terms_, T.quotation, A.variable)
    fun wrong s = raise MKTDS ("list_members: " ^ s)
  in
    (* th at the arguments in hs, where hs: |- t in A for "for all x in A" and |- isSet t for "for all sets x"; the bound variables get new names first,
       so that no argument is caught *)
    fun new_names th = case concl th of
        Node ("AllIn", _, [t, _]) => let val x = fresh () in allInI x t (new_names (allInE th (assume (mem (Var x) t)))) end
      | Node ("AllSet", _, _) => let val x = fresh () in allSetI x (new_names (allSetE th (assume (set (Var x))))) end
      | _ => th
    fun at_all th hs = List.foldl (fn (h, th) => case concl th of Node ("AllSet", _, _) => allSetE th h | _ => allInE th h) (new_names th) hs

    (* ---- names ---- *)
    fun name_tree hy = M.name_tree (VL.name_of_listed hy)                                 (* |- y in trees, from |- y in listed_names *)
    fun variable_tree hy = M.tree [name_tree hy] (variable (element hy))
    fun number_closed hy = MKTDSExtensionTrees.quotation_closed (variable_tree hy)        (* |- the quotation of the variable y is a closed term *)
    val plain_without_parameters =          (* all p in parameters. all c in plain_codes. p is not free in c *)
      let
        val hp = assume (mem vp Fr.parameters)
        val hy = assume (mem vy R.plain)
        val (is_name, no) = R.plain_name hy
        val other = Fr.other_member is_name (notI (eq vy vp) (notE no (move (fn w => mem w Fr.parameters) (sym (assume (eq vy vp))) hp)))
        val below = close_def_with [y] (sub R.plain (Fr.other_names vp)) (allInI y R.plain other)
        val hc = assume (mem vc R.plain_codes)
        val hc' = allInE (impE (at [R.plain, Fr.other_names vp] Fr.codes_over_more) below) hc
      in allInI p Fr.parameters (allInI c R.plain_codes (allInE (at_with [set_of hp] [vp] Fr.unused_is_absent) hc')) end
    fun no_parameter hp hc = at_all plain_without_parameters [hp, hc]
    val list_name_is_parameter = Fr.first_is_parameter
    (* |- u in truth_terms, from |- u in pa_terms, |- u in plain_codes and |- n_ is not free in u *)
    fun into_terms (ht, hc, no) =
      let val hp = assume (mem vp Fr.parameters)
          val u = element ht
          val all_ = allInI p Fr.parameters (orI2 (eq vp T.list_name) (no_parameter hp hc))
      in A.into_class (u, terms_) (set_of ht) (fn goal => andIs [ht, no, MKTDSExtensionArithmetic.renamed_to (List.nth (conjuncts goal, 2)) all_]) end
    fun terms_parts h = case parts 3 (A.out_of h) of [h1, h2, h3] => (h1, h2, h3) | _ => wrong "terms_parts"
    val list_is_truth_term =
      let val hy = Fr.first_is_parameter
          val hp = assume (mem vp Fr.parameters)
          val hn = allInE Fr.parameters_are_names hy
          val yes = impI (eq vp T.list_name) (orI1 (not_free vp T.list_) (assume (eq vp T.list_name)))
          val differ = assume (neg (eq vp T.list_name))
          val no = given [set_of hp] (#not_free (MKTDSSideConditions.prover [differ, set_of hp]) vp T.list_)
          val th = orE2 (by [] (disj (eq vp T.list_name) (neg (eq vp T.list_name)))) (impE yes (assume (eq vp T.list_name))) (orI2 (eq vp T.list_name) no)
      in A.into_class (T.list_, terms_) (is_set [] T.list_) (fn goal => andIs [A.variable_term hn, MKTDSSideConditions.not_free F.n_ T.list_,
            MKTDSExtensionArithmetic.renamed_to (List.nth (conjuncts goal, 2)) (allInI p Fr.parameters th)]) end
    fun closed_absent sz hc = at_all E.closed_terms_have_no_variables [hc, sz]            (* |- z is not free in c, for a closed term c and a set z *)
    fun closed_is_truth_term hc =
      into_terms (E.term_of hc, allInE R.closed_are_plain hc, closed_absent (is_set [] F.n_) hc)
    fun turned no = case concl no of Node (_, _, [Node (_, _, [s, t])]) => notI (eq t s) (notE no (sym (assume (eq t s)))) | _ => wrong "turned"
    fun variable_is_truth_term hy =
      let val (plain_, no) = VL.listed_parts hy val v = variable (element hy)
      in into_terms (A.variable_term (VL.name_of_listed hy), Fr.over_clause R.plain 0 v [plain_],
           given [set_of hy] (#not_free (MKTDSSideConditions.prover [turned no, set_of hy]) F.n_ v)) end
    fun quotation_is_truth_term ht = closed_is_truth_term (MKTDSExtensionTrees.quotation_closed ht)

    (* ---- a function on lists of names, as a least class of pairs ----
       base: the value for the empty list; more (y, v): the value for (y, l) from the value v for l; set_more: |- isSet of it, from |- y in listed_names and
       |- isSet v *)
    type relation = {class_ : expr, closed : expr -> expr, base : expr, more : expr * expr -> expr, set_more : thm * thm -> thm}
    fun value_formula (s, y) = T.value_of (quotation (variable y), s, variable y)                       (* "the list s gives y the value y" *)
    fun known_more s (y, g) = sy "code_and" [value_formula (s, y), g]
    val term_relation : relation = {class_ = sy "listed_terms" [], closed = fn r => sy "isListedTermClosed" [r], base = A.pa_zero,
          more = fn (y, t) => VL.longer_list y t, set_more = VL.set_of_longer}
    val entry_code = R.over [] (sy "code_has_entry" [])            (* [WHY] by the lemma of each symbol: opened to the end the formula is very large *)
    val value_set_lemma =
      let val e = V "e" val sets = List.map set_ [vx, Var e, vs, vv] val u = T.value_at (vx, Var e, vs, vv)
      in allSetIs [x, e, s, v] (move set (sym (unfold [] u)) (is_set (set_of entry_code :: sets) (definiens (unfold [] u)))) end
    fun known_set ss (hy, sg) =                          (* |- isSet of the formula for (y, l), from |- isSet s, |- y in listed_names, |- isSet g *)
      let val q = set_of (number_closed hy)
          val sv = is_set [set_of hy] (variable (element hy))
          val th = at_all value_set_lemma [q, ss, is_set [] A.pa_zero, sv]
      in is_set [th, sg] (known_more (set_name ss) (element hy, set_name sg)) end
    fun known_relation ss : relation = let val s = set_name ss in {class_ = sy "known_values" [s], closed = fn r => sy "isKnownValueClosed" [r, s],
          base = oimp code_bot code_bot, more = known_more s, set_more = known_set ss} end
    fun in_ ({class_, ...} : relation) (l, v) = mem (pair l v) class_
    fun list_set hy sl = is_set [set_of hy, sl] (pair (element hy) (set_name sl))
    fun member_base (rel : relation) = let val u = pair zero (#base rel) in A.in_least (u, #class_ rel) (is_set [] u) (fn (cs, _) => hd cs) end
    fun member_more (rel : relation) hy (sl, sv) h =
      let val u = pair (pair (element hy) (set_name sl)) (#more rel (element hy, set_name sv))
      in A.in_least (u, #class_ rel) (is_set [list_set hy sl, #set_more rel (hy, sv)] u)
           (fn (cs, lift) => impE (at_all (List.last cs) [hy, sl, sv]) (lift h)) end
    (* |- all sets l, v. if (l, v) is in k, then p(l, v), for a least class k of pairs. clauses gets the class of the pairs in k with p, and says that it is
       closed; into makes a member of it from |- (l, v) in k and |- p(l, v), and out gives the two *)
    fun pairs_induction (k, closed_name) p clauses =
      let
        val (u, w) = (fresh (), fresh ())
        val spec = (u, w, conj (mem (pair (Var u) (Var w)) k) (p (Var u, Var w)))
        val whole = pairs_with (#1 spec) (#2 spec) (#3 spec)
        fun into sets st (h, th) = impE (#1 (in_pairs sets spec st)) (andI2 h th)
        fun out sets st h = let val both = impE (#2 (in_pairs sets spec st)) h in (andE1 both, andE2 both) end
        val ys = [fresh (), fresh (), fresh ()]
        val closed_ = close_def_with ys (closed_name whole) (clauses ys (whole, into, out))
        val m = assume (mem (pair vl vv) k)
      in allSetIs [l, v] (impI (concl m) (#2 (out [set_ vl, set_ vv] (vl, vv) (A.least_in m closed_)))) end
    (* step gets |- y in listed_names, |- isSet l, |- isSet v, |- (l, v) in the class and |- p(l, v) *)
    fun relation_induction (rel : relation) p base step =
      pairs_induction (#class_ rel, #closed rel) p (fn ys => fn (whole, into, out) =>
        let
          val (y', l', v') = (hd ys, List.nth (ys, 1), List.nth (ys, 2))
          val hy = assume (mem (Var y') names) val (sl, sv) = (set_ (Var l'), set_ (Var v'))
          val h = assume (mem (pair (Var l') (Var v')) whole)
          val (m, ih) = out [sl, sv] (Var l', Var v') h
          val (sl', sv') = (list_set hy sl, #set_more rel (hy, sv))
          val next = into [sl', sv'] (set_name sl', set_name sv') (member_more rel hy (sl, sv) m, step (hy, sl, sv, m, ih))
        in andI2 (into [is_set [] (#base rel)] (zero, #base rel) (member_base rel, base))
                 (allInI y' names (allSetIs [l', v'] (impI (concl h) next))) end)
    (* |- p(l, v), from this theorem, |- isSet l, |- isSet v and |- (l, v) in the class *)
    fun by_relation th (sl, sv) h = impE (at_all th [sl, sv]) h
    fun list_induction p base step = A.least_induction l (fn r => sy "isNameListClosed" [r], lists) p
          [fn _ => base, fn [(hy, _), (hl, SOME ih)] => step (hy, hl, ih) | _ => wrong "list_induction"]
    val empty_list = A.in_least (zero, lists) (is_set [] zero) (fn (cs, _) => hd cs)
    fun one_more (hy, hl) = A.in_least (pair (element hy) (element hl), lists) (is_set [set_of hy, set_of hl] (pair (element hy) (element hl)))
          (fn (cs, lift) => at_all (List.last cs) [hy, lift hl])
    val lists_are_trees = list_induction (fn u => mem u M.trees) (M.tree [] zero) (fn (hy, hl, h) => M.tree [name_tree hy, h] (pair (element hy) (element hl)))
    fun list_tree hl = allInE lists_are_trees hl

    (* ---- where a member comes from ---- *)
    fun nonempty sets e = case concl e of          (* |- Bot, from |- (s, t) = the empty set *)
        Node (_, _, [Node (_, _, [s, t]), _]) => notE (impE (at_with (List.map (is_set sets) [s, t]) [s, t] MKTDSSetFacts.pair_is_not_empty) (is_set sets s)) e
      | _ => wrong "nonempty"
    fun first_form rel (l, v) = conj (eq l zero) (eq v (#base rel))
    val (l1, v1, y0) = (V "l0", V "v0", V "y0")                (* [WHY] names that no term of a list has *)
    fun before_form (rel : relation) (y, l, v) (l', v') = conjs [set l', set v', eq l (pair y l'), eq v (#more rel (y, v')), in_ rel (l', v')]
    fun before_ rel (y, l, v) = ex l1 (ex v1 (before_form rel (y, l, v) (Var l1, Var v1)))
    fun next_form rel (l, v) = ex_in y0 names (before_ rel (Var y0, l, v))
    fun origin rel = relation_induction rel (fn lv => disj (first_form rel lv) (next_form rel lv))
          (orI1 (next_form rel (zero, #base rel)) (andI2 (refl zero) (refl (#base rel))))
          (fn (hy, sl, sv, h, _) =>
             let val (l', v') = (pair (element hy) (set_name sl), #more rel (element hy, set_name sv))
                 val th = andIs [sl, sv, refl l', refl v', h]
                 fun inner w = before_form rel (element hy, l', v') (set_name sl, w)
                 val th = exI l1 (ex v1 (before_form rel (element hy, l', v') (Var l1, Var v1))) (set_name sl) (exI v1 (inner (Var v1)) (set_name sv) th)
             in orI2 (first_form rel (l', v')) (exInI y0 (before_ rel (Var y0, l', v')) hy th) end)
    (* |- goal, by use for the case (y, l) of the origin of a member: use gets |- isSet l', |- isSet v', |- l = (y, l'), |- v = more(y, v') and |- (l', v')
       in the class; |- y in listed_names is its first argument *)
    fun with_origin rel (sl, sv) h on_empty on_next =
      let val th = by_relation (origin rel) (sl, sv) h
          val (p, q) = case concl th of Node (_, _, [p, q]) => (p, q) | _ => wrong "with_origin"
          val first = let val k = assume p in on_empty (andE1 k, andE2 k) end
          val next = members (assume q, fn (hy, k) => obtain k (fn (_, k) => obtain k (fn (_, k) => case parts 5 k of
                [s1, s2, e1, e2, m] => on_next hy (s1, s2, e1, e2, m) | _ => wrong "with_origin")))
      in orE2 th first next end
    fun value_at_empty rel sv h =            (* |- v = base, from |- (∅, v) in the class *)
      with_origin rel (is_set [] zero, sv) h (fn (_, e) => e) (fn hy => fn (s1, _, e, _, _) =>
        raa (eq (set_name sv) (#base rel)) (nonempty [set_of hy, s1] (sym e)))
    fun longer_parts hy sl e (s1 : thm) hy1 = pair_parts [set_of hy, sl, s1, set_of hy1] e       (* |- (y, l) = (y1, l1) *)
    (* the member for the list (y, l): use gets |- isSet v1, |- v = more(y, v1) and |- (l, v1) in the class *)
    fun value_at_longer (rel : relation) (hy, sl) sv h use =
      with_origin rel (list_set hy sl, sv) h
        (fn (e, _) => let val goal = use (sv, assume (eq (set_name sv) (#more rel (element hy, set_name sv))), assume (in_ rel (set_name sl, set_name sv)))
                      in raa (concl goal) (nonempty [set_of hy, sl] e) end)
        (fn hy1 => fn (s1, s2, e1, e2, m) =>
          let val (ey, el) = longer_parts hy sl e1 s1 hy1
          in use (s2, move (fn w => eq (set_name sv) (#more rel (w, set_name s2))) (sym ey) e2, move (fn w => in_ rel (w, set_name s2)) (sym el) m) end)
    (* |- v = v', for two members (l, v) and (l, v') *)
    fun values_are_unique rel =
      let
        val v' = V "v'"
        fun claim l = all_sets [v, v'] (imps [in_ rel (l, vv), in_ rel (l, Var v')] (eq vv (Var v')))
        fun case_ l body = let val (h, h') = (assume (in_ rel (l, vv)), assume (in_ rel (l, Var v')))
          in allSetIs [v, v'] (impIs [concl h, concl h'] (body ((set_ vv, h), (set_ (Var v'), h')))) end
      in list_induction claim
        (case_ zero (fn ((sv, h), (sv', h')) => trans (value_at_empty rel sv h) (sym (value_at_empty rel sv' h'))))
        (fn (hy, hl, ih) => case_ (pair (element hy) (element hl)) (fn ((sv, h), (sv', h')) =>
          value_at_longer rel (hy, set_of hl) sv h (fn (s1, e, m) => value_at_longer rel (hy, set_of hl) sv' h' (fn (s1', e', m') =>
            let val same = impEs (at_all ih [s1, s1']) [m, m']
            in trans e (trans (cong (fn w => #more rel (element hy, w)) same) (sym e')) end)))) end
    fun same_value rel hl (sv, h) (sv', h') = impEs (at_all (values_are_unique rel) [hl, sv, sv']) [h, h']

    (* ---- the names in a list ---- *)
    val occurrences = sy "name_occurrences" []
    fun occurs (z, l) = mem (pair z l) occurrences
    val (z', l') = (V "z1", V "l1")
    val occurrence_origin =          (* a name z in a list l: z is in listed_names, and l = (y, l1), where z = y or z is in l1 *)
      let
        fun form (w, l) (y, m) = conjs [mem y names, set m, eq l (pair y m), disj (eq w y) (occurs (w, m))]
        fun claim (w, l) = conj (mem w names) (ex z' (ex l' (form (w, l) (Var z', Var l'))))
        fun give (hw, (hy, sm), fact) =
          let val (w, y, m) = (element hw, element hy, set_name sm) val l = pair y m
          in andI2 hw (exI z' (ex l' (form (w, l) (Var z', Var l'))) y (exI l' (form (w, l) (y, Var l')) m (andIs [hy, sm, refl l, fact]))) end
      in pairs_induction (occurrences, fn r => sy "isOccurrenceClosed" [r]) claim (fn ys => fn (whole, into, out) =>
        let
          val (y', l', v') = (hd ys, List.nth (ys, 1), List.nth (ys, 2))
          val hy = assume (mem (Var y') names) val hl = assume (mem (Var l') lists)
          fun member sets i args lifted = let val u = pair (Var y') (pair (if i = 0 then Var y' else Var v') (Var l')) in
            A.in_least (u, occurrences) (is_set sets u) (fn (cs, lift) => let val th = at_all (List.nth (cs, i)) args
              in case lifted of SOME h => impE th (lift h) | NONE => th end) end
          val first = let val sets = [set_of hy, set_of hl] in into sets (Var y', pair (Var y') (Var l'))
                (member sets 0 [hy, hl] NONE, give (hy, (hy, set_of hl), orI1 (occurs (Var y', Var l')) (refl (Var y')))) end
          val hz = assume (mem (Var v') names) val (sy_, sl) = (set_ (Var y'), set_ (Var l')) val sets = [set_of hz, sy_, sl]
          val h = assume (mem (pair (Var y') (Var l')) whole)
          val (m, ih) = out sets (Var y', Var l') h
          val next = into sets (Var y', pair (Var v') (Var l')) (member sets 1 [hz, sy_, sl] (SOME m), give (andE1 ih, (hz, sl), orI2 (eq (Var y') (Var v')) m))
          (* the second clause quantifies over the name z before y and l *)
        in andI2 (allInI y' names (allInI l' lists first)) (allInI v' names (allSetIs [y', l'] (impI (concl h) next))) end) end
    fun origin_of sl h = impE (at_all occurrence_origin [set_of h, sl]) (A.out_of h)            (* h: |- z in names_in_list(l) *)
    fun name_is_listed sl h = andE1 (origin_of sl h)                                  (* |- z in listed_names *)
    fun no_name_in_empty h = obtain (andE2 (origin_of (is_set [] zero) h)) (fn (_, th) => obtain th (fn (_, th) => case parts 4 th of
          [hy, sm, e, _] => nonempty [set_of hy, sm] (sym e) | _ => wrong "no_name_in_empty"))
    fun into_names (sz, l) m = A.into_class (set_name sz, T.names_in l) sz (fn _ => m)
    fun name_in_longer (hy, sl) h =          (* |- z = y or z in names_in_list(l), from |- z in names_in_list((y, l)) *)
      let val (z, l) = (element h, set_name sl)
      in obtain (andE2 (origin_of (list_set hy sl) h)) (fn (_, th) => obtain th (fn (_, th) => case parts 4 th of
          [hy1, sm, e, th] =>
            let val (ey, el) = pair_parts [set_of hy, sl, sm, set_of hy1] e
                val th = move (fn w => disj (eq z w) (occurs (z, set_name sm))) (sym ey) th
                val th = move (fn w => disj (eq z (element hy)) (occurs (z, w))) (sym el) th
            in orE2 th (orI1 (mem z (T.names_in l)) (assume (eq z (element hy))))
                 (orI2 (eq z (element hy)) (into_names (set_of h, l) (assume (occurs (z, l))))) end
        | _ => wrong "name_in_longer")) end

    (* ---- the term of a list ---- *)
    fun list_term ht =                          (* |- t in truth_terms, from |- t in variable_lists *)
      let val (h1, h2) = MKTDSFormulaLevels.plain_term_parts (VL.term_of_list ht) in into_terms (h1, h2, VL.without_n ht) end
    val terms_of_lists =
      let
        fun is_list t = mem t VL.lists
        val th = relation_induction term_relation (is_list o #2) VL.empty_list (fn (hy, _, _, _, ht) => VL.one_more (hy, ht))
        val hl = assume (mem vl lists) val st = set_ vt
        val h = assume (T.is_term_of (vl, vt))
        val ht = by_relation th (set_of hl, st) h
      in allInI l lists (allSetI t (impI (concl h) (andI2 ht (list_term ht)))) end
    (* the names in l are names other than z, if z is not free in the term of l *)
    val terms_have_the_names =
      let
        val (z', w) = (V "z1", V "w1")
        fun apart_ l z = all_in w (T.names_in l) (neg (eq (Var w) z))
        fun claim (l, t) = all_set z' (imp (not_free (Var z') t) (apart_ l (Var z')))
        val sz = set_ (Var z')
        fun enter (l, t) prove = let val no = assume (not_free (Var z') t) val hw = assume (mem (Var w) (T.names_in l))
          in allSetI z' (impI (concl no) (allInI w (T.names_in l) (prove (no, hw)))) end
        val base = enter (zero, A.pa_zero) (fn (_, hw) => raa (neg (eq (Var w) (Var z'))) (no_name_in_empty hw))
        fun step (hy, sl, st, _, ih) = enter (pair (element hy) (set_name sl), VL.longer_list (element hy) (set_name st)) (fn (no, hw) =>
          let val (no_y, no_t) = VL.names_of_longer (hy, st, sz) no
          in orE2 (name_in_longer (hy, sl) hw) (move (fn u => neg (eq u (Var z'))) (sym (assume (eq (Var w) (element hy)))) (turned no_y))
               (allInE (impE (at_all ih [sz]) no_t) (assume (mem (Var w) (T.names_in (set_name sl))))) end)
        val th = relation_induction term_relation claim base step
        val hl = assume (mem vl lists) val (st, sc) = (set_ vt, set_ vc)
        val h = assume (T.is_term_of (vl, vt)) val hc = assume (T.uses_only (vc, vl))
        val no = assume (not_free (Var z') vt)
        val apart_z = impE (at_all (by_relation th (set_of hl, st) h) [sz]) no
        val (n, other) = (T.names_in vl, Fr.other_names (Var z'))
        val hw = assume (mem (Var w) n)
        val below = close_def_with [w] (sub n other) (allInI w n (Fr.other_member (VL.name_of_listed (name_is_listed (set_of hl) hw)) (allInE apart_z hw)))
        val hc' = at_all (impE (at [n, other] Fr.codes_over_more) below) [hc]
        val th = at_all (at_all Fr.unused_is_absent [sz]) [hc']
      in allInI l lists (allSetIs [t, c] (impIs [concl h, concl hc] (close_def_with [z'] (VL.covers vt vc) (allSetI z' (impI (concl no) th))))) end

    (* ---- a term for the list ---- *)
    val list_name_ = T.list_name
    val put_in_values =          (* k: the formula code_has_entry; q: a quotation. The formula for the longer list, from that for the shorter list *)
      let
        val k = V "k" val vk = Var k
        val hs = List.map assume [not_free list_name_ vk, not_free list_name_ vp, not_free F.n_ vs, neg (eq vy list_name_), A.substitution vf vg list_name_ vs]
        val sets = List.map set_ [vk, vp, vs, vy, vf, vg]
        fun whole (e, g) = sy "code_and" [sy "code_for_term" [vk, F.pa_pair (F.pa_pair vp e) (F.pa_pair A.pa_zero (variable vy))], g]
        val names_ = ["code_and", "code_neg", "code_for_term", "pa_pair"] @ A.language
        val (c, e) = (whole (T.list_, vg), whole (vs, vf))
        fun raw p = let val (q, _, _) = opened names_ p in q end
        fun raw_term u = case raw (eq u u) of Node (_, _, [v, _]) => v | _ => wrong "raw_term"
        val th = SP.substitution_theorem_with (List.take (hs, 4), [List.last hs]) sets list_name_ vs (raw_term c)
      in allSetIs [k, p, s, y, f, g] (impIs (List.map concl hs) (up_to names_ (A.substitution e c list_name_ vs) th)) end
    val known_values_by_substitution =
      let
        val hs = assume (mem vs terms_)
        val ss = set_of hs val s_list = set_of list_is_truth_term
        val (_, no_n, _) = terms_parts hs
        fun claim l = all_sets [g, f] (imps [T.knows T.list_ (l, vg), T.knows vs (l, vf)] (A.substitution vf vg list_name_ vs))
        val (sf, sg) = (set_ vf, set_ vg)
        val (r_list, r_s) = (known_relation s_list, known_relation ss)
        fun case_ l body = let val (h, h') = (assume (T.knows T.list_ (l, vg)), assume (T.knows vs (l, vf)))
          in allSetIs [g, f] (impIs [concl h, concl h'] (body ((sg, h), (sf, h')))) end
        fun moved (eg, ef) th = move (fn w => A.substitution w vg list_name_ vs) (sym ef)
              (move (fn w => A.substitution (definiens ef) w list_name_ vs) (sym eg) th)
        val truth_ = oimp code_bot code_bot
        val base = case_ zero (fn ((sg, h), (sf, h')) => moved (value_at_empty r_list sg h, value_at_empty r_s sf h')
              (given [ss] (A.substituted_with ([], []) [ss] truth_ truth_ list_name_ vs)))
        fun step (hy, hl, ih) = case_ (pair (element hy) (element hl)) (fn ((sg, h), (sf, h')) =>
          value_at_longer r_list (hy, set_of hl) sg h (fn (sg1, eg, m) => value_at_longer r_s (hy, set_of hl) sf h' (fn (sf1, ef, m') =>
            let
              val q = number_closed hy val sy_ = set_of hy
              val differ = notI (eq (element hy) list_name_) (notE (#2 (R.plain_name (#1 (VL.listed_parts hy))))
                    (move (fn w => mem w Fr.parameters) (sym (assume (eq (element hy) list_name_))) list_name_is_parameter))
              val th = impEs (at_all put_in_values [set_of entry_code, set_of q, ss, sy_, sf1, sg1])
                [no_parameter list_name_is_parameter entry_code, closed_absent (is_set [] list_name_) q, no_n, differ, impEs (at_all ih [sg1, sf1]) [m, m']]
              val (a, b) = (#more r_s (element hy, set_name sf1), #more r_list (element hy, set_name sg1))
            in moved (eg, ef) (up_to ["code_value_is"] (A.substitution a b list_name_ vs) th) end)))
      in MKTDSExtensionArithmetic.renamed_to T.known_values_by_substitution (list_induction (fn l => all_in s terms_ (claim l))
           (allInI s terms_ base) (fn (hy, hl, ih) => allInI s terms_ (step (hy, hl, allInE ih hs)))) end
  end
end;
