(* program/mktds/mktds_inner_polynomials.ML: the formula "x is the number of a polynomial", in a complete extension. Untrusted: every theorem is a value of
   MKTDSPedestal.thm. Choices: mktds_inner_polynomials.ML.dev.md.

   The polynomials are those of MKTDSPolynomials. There the powers x, x * x, ... and the pairs (w, s) of a power w and a sum s of terms a * w, a * (w * x), ...
   are the least classes closed under four rules. Here a finite set of numbers is right if each of its members comes from others of it by one of these rules. *)
use "mktds/mktds_extension_term_values.ML";
use "mktds/mktds_inner_proofs.ML";
use "mktds/mktds_polynomials.ML";
structure MKTDSInnerPolynomials =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure C = MKTDSTreeCodes
    structure F = MKTDSArithmeticFormulas
    structure R = MKTDSExtensionTruth
    structure O = MKTDSExtensionOrder
    open MKTDSExtensionArithmetic MKTDSExtensionRules MKTDSExtensionInversion MKTDSExtensionProofs MKTDSExtensionProvability MKTDSExtensionReflection
         MKTDSExtensionNumerals MKTDSExtensionNumeralSums MKTDSExtensionSets MKTDSExtensionAssignments
    val v = A.variable
    val (n_, a_, b_, c_) = (F.n_, F.a_, F.b_, F.c_)
    val [xn, xa, xb, xc] = List.map v [n_, a_, b_, c_]
    val (names1, names2) = (List.map V ["a", "b", "c"], List.map V ["a'", "b'", "c'"])
    val (points1, points2) = (List.map (point_of o Var) names1, List.map (point_of o Var) names2)
    fun as_set [h1, h2, h3] = (element h1, element h2, element h3) | as_set _ = raise MKTDS "as_set"
    val (set1, set2) = (as_set points1, as_set points2)
    val n = V "n" val vn = Var n val hn = point_of vn
    fun wrong s = raise MKTDS ("inner polynomials: " ^ s)
  in
    (* ---- the four rules ----
       written once for terms of PA and for points: f gives the term or point of a symbol of trees. Each rule has its number of variables, the entry that it
       makes, the entries that it needs, and what has to be the numeral of a number. An entry is (0, w) for a power w, and (1, (w, s)) for a pair. *)
    type language = {f : string -> expr list -> expr, pair : expr -> expr -> expr, zero : expr, one : expr}
    val in_terms : language = {f = number, pair = F.pa_pair, zero = A.pa_zero, one = A.succ A.pa_zero}
    val in_points : language = {f = symbol, pair = R.point_pair, zero = zero_, one = one_}
    val () = constructors := !constructors @ (if List.exists (fn c => c = "polynomial_variable") (!constructors) then [] else ["polynomial_variable"])
    val _ = C.tree_code (fn u => u) MKTDSPolynomials.variable_                                                     (* makes its symbols *)
    fun variable_in ({f, ...} : language) = f "polynomial_variable" []
    fun plus_in ({f, ...} : language) (s, t) = f "pa_plus" [s, t]
    fun times_in ({f, ...} : language) (s, t) = f "pa_times" [s, t]
    fun power_in ({pair, zero, ...} : language) w = pair zero w
    fun part_in ({pair, one, ...} : language) (w, s) = pair one (pair w s)
    fun next_in l w = times_in l (w, variable_in l)
    type rule = {names : string * string, variables : int, made : language -> expr list -> expr, needed : language -> expr list -> expr list,
         numerals : expr list -> (expr * expr) list}
    val rules : rule list =
      [{names = ("code_first_power_rule", "isFirstPowerIn"), variables = 0, made = fn l => fn _ => power_in l (variable_in l),
        needed = fn _ => fn _ => [], numerals = fn _ => []},
       {names = ("code_next_power_rule", "isNextPowerIn"), variables = 1, made = fn l => (fn [w] => power_in l (next_in l w) | _ => wrong "rule"),
        needed = fn l => List.map (power_in l), numerals = fn _ => []},
       {names = ("code_first_part_rule", "isFirstPartIn"), variables = 3,
        made = fn l => (fn [w, a, _] => part_in l (w, times_in l (a, w)) | _ => wrong "rule"),
        needed = fn l => fn ws => [power_in l (hd ws)], numerals = fn ws => [(List.nth (ws, 1), List.nth (ws, 2))]},
       {names = ("code_next_part_rule", "isNextPartIn"), variables = 4,
        made = fn l => (fn [w, s, b, _] => part_in l (w, plus_in l (s, times_in l (b, w))) | _ => wrong "rule"),
        needed = fn l => (fn ws => [power_in l (hd ws), part_in l (next_in l (hd ws), List.nth (ws, 1))]), numerals = fn ws =>
             [(List.nth (ws, 2), List.nth (ws, 3))]}]

    (* ---- the formulas ---- *)
    fun code_rule (r : rule) =
      let val ys = List.take ([F.v0, F.v1, F.v2, F.v3], #variables r) val us = List.map v ys
      in some_ ys (code_and_ (A.equal xn (#made r in_terms us) :: List.map (fn t => code_entry t (xa, xb, xc)) (#needed r in_terms us)
           @ List.map (fn (q, m) => code_numeral q m) (#numerals r us))) end
    val () = List.app (fn (r : rule) => define_term (#1 (#names r), [], code_rule r)) rules
    val () = List.app define_term
      [("code_formation_rule", [], code_or_ (List.map (fn (r : rule) => sy (#1 (#names r)) []) rules)),
       ("code_formation", [], A.forall n_ (oimp (code_entry xn (xa, xb, xc)) (sy "code_formation_rule" [])))]
    val () = constructors := !constructors @ List.map (fn (r : rule) => #1 (#names r)) rules @ ["code_formation_rule", "code_formation"]
    fun name_atom f names_ symbol = name_reading f [] (symbol, names_) (fn env => List.map (fn (x, _) => element (#2 (R.value_in env x))) names_)
    val abc_ = ListPair.zip ([a_, b_, c_], points1)
    (* the first rule speaks of no entry of the set *)
    val () = List.app (fn (r : rule) => name_atom (#1 (#names r)) ((n_, hn) :: (if #variables r = 0 then [] else abc_)) (#2 (#names r))) rules
    val () = name_atom "code_formation_rule" ((n_, hn) :: abc_) "isFormationStepIn"
    val () = name_atom "code_formation" abc_ "isFormationIn"
    (* the formula name(t) for a formula c with the one free variable own_, and the symbol form of what it says: for all own_, if own_ = t then c.
       [WHY] So what c says is one theorem. For c with t put into it each reading would go through all of c, and an induction reads its formula many times. *)
    val own_ = List.last F.more_names
    fun define_predicate (name, inside, form, c) =
      let
        val () = define_term (inside, [], c)
        val () = constructors := !constructors @ [inside]
        val () = define_form (form, ["h", "n"], #2 (F.sides (R.reading (R.environment_of [(own_, hn)]) c)))
        fun says n = sy form [vh_, n]
        val () = one_variable_atom (inside, own_, sy inside []) says
        val () = define_term (name, ["n'"], A.forall own_ (oimp (A.equal (v own_) (Var (V "n'"))) (sy inside [])))
        val () = constructors := !constructors @ [name]
      in MKTDSExtensionOpenFormulas.atom name (fn env => fn us => fn th =>
           let val q = #2 (F.sides th)
               val ht = MKTDSExtensionOpenFormulas.point_of_value env (hd us)
               val (h, h') = (assume q, assume (says (element ht)))
               val hz = new_point () val e = assume (eq (element hz) (element ht))
           in F.iff_trans th (iffI (impI q (impE (allInE h ht) (refl (element ht))))
                (impI (concl h') (renamed_to q (allInI (name_of hz) points (impI (concl e) (move says (sym e) h')))))) end) end
    val () = define_predicate ("code_is_formed", "code_formation_member", "isFormedIn",
          some_ [a_, b_, c_] (sy "code_and" [sy "code_formation" [], code_entry (v own_) (xa, xb, xc)]))
    fun step n (a, b, c) = sy "isFormationStepIn" [vh_, n, a, b, c]
    fun formation (a, b, c) = sy "isFormationIn" [vh_, a, b, c]
    fun formed n = sy "isFormedIn" [vh_, n]
    fun code_formed t = sy "code_is_formed" [t]

    (* ---- the rule that leads to a number ---- *)
    fun cut_with th f = impE (impI (concl th) (f (assume (concl th)))) th
    (* goal, from |- a rule leads to n: use gets the rule, the points for its variables, |- n = the entry made, |- what it needs *)
    fun by_step goal h use =
      let
        fun go [r] th = case_ r th
          | go (r :: rs) th = (case concl th of Node (_, _, [p, q]) => orE2 th (case_ r (assume p)) (go rs (assume q)) | _ => wrong "by_step")
          | go [] _ = wrong "by_step"
        and case_ (r : rule) th = cut_with th (fn th => with_points_ (#variables r) (opened_fresh th) (fn hs => fn th =>
              let val ths = parts (length (conjuncts (concl th))) th in use r hs (hd ths, tl ths) end))
      in go rules (opened_fresh h) end
    (* |- the rule i leads to n, from |- n = the entry made, |- what it needs *)
    fun step_by i hs (e, ths) set_ =
      let val goal = step (left_side e) set_
          fun own q = folded_ q (intro_ (body_of q) hs (fn q => renamed_to q (andIs (e :: ths))))
          fun at 0 q = (case q of Node ("Or", _, [q1, q2]) => orI1 q2 (own q1) | _ => own q)
            | at i q = (case q of Node (_, _, [q1, q2]) => orI2 q1 (at (i - 1) q2) | _ => wrong "step_by")
      in folded_ goal (at i (body_of goal)) end
    fun place_of (r : rule) = #1 (valOf (List.find (fn (_, r' : rule) => #variables r' = #variables r) (numbered rules))) - 1
    val z = V "z"
    fun includes old new = all_in z points (imp (entry (Var z) old) (entry (Var z) new))
    fun in_larger hs more e = case concl e of Node (_, _, _ :: u :: _) => impE (allInE more (point hs u)) e | _ => wrong "in_larger"
    val steps_grow =
      let val more = assume (includes set1 set2) val h = assume (step vn set1)
          fun larger hs th = case concl th of Node ("isEntryIn", _, _) => in_larger hs more th | _ => th
      in all_points (n :: names1 @ names2) (impIs [concl more, concl h] (by_step (step vn set2) h (fn r => fn hs => fn (e, ths) =>
           step_by (place_of r) hs (e, List.map (larger hs) ths) set2))) end

    (* ---- two sets joined, with one more entry ---- *)
    val triple = List.map V ["p'", "q'", "r'"]
    val new_set = as_set (List.map (point_of o Var) triple)
    fun alls_ xs p = List.foldr (fn (x, p) => all_in x points p) p xs
    val one_more_entry =
      let
        val (h1, h2) = (assume (formation set1), assume (formation set2))
        val leads = assume (alls_ triple (imps [includes set1 new_set, includes set2 new_set] (step vn new_set)))
        val [q_, u_, t_, y_] = [F.q_, F.u_, F.t_, F.y_]
        val env = in_env (abc_ @ ListPair.zip ([q_, u_, t_], points2) @ [(y_, hn)])
        val union_ = sets_by env (n_, code_or_ [code_entry xn (xa, xb, xc), code_entry xn (v q_, v u_, v t_), A.equal xn (v y_)])
        val (c1, c2) = (#3 set1, #3 set2)
        val w = sum vn (sum c1 c2)
        val hw = point [] w
        fun small part rest = most_intro (part, w) (point [] rest) (ring [] (sum part rest) w)
        val goal = somes_ triple (conj (formation new_set) (entry vn new_set))
        val th = with_points_ 2 (allInE union_ hw) (fn [hp, hq] => (fn all_ =>
          let
            val set3 = (element hp, element hq, w)
            fun entry_in hx (bound, own) =        (* own: |- one of the three; bound: |- x at most w *)
              folded_ (entry (element hx) set3) (andI2 bound (by [impE (allInE all_ hx) bound, own] (member_of (element hx) (element hp, element hq))))
            fun inclusion (set_, c, rest) =
              let val hz = new_point () val x = element hz val h = assume (entry x set_)
                  val bound = impEs (at_points O.most_most [hz, point [] c, hw]) [andE1 (open_def_with [] h), small c rest]
                  val or_ = disj (entry x set1) (disj (entry x set2) (eq x vn))
              in renamed_to (includes set_ set3) (allInI (name_of hz) points (impI (concl h) (entry_in hz (bound, by [h] or_)))) end
            val (i1, i2) = (inclusion (set1, c1, sum vn c2), inclusion (set2, c2, sum vn c1))
            val own_step = impEs (allInE (allInE (allInE leads hp) hq) hw) [i1, i2]
            val hx = new_point ()
            val x = element hx
            val hx_in = assume (entry x set3)
            val (bound, member_) = (andE1 (open_def_with [] hx_in), andE2 (open_def_with [] hx_in))
            fun from (h, set_, hs, i) = impEs (at_points steps_grow (hx :: hs @ [hp, hq, hw])) [i, impE (allInE (opened_fresh h) hx) (assume (entry x set_))]
            val th = orE2 (impE (iffE1 (impE (allInE all_ hx) bound)) member_) (from (h1, set1, points1, i1))
                  (orE2 (assume (disj (entry x set2) (eq x vn))) (from (h2, set2, points2, i2)) (move (fn w => step w set3) (sym (assume (eq x vn))) own_step))
            val right_ = folded_ (formation set3) (allInI (name_of hx) points (impI (concl hx_in) th))
            val own = entry_in hn (small vn (sum c1 c2), by [refl vn] (disj (entry vn set1) (disj (entry vn set2) (eq vn vn))))
          in intro_ goal [hp, hq, hw] (fn q => renamed_to q (andI2 right_ own)) end) | _ => wrong "one_more_entry")
      in all_points (n :: names1 @ names2) (impIs (List.map concl [h1, h2, leads]) th) end

    (* ---- the rules for the formula, and their inversion ---- *)
    fun with_formation h use = with_points_ 3 (opened_fresh h) (fn hs => fn th => use hs (andE1 th, andE2 th))
    fun formed_intro n hs (c, e) = let val p = formed n in folded_ p (intro_ (body_of p) hs (fn q => renamed_to q (andI2 c e))) end
    val no_entries =
      let val hx = new_point () val set_ = (one_, one_, zero_) val h = assume (entry (element hx) set_)
          val both = open_def_with [] h
          val at_0 = move (fn w => member_of w (one_, one_)) (impE (iffE1 (at_points MKTDSExtensionOrder.most_zero [hx])) (andE1 both)) (andE2 both)
          val h_one = point [] one_
      in ([h_one, h_one, zero_point],
           folded_ (formation set_) (allInI (name_of hx) points (impI (concl h) (raa (step (element hx) set_) (notE zero_is_out at_0))))) end
    (* for the variables of the rule: the entry made is formed, if the entries needed are, and the numerals are numerals *)
    val formed_by_rules = List.map (fn (i, r : rule) =>
      let
        val vs = List.take (leaves, #variables r)
        val us = List.map Var vs
        val hs = List.map point_of us
        val n0 = #made r in_points us
        val given_ = List.map (assume o formed) (#needed r in_points us)
        val others = List.map (fn (q, m) => assume (numeral q m)) (#numerals r us)
        fun build ((s1, c1), e1) ((s2, c2), e2) =
          let
            val (i1, i2) = (assume (includes (as_set s1) new_set), assume (includes (as_set s2) new_set))
            val own = step_by (i - 1) hs (refl n0, List.map (in_larger hs i1) e1 @ List.map (in_larger hs i2) e2 @ others) new_set
            val leads = List.foldr (fn (x, th) => allInI x points th) (impIs [concl i1, concl i2] own) triple
            val th = impEs (at_points one_more_entry (point hs n0 :: s1 @ s2)) [c1, c2, leads]
          in with_points_ 3 th (fn hs => fn th => formed_intro n0 hs (andE1 th, andE2 th)) end
        fun opened_ h use = with_formation h (fn hs => fn (c, e) => use ((hs, c), [e]))
        val none = (no_entries, [])
        val th = case given_ of
            [] => build none none | [h] => opened_ h (fn s => build s none) | [h, h'] => opened_ h (fn s => opened_ h' (fn s' => build s s')) | _ =>
                 wrong "formed_by_rules"
      in all_points vs (impIs (List.map concl (given_ @ others)) th) end) (numbered rules)
    (* goal, from |- n is formed: use gets the rule, the points for its variables, |- n = the entry made, and |- what it needs, where the entries are formed *)
    fun by_formation goal h use = with_formation h (fn hs => fn (c, e) =>
      let val n = (case concl e of Node (_, _, _ :: n :: _) => n | _ => wrong "by_formation")
          fun formed_ th = case concl th of Node ("isEntryIn", _, _ :: n :: _) => formed_intro n hs (c, th) | _ => th
      in by_step goal (impE (allInE (opened_fresh c) (point [] n)) e) (fn r => fn hs => fn (e, ths) => use r hs (e, List.map formed_ ths)) end)
  end
end;
