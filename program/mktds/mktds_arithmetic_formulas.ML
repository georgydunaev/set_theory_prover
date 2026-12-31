(* program/mktds/mktds_arithmetic_formulas.ML: what a given formula of PA with bounded quantifiers says about numerals. Untrusted: every
   theorem is a value of MKTDSPedestal.thm. Choices: mktds_selector_proofs.ML.dev.md.

   truth_of goes through a formula once and gives |- decided(c, s) and |- holds(c, s) <-> p, where p speaks of closed terms only. *)
use "mktds/mktds_arithmetic_truth.ML";
structure MKTDSArithmeticFormulas =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure K = MKTDSArithmeticBounds
    structure N = MKTDSArithmeticSets
    structure V = MKTDSMetalemmaVerifier
    structure C = MKTDSArithmeticSearch
    structure W = MKTDSArithmeticValues
    structure T = MKTDSArithmeticTruth
    val [k, l] = List.map MKTDSLanguage.V ["k", "l"]
    val [vk, vl] = List.map Var [k, l]
    val (numerals, names, shows, closes, environments, closed_terms) = (A.numerals, A.names, E.shows, W.closes, W.environments, E.closed_terms)
  in
    (* ---- fixed names for the variables of formulas ---- *)
    val [x_, z_, y_, n_, a_, b_, d_, q_, u_, v0, v1, v2, v3, v4, v5, c_, w_, t_, v6, v7, v8, v9, v10, x1, x2, x3, x4, x5] =
      let
        fun longer ts = List.concat (List.map (fn t => [bit0 t, bit1 t]) ts)
        val one_ = longer [zero]
        val two_ = longer one_
        val three_ = longer two_
      in zero :: one_ @ two_ @ three_ @ List.take (longer three_, 13) end
    val places = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10]       (* as many as the rule of judgements with the most variables has: run_step *)
    val more_names = [x1, x2, x3, x4, x5]        (* no formula of a rule has them: with x_, y_, z_, u_, w_ and t_ they are as many as the places *)
    val all_names = [x_, z_, y_, n_, a_, b_, d_, q_, u_, c_, w_, t_] @ places @ more_names
    val name_theorems = List.map (fn x => (x, C.name [] x)) all_names
    fun name_of x = #2 (valOf (List.find (fn (y, _) => y = x) name_theorems))
    val apart_ = ref [] : ((expr * expr) * thm) list ref
    fun apart x y = case List.find (fn (p, _) => p = (x, y)) (!apart_) of
        SOME (_, th) => th
      | NONE => let val th = MKTDSSideConditions.different x y in (apart_ := ((x, y), th) :: !apart_; th) end

    (* ---- codes, absent variables and closed terms, by one lemma for each symbol ---- *)
    val pa_pair_name = "pa_pair"
    fun pa_pair s t = sy pa_pair_name [s, t]
    val () = define_term (pa_pair_name, ["a", "b"], MKTDSArithmeticNumbers.code_pair va vb)
    val () = constructors := !constructors @ [pa_pair_name]
    val () = W.add_function (pa_pair_name, 2)
    val symbols = [("code_bot", 0), ("pa_zero", 0), ("pa_succ", 1), ("pa_plus", 2), ("pa_times", 2), ("pa_eq", 2), ("code_neg", 1), ("code_and", 2), ("code_or", 2),
                   (pa_pair_name, 2)]
    val opened_names = ["code_neg", "code_and", "code_or", pa_pair_name]
    (* [WHY] not a, b and y: the clauses of the class of codes bind them *)
    fun arguments n = List.map (fn s => Var (MKTDSLanguage.V s)) (List.take (["p", "q", "p'", "q'"], n))
    val symbol_lemmas = ref [] : (string * thm * thm) list ref
    (* how |- u in codes and |- NotFreeIn(z, u) are proved, from such theorems hs for the arguments; sets: |- isSet for z and these *)
    fun add_symbol (in_codes_, absent_) (f, n) =
      let
        val us = arguments n
        val u = sy f us
        val hs = List.map (fn v => assume (mem v V.codes)) us
        fun name (Var x) = x | name _ = raise MKTDS "add_symbol"
        val in_codes = List.foldr (fn (u, th) => allInI (name u) V.codes th) (in_codes_ hs u) us
        val no = List.map (fn v => assume (not_free vz v)) us
        val sets = List.map set_ (vz :: us)
      in symbol_lemmas := (f, in_codes, allSetIs (z :: List.map name us) (impIs (List.map concl no) (E.given sets (absent_ sets no u)))) :: !symbol_lemmas end
    fun opened_absent sets no u =
      let val raw = case #1 (opened (opened_names @ A.language) (not_free vz u)) of Node (_, _, [_, r]) => r | _ => raise MKTDS "raw"
      in up_to (opened_names @ A.language) (not_free vz u) (#not_free (MKTDSSideConditions.prover (no @ sets)) vz raw) end
    val () = List.app (add_symbol (C.code, opened_absent)) symbols
    fun lemma f = case List.find (fn (g, _, _) => g = f) (!symbol_lemmas) of SOME (_, th, th') => (th, th') | NONE => raise MKTDS ("formulas: no lemma for " ^ f)
    (* [WHY] with new names for its variables: a code put for the first variable may hold the second *)
    fun in_codes f = MKTDSArithmeticLaws.renamed (#1 (lemma f))
    (* |- u in codes; hs: such theorems for the parts that are not opened *)
    fun code_of hs u =
      case List.find (fn h => A.element h = u) hs of
        SOME h => h
      | NONE => (case u of
          Node ("code_var", _, [x]) => C.code [name_of x] u
        | Node (f, _, us) => List.foldl (fn (v, th) => allInE th (code_of hs v)) (in_codes f) us
        | _ => raise MKTDS "code_of")
    (* |- NotFreeIn(x, u); hs: such theorems for the parts, sets: |- isSet for these *)
    fun absent_of sets hs x u =
      case List.find (fn h => concl h = not_free x u) hs of
        SOME h => h
      | NONE => (case u of
          Node ("code_var", _, [y]) => #not_free (MKTDSSideConditions.prover [apart x y]) x u
        | Node (f, _, us) => impEs (at_with (List.map (is_set sets) (x :: us)) (x :: us) (#2 (lemma f))) (List.map (absent_of sets hs x) us)
        | _ => raise MKTDS "absent_of")
    val pair_closed =
      let val (ha, hb) = (assume (mem va closed_terms), assume (mem vb closed_terms))
      in allInI a closed_terms (allInI b closed_terms (up_to [pa_pair_name] (mem (pa_pair va vb) closed_terms) (MKTDSArithmeticLaws.closed [ha, hb] (MKTDSArithmeticNumbers.code_pair va vb)))) end
    val closed_lemmas = ref [(pa_pair_name, pair_closed)]
    fun closed_of hs u =
      case List.find (fn h => A.element h = u) hs of
        SOME h => h
      | NONE => (case u of
          Node ("pa_zero", _, _) => E.zero_closed
        | Node ("pa_succ", _, [s]) => E.succ_closed (closed_of hs s)
        | Node ("pa_plus", _, [s, t]) => E.plus_closed (closed_of hs s) (closed_of hs t)
        | Node ("pa_times", _, [s, t]) => E.times_closed (closed_of hs s) (closed_of hs t)
        | Node (f, _, us) => (case List.find (fn (g, _) => g = f) (!closed_lemmas) of
              SOME (_, th) => List.foldl (fn (u, th) => allInE th (closed_of hs u)) (MKTDSArithmeticLaws.renamed th) us | NONE => raise MKTDS ("closed_of: " ^ f))
        | _ => raise MKTDS "closed_of")

    (* ---- bounded quantifiers in codes ---- *)
    val (bounded_all, bounded_ex) = ("bounded_all", "bounded_ex")
    val quantifier_lemmas =
      List.map (fn f =>
        let
          (* [WHY] not a and b: the clauses of the class of codes bind them *)
          val [p, q] = List.map MKTDSLanguage.V ["p", "q"]
          val [vp, vq] = List.map Var [p, q]
          val u = sy f [vy, vz, vp, vq]
          val (hy, hz, ha, hb) = (assume (mem vy names), assume (mem vz names), assume (mem vp V.codes), assume (mem vq V.codes))
          val in_codes = allInI y names (allInI z names (allInI p V.codes (allInI q V.codes (C.code [hy, hz, ha, hb] u))))
          fun absent facts x = let val sets = List.map set_ ((if x = vz then [] else [vx]) @ [vy, vz, vp, vq]) in E.given sets
            (let val opened_ = [bounded_all, bounded_ex] @ opened_names @ A.language
                 val raw = case #1 (opened opened_ (not_free x u)) of Node (_, _, [_, r]) => r | _ => raise MKTDS "raw"
             in up_to opened_ (not_free x u) (#not_free (MKTDSSideConditions.prover (facts @ sets)) x raw) end) end
          val own = allSetIs [y, z, p, q] (impI (neg (eq vy vz)) (absent [assume (neg (eq vy vz))] vz))
          val hs = List.map assume [neg (eq vx vy), neg (eq vx vz), not_free vx vp, not_free vx vq]
          val other = allSetIs [x, y, z, p, q] (impIs (List.map concl hs) (absent hs vx))
        in (f, (in_codes, own, other)) end) [bounded_all, bounded_ex]
    fun quantifier_lemma f = #2 (valOf (List.find (fn (g, _) => g = f) quantifier_lemmas))

    (* ---- formulas ----
       Known(c, facts, th): a code c with |- c in codes and |- NotFreeIn(z_, c), and for an environment the theorem that truth_of is to give *)
    (* places: |- s in environments(x) for the names x with no value yet; values: |- closes u c s and |- u in closed_terms for names and unknown
       codes c; codes and absent: |- c in codes and |- NotFreeIn(z_, c) for these unknown codes *)
    type environment = {s : expr, places : thm list, values : (thm * thm) list, sets : thm list, codes : thm list, absent : thm list}
    datatype form =
        Equal of expr * expr | Not of form | And of form * form | Or of form * form
      | All of expr * expr * form | Some of expr * expr * form                       (* the variable, and the variable that is the bound *)
      | Known of expr * thm * thm * (environment -> thm)
    val variable = A.variable
    fun code form =
      case form of
        Equal (u, v) => A.equal u v | Not p => oneg (code p) | And (p, q) => sy "code_and" [code p, code q] | Or (p, q) => sy "code_or" [code p, code q]
      | All (x, t, p) => sy bounded_all [x, z_, variable t, code p] | Some (x, t, p) => sy bounded_ex [x, z_, variable t, code p]
      | Known (c, _, _, _) => c
    (* |- the code is in codes; hs: for the parts of terms that are not opened *)
    fun form_code hs form =
      let fun two f (p, q) = allInE (allInE (in_codes f) (form_code hs p)) (form_code hs q)
          fun quantified f (x, t, p) = allInE (allInE (allInE (allInE (MKTDSArithmeticLaws.renamed (#1 (quantifier_lemma f))) (name_of x)) (name_of z_)) (code_of hs (variable t))) (form_code hs p)
      in case form of
           Equal (u, v) => code_of hs (A.equal u v)
         | Not p => allInE (#1 (lemma "code_neg")) (form_code hs p)
         | And p => two "code_and" p | Or p => two "code_or" p
         | All p => quantified bounded_all p | Some p => quantified bounded_ex p
         | Known (_, th, _, _) => th end
    (* |- NotFreeIn(x, code): for x = z_, or for a name x that is bound nowhere in the formula; hs: for the parts of terms, sets: |- isSet for these *)
    fun form_absent sets hs x form =
      let
        fun use th us ths = impEs (at_with (List.map (is_set sets) us) us th) ths
        fun two f (p, q) = use (#2 (lemma f)) [x, code p, code q] [form_absent sets hs x p, form_absent sets hs x q]
        fun quantified f (y, t, p) =
          if x = z_ then use (#2 (quantifier_lemma f)) [y, z_, variable t, code p] [apart y z_]
          else use (#3 (quantifier_lemma f)) [x, y, z_, variable t, code p] [apart x y, apart x z_, absent_of sets [] x (variable t), form_absent sets hs x p]
      in case form of
           Equal (u, v) => absent_of sets hs x (A.equal u v)
         | Not p => use (#2 (lemma "code_neg")) [x, code p] [form_absent sets hs x p]
         | And p => two "code_and" p | Or p => two "code_or" p
         | All p => quantified bounded_all p | Some p => quantified bounded_ex p
         | Known (_, _, th, _) => if x = z_ then th else absent_of sets hs x (code form) end

    (* ---- environments ---- *)
    fun place_of h = case concl h of Node (_, _, [_, Node (_, _, [x])]) => x | _ => raise MKTDS "place_of"
    fun place ({places, ...} : environment) x = case List.find (fn h => place_of h = x) places of SOME h => h | NONE => raise MKTDS "no place"
    (* the environment with the numeral of hk for the name x *)
    fun extended (env as {s, places, values, sets, codes, absent} : environment) (x, hk) =
      let
        val hx = name_of x
        val k = A.element hk
        val own = place env x
        val ss = A.member_set own
        val sk = A.member_set hk
        fun stays (h, hc) =
          let val (c, _, e) = W.ends h
          in (impEs (at_with [is_set sets c, ss] [c, s, e, x, k] W.closing_stays) [hc, hx, hk, h], hc) end
      in {s = W.entry x k s, places = List.mapPartial (fn h => let val y = place_of h in if y = x then NONE else SOME (W.longer y (hx, hk, h) (apart x y)) end) places,
          values = (allInE (allInE (allInE W.closing_variable hx) hk) own, E.closed_numeral hk) :: List.map stays values, sets = sk :: sets, codes = codes, absent = absent} end
    fun value_of ({values, ...} : environment) c = case List.find (fn (h, _) => #1 (W.ends h) = c) values of
        SOME p => p | NONE => raise MKTDS "value_of: a variable without a value"
    (* |- closes u' u s and |- u' in closed_terms *)
    fun closed_code (env as {places, values, sets, ...} : environment) u =
      let val h = W.closing_of places sets (List.map #1 values) u
      in (h, closed_of (List.map #2 values) (#3 (W.ends h))) end

    (* ---- congruence for <-> ---- *)
    fun iff_trans th1 th2 = case (concl th1, concl th2) of (Node (_, _, [p, _]), Node (_, _, [_, r])) =>
        iffI (impI p (impE (iffE1 th2) (impE (iffE1 th1) (assume p)))) (impI r (impE (iffE2 th1) (impE (iffE2 th2) (assume r)))) | _ => raise MKTDS "iff_trans"
    fun sides th = case concl th of Node (_, _, [p, q]) => (p, q) | _ => raise MKTDS "sides"
    fun iff_not th = let val (p, q) = sides th
      in iffI (impI (neg p) (notI q (notE (assume (neg p)) (impE (iffE2 th) (assume q))))) (impI (neg q) (notI p (notE (assume (neg q)) (impE (iffE1 th) (assume p))))) end
    fun iff_and (th1, th2) =
      let val ((p, p'), (q, q')) = (sides th1, sides th2)
          fun way (a, b) (f, g) = let val h = assume (conj a b) in impI (conj a b) (andI2 (impE f (andE1 h)) (impE g (andE2 h))) end
      in iffI (way (p, q) (iffE1 th1, iffE1 th2)) (way (p', q') (iffE2 th1, iffE2 th2)) end
    fun iff_or (th1, th2) =
      let val ((p, p'), (q, q')) = (sides th1, sides th2)
          fun way (a, b, a', b') (f, g) = impI (disj a b) (orE2 (assume (disj a b)) (orI1 b' (impE f (assume a))) (orI2 a' (impE g (assume b))))
      in iffI (way (p, q, p', q') (iffE1 th1, iffE1 th2)) (way (p', q', p, q) (iffE2 th1, iffE2 th2)) end

    (* ---- |- decided(c, s) and (holds(c, s) <-> p) ---- *)
    fun known th k = let val (d, i) = (andE1 th, andE2 th) in andI2 d (iff_trans i k) end
    fun truth_of (env as {s, places, sets, codes, absent, ...} : environment) form =
      let
        val somewhere = hd places
        fun in_env th us hs = T.at_env sets somewhere th us hs
        fun two th iff_ (p, q) =
          let val (t1, t2) = (truth_of env p, truth_of env q)
          in known (in_env th [code p, code q] [andE1 t1, andE1 t2]) (iff_ (andE2 t1, andE2 t2)) end
        fun quantified th (x, t, p) =
          let
            val k' = fresh ()
            val hk = assume (mem (Var k') numerals)
            val env' = extended env (x, hk)
            val inner = truth_of env' p
            val c = code p
            val (ht, hb) = value_of env (variable t)
            val v = #3 (W.ends ht)
            val below = T.below (Var k') v
            val all_ = close_def_with [k', l] (sy "decidedUpTo" [c, x, v, s]) (allInI k' numerals (impI below (andE1 inner)))
            val place_x = place env x
            val auxiliary = close_def_with [] (K.auxiliary z_ x c) (andIs [name_of x, name_of z_, apart x z_, form_code codes p, form_absent sets absent z_ p])
            val able = close_def_with [] (sy "canBound" [x, z_, s, c, variable t, v]) (andIs [auxiliary, place_x, place env z_, hb, ht, all_])
            val out = impE (at_with [is_set [] (variable t)] [x, z_, s, c, variable t, v] th) able
          in (out, k', hk, below, andE2 inner) end
      in case form of
           Equal (u, v) =>
             let val ((h1, c1), (h2, c2)) = (closed_code env u, closed_code env v)
                 val y = place_of somewhere
                 val th = at_with (List.map (is_set sets) [u, v]) [u, v] (allInE (at_with [is_set [] y] [y] T.equation_is_decided) somewhere)
             in impEs (allInE (allInE th c1) c2) [h1, h2] end
         | Not p => let val t1 = truth_of env p in known (in_env T.negation_is_decided [code p] [andE1 t1]) (iff_not (andE2 t1)) end
         | And p => two T.conjunction_is_decided iff_and p
         | Or p => two T.disjunction_is_decided iff_or p
         | Some p =>
             let val (out, k', hk, below, i) = quantified T.bounded_some_is_decided p
                 val q = #2 (sides i)
                 (* e1 comes from the theorem, with its own bound variable *)
                 val (e1, e2) = (#2 (sides (andE2 out)), ex_in k' numerals (conj below q))
                 fun body e = case e of Node (_, [x], [_, p]) => (x, p) | _ => raise MKTDS "truth_of"
                 fun way (f, e, e') = impI e (obtain (assume e) (fn (w, th) =>
                       let val f' = allE (Var w) (allI k' (impI (concl hk) f))
                           val (x, p) = body e'
                       in exInI x p (andE1 th) (andI2 (andE1 (andE2 th)) (impE (impE f' (andE1 th)) (andE2 (andE2 th)))) end))
             in known out (iffI (way (iffE1 i, e1, e2)) (way (iffE2 i, e2, e1))) end
         | All p =>
             let val (out, k', hk, below, i) = quantified T.bounded_all_is_decided p
                 val (a1, a2) = (#2 (sides (andE2 out)), all_in k' numerals (imp below (#2 (sides i))))
                 fun way (f, a, a') = impI a
                   (let
                      val (x, below') = case a' of Node (_, [x], [_, Node (_, _, [p, _])]) => (x, p) | _ => raise MKTDS "truth_of"
                      val hx = assume (mem (Var x) numerals)
                      val f' = impE (allE (Var x) (allI k' (impI (concl hk) f))) hx
                    in allInI x numerals (impI below' (impE f' (impE (allInE (assume a) hx) (assume below')))) end)
             in known out (iffI (way (iffE1 i, a1, a2)) (way (iffE2 i, a2, a1))) end
         | Known (_, _, _, th) => th env end
  end
end;
