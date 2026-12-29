(* program/mktds/mktds_rule_formulas.ML: a formula of PA for each rule. Load after mktds_tree_codes.ML. Untrusted: every theorem is a value of
   MKTDSPedestal.thm. Choices: mktds_selector_proofs.ML.dev.md.

   Numerals a and b name a finite set of numbers, as in namesSet. The formula of a rule has the free variables n_, a_ and b_, and says: n is the
   number of the conclusion for some values of the variables of the rule, and the numbers of the premises are less than n and in the set. *)
structure MKTDSRuleFormulas =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSJudgements
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure L = MKTDSArithmeticLaws
    structure N = MKTDSArithmeticSets
    structure M = MKTDSArithmeticNumbers
    structure O = MKTDSTreeOrder
    structure F = MKTDSArithmeticFormulas
    structure T = MKTDSArithmeticTruth
    structure W = MKTDSArithmeticValues
    structure C = MKTDSTreeCodes
    structure R = MKTDSJudgementRules
    structure V' = MKTDSMetalemmaVerifier
    val [k, l, n, p, q] = List.map V ["k", "l", "n", "p", "q"]
    val [vk, vl, vn, vp, vq] = List.map Var [k, l, n, p, q]
    val (succ, plus, times, numerals, shows, closed_terms) = (A.succ, A.plus, A.times, A.numerals, E.shows, E.closed_terms)
    fun move f e th = let val z = fresh () in impE (replace z (f (Var z)) e) th end
    fun is s t = shows (A.equal s t)
    fun members (th, k) = obtain th (fn (_, h) => k (andE1 h, andE2 h))
    fun not_free x c = sy "NotFreeIn" [x, c]
    val variable = A.variable
    fun holds c s = sy "holds" [c, s]
    fun decided c s = sy "decided" [c, s]
  in
    (* ---- "p is less than n, and in the set" ---- *)
    val () = define_form ("isChecked", ["p", "n", "a", "b"], conj (O.less vp vn) (N.member_divides vp (va, vb)))
    fun checked p n a b = sy "isChecked" [p, n, a, b]
    (* |- k is at most t, from |- k in numerals, |- w in closed_terms and PA |- k + w = t *)
    fun below_by hs (hk, t) (hw, e) = members (allInE E.closed_terms_have_values hw, fn (hl, e1) =>
      let val k = A.element hk val hs = E.closed_numeral hk :: E.closed_numeral hl :: hw :: hs
      in exInI l (is (plus k vl) t) hl (L.chain hs [L.symmetric hs (L.rewritten hs [e1] (plus k (A.element hw))), e]) end)
    fun some_less p n a = ex_in k numerals (conj (T.below vk n) (is (plus p (succ vk)) n))
    fun some_factor p a b = ex_in k numerals (conj (T.below vk a) (is (times (N.member_modulus p b) vk) a))
    (* from |- p is in the set of a and b: use gets a numeral k, |- k is at most a, and |- PA proves modulus * k = a; hs: for p, a and b *)
    fun numeral_factor hs (p, a, b) h use = members (open_def_with [fresh ()] h, fn (hl, e) => members (allInE E.closed_terms_have_values hl, fn (hk, e1) =>
      let
        val (l', k') = (A.element hl, A.element hk)
        val hs = hl :: E.closed_numeral hk :: hs
        val m = N.member_modulus p b
        val e2 = L.chain hs [L.symmetric hs (L.rewritten hs [e1] (times m l')), e]
        val w = times (times (succ p) b) k'
      in use (hk, below_by hs (hk, a) (L.closed hs w, L.chain hs [L.calculate hs (plus k' w) (times m k'), e2]), e2) end))
    val checked_meaning =
      let
        val given_ = [mem vp closed_terms, mem vn closed_terms, mem va closed_terms, mem vb closed_terms]
        val hs = List.map assume given_
        val hk = assume (mem vk numerals)
        val hs' = E.closed_numeral hk :: hs
        val some = conj (some_less vp vn va) (some_factor vp va vb)
        fun value h use = members (allInE E.closed_terms_have_values h, use)
        val out =
          let val h = assume some
          in members (andE1 h, fn (h1, e1) => members (andE2 h, fn (h2, e2) =>
               close_def_with [] (checked vp vn va vb)
                 (andI2 (close_def_with [l] (O.less vp vn) (exInI l (is (plus vp (succ vl)) vn) (E.closed_numeral h1) (andE2 e1)))
                        (N.divides_intro (E.closed_numeral h2 :: hs) (N.member_modulus vp vb, va) (A.element h2) (andE2 e2))))) end
        val back =
          let
            val h = open_def_with [] (assume (checked vp vn va vb))
            val first = members (open_def_with [l] (andE1 h), fn (hl, e) => value hl (fn (hk, e1) =>
              let
                val (l', k') = (A.element hl, A.element hk)
                val hs = hl :: E.closed_numeral hk :: hs
                val e2 = L.chain hs [L.symmetric hs (L.rewritten hs [e1] (plus vp (succ l'))), e]
                val w = succ vp
              in exInI k (conj (T.below vk vn) (is (plus vp (succ vk)) vn)) hk
                   (andI2 (below_by hs (hk, vn) (L.closed hs w, L.chain hs [L.calculate hs (plus k' w) (plus vp (succ k')), e2])) e2) end))
            val second = numeral_factor hs (vp, va, vb) (andE2 h) (fn (hk, small, e) =>
              exInI k (conj (T.below vk va) (is (times (N.member_modulus vp vb) vk) va)) hk (andI2 small e))
          in andI2 first second end
      in allIs [p, n, a, b] (impIs given_ (iffI (impI some out) (impI (checked vp vn va vb) back))) end

    val checked_form = fn p =>
      let open MKTDSArithmeticFormulas
      in And (Some (d_, n_, Equal (plus p (succ (variable d_)), variable n_)), Some (q_, a_, Equal (times (N.member_modulus p (variable b_)) (variable q_), variable a_))) end
    val () = define_term ("code_checked", ["p"], F.code (checked_form vp))
    val () = constructors := !constructors @ ["code_checked"]
    fun code_checked p = sy "code_checked" [p]

    (* ---- environments ----
       isCheckingEnvironment(s, n, a, b): s has the numerals n, a, b for n_, a_, b_, and no value for the names that the formulas bind *)
    fun open_places bound s = List.map (fn x => mem s (W.environments x)) bound
    val () = define_form ("hasNumerals", ["s", "n", "a", "b"], conjs [mem vn numerals, mem va numerals, mem vb numerals,
        W.closes vn (variable F.n_) vs, W.closes va (variable F.a_) vs, W.closes vb (variable F.b_) vs])
    val inner_names = [F.z_, F.d_, F.q_]
    val rule_names = inner_names @ F.places
    val () = define_form ("isCheckingEnvironment", ["s", "n", "a", "b"], conjs (open_places inner_names vs @ [sy "hasNumerals" [vs, vn, va, vb]]))
    val () = define_form ("isRuleEnvironment", ["s", "n", "a", "b"], conjs (open_places F.places vs @ [sy "isCheckingEnvironment" [vs, vn, va, vb]]))
    (* the theorems of an environment: for the names inner_names or rule_names, in this order, then the six of hasNumerals *)
    fun opened_environment h =
      let
        fun last hs = List.last hs fun front hs = List.take (hs, length hs - 1)
      in case concl h of
          Node ("isRuleEnvironment", _, _) =>
            let val hs = parts (length F.places + 1) (open_def_with [] h) val inner = opened_environment (last hs)
                val m = length inner_names
            in List.take (inner, m) @ front hs @ List.drop (inner, m) end
        | _ => let val hs = parts (length inner_names + 1) (open_def_with [] h) in front hs @ parts 6 (open_def_with [] (last hs)) end end
    fun environment_of bound h : F.environment =
      let
        val s = case concl h of Node (_, _, s :: _) => s | _ => raise MKTDS "environment_of"
        val m = length bound
        val th = opened_environment h
        val numbers = List.take (List.drop (th, m), 3)
      in {s = s, places = List.take (th, m), values = ListPair.zip (List.drop (th, m + 3), List.map E.closed_numeral numbers),
          sets = List.map A.member_set (hd th :: numbers), codes = [], absent = []} end
    fun numerals_of bound h = List.take (List.drop (opened_environment h, length bound), 3)
    (* |- isCheckingEnvironment for a longer environment; numbers: |- n, a, b in numerals *)
    fun checking_environment (env as {s, ...} : F.environment) numbers =
      close_def_with [] (sy "isCheckingEnvironment" (s :: List.map A.element numbers))
        (andIs (List.map (F.place env) inner_names @
           [close_def_with [] (sy "hasNumerals" (s :: List.map A.element numbers))
              (andIs (numbers @ List.map (fn x => #1 (F.value_of env (variable x))) [F.n_, F.a_, F.b_]))]))

    (* for an unknown code p with the value q: "p is less than n, and in the set" is decided, and holds as it should *)
    val checked_is_decided =
      let
        val h = assume (sy "isCheckingEnvironment" [vs, vn, va, vb])
        val (hp, no, hq, h1) = (assume (mem vp V'.codes), assume (not_free F.z_ vp), assume (mem vq closed_terms), assume (W.closes vq vp vs))
        val {s, places, values, sets, ...} = environment_of inner_names h
        val env = {s = s, places = places, values = (h1, hq) :: values, sets = A.member_set hp :: A.member_set hq :: sets, codes = [hp], absent = [no]}
        val th = F.truth_of env (checked_form vp)
        val numbers = List.map E.closed_numeral (numerals_of inner_names h)
        val meaning = impEs (at_with [] [vq, vn, va, vb] checked_meaning) (hq :: numbers)
        (* the bound variables of the two statements have other names *)
        val (d, i) = (andE1 th, andE2 th)
        val (h', psi) = F.sides i
        val (some, own) = F.sides meaning
        fun renamed_ goal th = let fun one target th = obtain th (fn (_, h) => case target of
                Node (_, [x], [_, p]) => exInI x p (andE1 h) (andE2 h) | _ => raise MKTDS "renamed_")
              in case goal of Node (_, _, [g1, g2]) => andI2 (one g1 (andE1 th)) (one g2 (andE2 th)) | _ => raise MKTDS "renamed_" end
        val same = iffI (impI psi (renamed_ some (assume psi))) (impI some (renamed_ psi (assume some)))
        val whole = andI2 d (F.iff_trans i (F.iff_trans same meaning))
        val u = code_checked vp
        fun says u = conj (decided u vs) (iff (holds u vs) own)
      in allIs [MKTDSProofCodes.s, p, q, n, a, b] (impIs (List.map concl [h, hp, no, hq, h1]) (up_to ["code_checked"] (says u) whole)) end
    val hp = assume (mem vp V'.codes)
    val opened_checked = fn q => fn th => up_to ["code_checked"] q th
    val checked_code = allInI p V'.codes (opened_checked (mem (code_checked vp) V'.codes) (F.form_code [hp] (checked_form vp)))
    val checked_absent = allInI p V'.codes (opened_checked (not_free F.z_ (code_checked vp)) (F.form_absent [A.member_set hp] [] F.z_ (checked_form vp)))

    (* ---- the formulas of the rules ---- *)
    fun tree_of u : judgement = ("says_tree", [u])
    val leaves = List.tabulate (6, fn i => Var (V ("v" ^ Int.toString i)))
    fun place_of u = let fun at (v :: vs, x :: xs) = if v = u then x else at (vs, xs) | at _ = raise MKTDS "place_of" in at (leaves, F.places) end
    fun leaf u = variable (place_of u)
    (* the atom "p is less than n, and in the set" for a term p; numbers: |- n, a, b in numerals *)
    fun known_premise numbers p =
      let val hc = F.code_of [] p
      in F.Known (code_checked p, allInE checked_code hc, allInE checked_absent hc, fn env =>
           let val (h, hq) = F.closed_code env p
           in impEs (at_with [] ([#s env, p, A.element hq] @ List.map A.element numbers) checked_is_decided)
                [checking_environment env numbers, hc, F.absent_of [] [] F.z_ p, hq, h] end) end
    fun conjunction [p] = p | conjunction (p :: ps) = F.And (p, conjunction ps) | conjunction [] = raise MKTDS "conjunction"
    fun rule_form numbers ({n, conclusion, premises, apart, ...} : rule) =
      let
        val us = List.take (leaves, n)
        fun code_ j = C.tree_code leaf (says j)
        val body = conjunction (F.Equal (variable F.n_, code_ (conclusion us)) ::
          List.map (known_premise numbers o code_ o tree_of) us @
          List.map (fn (u, v) => F.Not (F.Equal (leaf u, leaf v))) (apart us) @
          List.map (known_premise numbers o code_) (premises us))
      in List.foldr (fn (x, p) => F.Some (x, F.n_, p)) body (List.take (F.places, n)) end
    (* ---- shorter codes ----
       [WHY] A statement has at most 160 symbols, and the code of a rule had up to 668. code_place_i is a variable, code_some_i(p) is "for some
       v_i up to n, p", and code_some_trees_m(e, p) is "for some v_0, ..., v_(m-1) up to n: e, each v_i is the number of a tree, and p". *)
    val numbered = ListPair.zip (List.tabulate (6, Int.toString), F.places)
    val () = List.app (fn (i, x) => define_term ("code_place_" ^ i, [], variable x)) (("n", F.n_) :: numbered)
    val () = List.app (fn (i, x) => define_term ("code_some_" ^ i, ["p"], sy F.bounded_ex [x, F.z_, variable F.n_, vp])) numbered
    fun short u =
      let fun named [] = NONE | named ((i, x) :: rest) = if u = variable x then SOME (sy ("code_place_" ^ i) []) else named rest
          fun some [] = NONE
            | some ((i, x) :: rest) = (case u of
                Node (f, _, [y, z, t, p]) => if f = F.bounded_ex andalso y = x andalso z = F.z_ andalso t = variable F.n_
                                             then SOME (sy ("code_some_" ^ i) [short p]) else some rest
              | _ => NONE)
      in case named (("n", F.n_) :: numbered) of
           SOME v => v
         | NONE => (case some numbered of SOME v => v | NONE => (case u of Node (f, xs, us) => Node (f, xs, List.map short us) | _ => u)) end
    fun conjunction_code ps = List.foldr (fn (p, NONE) => SOME p | (p, SOME q) => SOME (sy "code_and" [p, q])) NONE ps
    fun some_trees m (e, p) =
      let val trees_ = List.map (fn u => code_checked (short (C.tree_code leaf (says (tree_of u))))) (List.take (leaves, m))
      in List.foldr (fn ((i, _), q) => sy ("code_some_" ^ i) [q]) (valOf (conjunction_code (e :: trees_ @ [p]))) (List.take (numbered, m)) end
    val () = List.app (fn m => define_term ("code_some_trees_" ^ Int.toString m, ["p", "q"], some_trees m (vp, vq))) [1, 2, 3, 4, 5, 6]
    fun shorter m u =
      let
        val u = short u
        fun inside 0 u = u | inside i (Node (_, _, [p])) = inside (i - 1) p | inside _ _ = raise MKTDS "shorter"
        fun after 0 u = SOME u | after i (Node ("code_and", _, [_, q])) = after (i - 1) q | after _ _ = NONE
      in if m = 0 then u else case (inside m u, after (m + 1) (inside m u)) of
           (Node (_, _, [e, _]), SOME p) => sy ("code_some_trees_" ^ Int.toString m) [e, p] | _ => u end
    val short_symbols = List.concat (List.map (fn (i, _) => ["code_place_" ^ i, "code_some_" ^ i]) numbered) @ ["code_place_n"] @
                        List.map (fn m => "code_some_trees_" ^ Int.toString m) [1, 2, 3, 4, 5, 6]
    val () = constructors := !constructors @ short_symbols
    fun rule_symbol ({name, ...} : rule) = "rule_" ^ name
    fun rule_code r = sy (rule_symbol r) []
    val h_env = assume (sy "isRuleEnvironment" [vs, vn, va, vb])
    val env_numbers = numerals_of rule_names h_env
    val () = List.app (fn r => define_term (rule_symbol r, [], shorter (#n r) (F.code (rule_form env_numbers r)))) rules
    val () = constructors := !constructors @ List.map rule_symbol rules
    (* |- decided(rule, s) and (holds(rule, s) <-> what the rule says about n, a and b) *)
    fun rule_truth r =
      let val th = F.truth_of (environment_of rule_names h_env) (rule_form env_numbers r)
          val c = rule_code r
          val psi = #2 (F.sides (andE2 th))
      in up_to (rule_symbol r :: short_symbols) (conj (decided c vs) (iff (holds c vs) psi)) th end
  end
end;
