(* program/mktds/mktds_truth_prefix_moved.ML: programs for two rules: the first quantifier of a formula goes into the list of values, and a formula without this
   quantifier passes the first move. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_truth_prefix_facts.ML.dev.md.

   [WHY] The name p of the move and the truth formulas a and d are variables here, with side conditions: so nothing is said of the level n. *)
use "mktds/mktds_truth_prefix_instances.ML";
structure MKTDSTruthPrefixMoved =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramInstances MKTDSTruthPrefixRules MKTDSTruthPrefixLevels
         MKTDSTruthPrefixInstances
    structure A = MKTDSArithmetic
    structure C = MKTDSArithmeticSearch
    structure F = MKTDSArithmeticFormulas
    structure PF = MKTDSTruthPrefixFacts
    structure Q = MKTDSQuantifierRules
    structure R = MKTDSExtensionTruth
    structure RN = MKTDSTruthPrefixRenaming
    structure RP = MKTDSRulePrograms
    structure S = MKTDSTruthProgramStatements
    structure Sy = MKTDSSymbolPrograms
    structure V' = MKTDSMetalemmaVerifier
    val (element, member_set, variable, forall, exists, iff_, pair_) = (A.element, A.member_set, A.variable, A.forall, R.exists, Q.iff_, F.pa_pair)
    datatype step = datatype RP.step
    fun wrong s = raise MKTDS ("prefix moved: " ^ s)
    val [vp, vq, vx] = List.map (Var o V) ["p", "q", "x"]
  in
    (* ---- a program put together from others ----
       body gets call, a list of the runs of the proofs of the premises with what they are, and the function for the end. call i hs facts ps use: the i-th
       program for the inputs hs (theorems of their classes), the side conditions facts and the proofs ps *)
    fun calls hi rs rules i hs facts ps use =
      RP.use_rule hi (List.nth (rules, i)) (List.map (Sy.run_for hi rs [] o element) hs @ List.map #1 ps)
        (hs @ List.map (fn (r : MKTDSProgramSteps.run, _) => #result r) ps) (facts @ List.map #2 ps) use
    fun assembled hs side premises c programs_ body = Q.with_rules programs_ (fn rules =>
      let val facts = RP.proof_facts_of premises
          val all_hs = hs @ RP.proof_inputs premises
      in RP.exists_program all_hs (side @ facts) (RP.input_of all_hs) (RP.gives_proof c) (fn (hi, rs) => fn done =>
           body (calls hi rs rules) (ListPair.zip (List.drop (rs, length hs), List.map assume facts)) done) end)
    fun code_of_term h = allInE C.terms_are_codes h

    (* ---- |- u in codes, by one lemma for each symbol ----
       [WHY] The number of a formula has its parts more than once in its definition, so a proof that opens all symbols takes minutes. hs: |- x in codes,
       or |- x in names, for the parts that are not opened *)
    val code_lemmas = ref [] : ((string * int) * thm) list ref
    val binders = ["code_forall", "code_exists", "bounded_all", "bounded_ex"]
    fun one_of names f = List.exists (fn g => g = f) names
    fun code hs u = case List.find (fn h => element h = u) hs of
        SOME h => h
      | NONE => (case u of
          Node (_, [], []) => R.plain_is_code (R.over [] u)
        | Node (f, [], us) => if one_of ["code_var", "code_const"] f then C.code hs u
                else if one_of binders f then by_definition hs u
                else if f = "code_bind" then C.code [C.name hs (hd us), code hs (List.last us)] u
                else List.foldl (fn (v, th) => allInE th (code hs v)) (MKTDSArithmeticLaws.renamed (code_lemma (f, length us))) us
        | _ => wrong "code")
    and by_definition hs u = let val e = R.definition u in move (fn w => mem w V'.codes) (sym e) (code hs (definiens e)) end
    and code_lemma (f, n) = case List.find (fn (k, _) => k = (f, n)) (!code_lemmas) of
        SOME (_, th) => th
      | NONE =>
          let val xs = List.take (MKTDSProgramSteps.argument_names, n)
              val u = sy f (List.map Var xs)
              val hs = List.map (fn x => assume (mem (Var x) V'.codes)) xs
              val th = List.foldr (fn (x, th) => allInI x V'.codes th) (if f = "code_app" then C.code hs u else by_definition hs u) xs
          in (code_lemmas := ((f, n), th) :: !code_lemmas; th) end

    (* ---- the same formula with another variable for the value ---- *)
    fun here (q, x) v = PF.known_as (pair_ x (S.longer (q, variable v, S.list_)))
    val name_y = MKTDSVariableLists.name_of_listed ny
    val (vn, arg_y) = (variable n_, variable_argument (apart_from_parameters ny) name_y)
    val other_value =                   (* v = y --> (n_ = (x, ((q, v), e)) --> n_ = (x, ((q, y), e))), and the same with v and y exchanged after "v = y" *)
      let
        fun at_ (n, x, q, e) v = A.equal n (pair_ x (pair_ (pair_ q v) e))
        fun one turned_ =
          let
            fun c [n, x, q, e, w, v] = let val (c1, c2) = (at_ (n, x, q, e) v, at_ (n, x, q, e) w)
                  in oimp (A.equal v w) (if turned_ then oimp c2 c1 else oimp c1 c2) end
              | c _ = wrong "other_value"
            val th = parameter_theorem 6 c (MKTDSTruthClauses.for_points (fn ([hn, hx, hq, he, _, _], [e1, e2]) => (fn _ =>
                  let val p = MKTDSExtensionTruth.point_pair
                  in move (fn s => eq (element hn) (p (element hx) (p (p (element hq) s) (element he)))) (if turned_ then sym e1 else e1) e2 end)
                  | _ => wrong "other_value"))
            val hs = [ny, cx, cq]
          in instances hs [] [] th [variable_argument [] hn, closed_argument cx, closed_argument cq, list_argument, arg_y, variable_argument [] hv]
               (c [vn, vx, vq, S.list_, variable y_, variable v_]) end
      in [one false, one true] end
    val composed_iffs =                 (* p <-> q and q <-> r give p <-> r *)
      let val hs = codes_of ["a", "b", "c"] val (p, q, r) = (va, vb, vc)
          fun chain (x, y, z) s t = Lam (x, App (t, App (s, Assumed x)))
      in RP.proof_rule hs [] [iff_ (p, q), iff_ (q, r)] (iff_ (p, r))
           (Q.iff_intro (p, r) (chain (p, q, r) (Q.iff_forth (p, q) (Premise 1)) (Q.iff_forth (q, r) (Premise 2)))
              (chain (r, q, p) (Q.iff_back (q, r) (Premise 2)) (Q.iff_back (p, q) (Premise 1)))) end

    (* ---- the first quantifier goes into the list ----
       a: the truth formula for the move p, d: that of the part of the formula, for a value v. some: whether the quantifiers are "for some" *)
    val (ha, hd_) = (assume (mem va V'.codes), assume (mem (Var (V "d")) V'.codes))
    val vd = element hd_
    fun moved (signs, quantifier, level, renamed) =
      let
        val inputs = [hp, ny, cq, cx, ha, hd_]
        val c = quantifier vp va
        val side = move_side vp @ [not_free vp vd, not_free v_ va, not_free k_ va, not_free n_ vd, not_free vy c]
        val known_ = (List.map assume side @ apart_from_parameters ny @ List.map member_set (name_y :: inputs), [closed_argument cx, closed_argument cq])
        val absent = absent_from known_
        val code = code [hp, name_y, ha, hd_, code_of_term (term_of [] (S.list_)), allInE C.closed_terms_are_codes cx, allInE C.closed_terms_are_codes cq]
        val (e, v', k', p') = (S.list_, variable v_, variable k_, variable vp)
        val (whole, longer_) = (pair_ (MKTDSExtensionProofs.number (#2 signs) [vq, vx]) e, pair_ vx (S.longer (vq, v', e)))
        val (h1, h2, h2') = (PF.known_as whole, PF.known_as longer_, here (vq, vx) vy)
        val (e1, e2, e3, e4) = (PF.may_be_move (p', v', k'), PF.is_move (p', v', k'), A.equal p' k', A.equal v' (variable vy))
        fun and_ (c, d) = sy "code_and" [c, d]
        fun way premise (c, d) = oimp premise (oimp c d)
        val turn = if #1 signs = PF.some_sign then fn p => p else fn (c, d) => (d, c)
        val premises = [way (and_ (h1, e1)) (turn (va, vd)), way (and_ (h1, e2)) (turn (vd, va)), way (and_ (h2, e3)) (va, vd), way (and_ (h2, e3)) (vd, va)]
        fun says h = forall n_ (oimp h c)
        val goal = iff_ (says h1, quantifier vy (says h2'))
        val term = term_of [hp, name_y, cx, cq]
        fun value i hy t call use = call i [hy, term t] [absent (element hy) t] [] use
      in assembled inputs side premises goal ([level, renamed, composed_iffs, some_parts, some_left, some_right] @ other_value) (fn call => fn us => fn done =>
           call 3 [hp] (List.map (fn z => assume (is_not vp z)) [v_, k_, F.y_, F.w_, F.z_]) [] (fn u5 =>
           value 4 hp (pair_ v' k') call (fn u6 => value 4 hp k' call (fn u7 => value 5 hk p' call (fn u8 =>
           value 4 hn whole call (fn u9 => value 4 hn longer_ call (fn u10 =>
           call 0 (hp :: List.map code [h1, h2, e1, e2, e3, va, vd]) (List.map (absent vp) [h1, h2, vd] @ List.map (absent v_) [h1, va] @
             List.map (absent k_) [h1, h2, va] @ [absent n_ vd]) (us @ [u5, u6, u7, u8, u9, u10]) (fn first =>
           call 6 [ny, cx, cq] [] [] (fn w1 => call 7 [ny, cx, cq] [] [] (fn w2 =>
           value 4 hv (variable vy) call (fn w3 => value 5 name_y v' call (fn w4 =>
           call 1 (name_y :: List.map code [h2, h2', e4, c]) [absent vy h2, absent vy c, absent v_ h2', absent v_ c, absent n_ e4] [w1, w2, w3, w4] (fn
              second =>
           call 2 (List.map code [says h1, quantifier v_ (says h2), quantifier vy (says h2')]) [] [first, second] done))))))))))))) end
    val moved_some = moved (some_signs, exists, for_some_level, RN.renamed_for_some)
    val moved_all = moved (all_signs, forall, for_all_level, RN.renamed_for_all)
  end
end;
