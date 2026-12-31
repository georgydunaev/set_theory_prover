(* program/mktds/mktds_chain_recursion.ML: two forms of recursion for programs on trees: on a chain, and on the left part of a sum of PA. Untrusted: every
   theorem is a value of MKTDSPedestal.thm. Choices: mktds_polynomials.ML.dev.md.

   A chain is (e, ∅), or (e, (b, c)) for a chain c: a list of labels e, with an entry b between two of them. The other recursion goes from a term s + t
   to s. It stops at a term whose left part is a numeral. *)
use "mktds/mktds_numeral_programs.ML";
structure MKTDSChainRecursion =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSProofContexts MKTDSDecisionPrograms
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure M = MKTDSArithmeticNumbers
    structure T = MKTDSTreePrograms
    val (element, member_set, trees, programs) = (A.element, A.member_set, M.trees, T.programs)
    val [j, k, l, p, q, e, c', z, s, t, o'] = List.map V ["j", "k", "l", "p", "q", "e", "c'", "z", "s", "t", "o'"]
    val [vj, vk, vl, vp, vq, ve, vc', vz, vs, vt, vo] = List.map Var [j, k, l, p, q, e, c', z, s, t, o']
    val (hj, hk) = (assume (is_program vj), assume (is_program vk))
    val [hq, he, hb, hc, hz, hy, hs, ht, ho] = List.map (assume o is_tree) [vq, ve, vb, vc', vz, vy, vs, vt, vo]
    val [hz1, hz2] = List.map (fn x => assume (is_tree (Var (V x)))) ["z1", "z2"]
    val (left_, right_) = (T.program 2 [], T.program 3 [])
    val h0 = M.tree [] zero
  in
    fun two hs u = M.tree hs u
    fun wrong _ = raise MKTDS "chain_recursion"
    fun trees_all hs th = all_trees hs th
    fun law_at law hs premises = impEs (List.foldl (fn (h, th) => allInE th h) (MKTDSArithmeticLaws.renamed law) hs) premises
    (* a part of a result whose form is not known *)
    fun some_left hx r = guessed hx r left_
    fun some_right hx r = guessed hx r right_
    (* the parts of a pair *)
    fun halves hs hx r = case result_of r of Node ("pair", _, [s, t]) => let val both_ = (two hs s, two hs t) in
        (left hx r both_, right hx r both_) end | _ => wrong ()
    fun first_part hs hx r = #1 (halves hs hx r)
    fun second_part hs hx r = #2 (halves hs hx r)

    (* ---- recursion with all earlier results ----
       For |- c in programs the program rec has at (q, (a, b)) the result (v, (za, zb)), where za and zb are its results at (q, a) and (q, b), and v is
       the result of c for ((q, (a, b)), (za, zb)). At a leaf it has the result ∅. *)
    fun history hc =
      let
        val base = T.program 0 [h0]
        val step = T.program 4 [hc, right_]
        val rec_ = T.program 6 [base, step]
        fun at_pair (hq, ha, hb) (hza, ca) (hzb, cb) (hv, cv) =
          let val hs = [hq, ha, hb, hza, hzb]
              val (q, zs) = (pair (element hq) (pair (element ha) (element hb)), pair (element hza) (element hzb))
              val hx = two hs (pair q zs)
              val r = both hx {program = hc, result = hv, computes = cv} (right hx (input hx) (two hs q, two hs zs))
          in (#result r, T.compute 9 (T.form 6 [element base, element step], q, result_of r) (List.map member_set [base, step, hq, ha, hb, hza, hzb,
              #result r])
                (List.map element [base, step, hq, ha, hb, hza, hzb, #result r]) [ca, cb, #computes r]) end
        fun total hq ht use = with_total rec_ (two [hq, ht] (pair (element hq) (element ht))) use
        (* the same for any results: a result of c exists *)
        fun some_pair (hq, ha, hb) (hza, ca) (hzb, cb) use =
          let val hx = two [hq, ha, hb, hza, hzb] (pair (pair (element hq) (pair (element ha) (element hb))) (pair (element hza) (element hzb)))
          in with_total hc hx (fn v => use (#1 v) (at_pair (hq, ha, hb) (hza, ca) (hzb, cb) v)) end
      in {program = rec_, at_pair = at_pair, total = total, some_pair = some_pair} end
    fun outer {program, at_pair, total, some_pair} = T.program 5 [left_, program]
    (* the first part of the result of rec *)
    fun first_result (hq, ht) hrec (hw, cw) (hv, hrest) =
      let val hx = two [hq, ht] (pair (element hq) (element ht)) in left hx {program = hrec, result = hw, computes = cw} (hv, hrest) end

    (* ---- chains ---- *)
    val () = define_form ("isChainRecursion", ["j", "k", "p"], conj
      (typed_all [hq, he, hy] (imp (computes vj (pair vq ve) vy) (computes vp (pair vq (pair ve zero)) vy)))
      (typed_all [hq, he, hb, hc, hz, hy] (imps [computes vp (pair vq vc') vz, computes vk (pair (pair vq (pair ve (pair vb vc'))) vz) vy]
         (computes vp (pair vq (pair ve (pair vb vc'))) vy))))
    fun as_step pj pk hx (flag, re, r1, rz) side at_leaf at_entry =
      choose hx flag (case at_leaf of SOME c => after hx re c | NONE => guessed hx re pj, let val r = both hx r1 rz in case at_entry of SOME c =>
          after hx r c | NONE => guessed hx r pk end) side
    val chain_recursion =        (* all j, k in programs. some p in programs. isChainRecursion(j, k, p) *)
      let
        fun step hx hs (earlier : run -> run) side at_leaf at_entry =
          let val (r1, r2) = halves hs hx (input hx)
              val (rq, rt) = halves hs hx r1
              val (re, rr) = halves hs hx rt
          in as_step hj hk hx (rr, both hx rq re, r1, earlier (second_part hs hx r2)) side at_leaf at_entry end
        fun unknown hx r = some_left hx (some_right hx (some_right hx r))
        val at_label = assume (computes vj (pair vq ve) vy)
        fun label_run hz1 hz2 = let val hs = [hq, he, hz1, hz2] val hx = two (h0 :: hs) (pair (pair vq (pair ve zero)) (pair (element hz1) (element hz2)))
          in step hx (h0 :: hs) (unknown hx) (Leaf T.zero_leaf) (SOME (hj, hy, at_label)) NONE end
        val h = history (#program (label_run hz1 hz2))
        val whole = outer h
        val base = #total h hq he (fn z1 => #total h hq h0 (fn z2 =>
          let val r = label_run (#1 z1) (#1 z2)
              val zs = two [#1 z1, #1 z2] (pair (element (#1 z1)) (element (#1 z2)))
          in #computes (first_result (hq, two [he, h0] (pair ve zero)) (#program h) (#at_pair h (hq, he, h0) z1 z2 (#result r, #computes r)) (#result r,
              zs)) end))
        val (earlier_, at_entry) = (assume (computes (element whole) (pair vq vc') vz), assume (computes vk (pair (pair vq (pair ve (pair vb vc'))) vz) vy))
        val next = #total h hq he (fn ze => #total h hq hb (fn zb => #total h hq hc (fn zc => #some_pair h (hq, hb, hc) zb zc (fn hvr => fn zr =>
          with_total left_ (#1 zc) (fn (hv, cv) =>
            let
              val zcs = first_result (hq, hc) (#program h)
              val own = after (two [hq, hc] (pair vq vc')) {program = #program h, result = #1 zc, computes = #2 zc} (left_, hv, cv)
              val same_ = unique (List.map member_set [whole, hq, hc, hv, hz]) (#computes own, earlier_)
              val cv = move (fn w => computes (element left_) (element (#1 zc)) w) same_ cv
              val hs = [hq, he, hb, hc, hvr, #1 ze, #1 zb, #1 zc]
              val hx = two hs (pair (pair vq (pair ve (pair vb vc'))) (pair (element (#1 ze)) (element (#1 zr))))
              val r = step hx hs (fn r => after hx (second_part hs hx (second_part hs hx r)) (left_, hz, cv)) (Pair (hb, hc)) NONE (SOME (hk, hy, at_entry))
              val zs = two hs (pair (element (#1 ze)) (element (#1 zr)))
              val hbc = two [hb, hc] (pair vb vc')
            in #computes (first_result (hq, two [he, hbc] (pair ve (pair vb vc'))) (#program h) (#at_pair h (hq, he, hbc) ze zr (#result r, #computes r))
                (#result r, zs)) end)))))
        val both_ = close_def_with [q, e, y, b, c', z] (sy "isChainRecursion" [vj, vk, element whole])
          (andI2 (trees_all [hq, he, hy] (impI (concl at_label) base)) (trees_all [hq, he, hb, hc, hz, hy] (impIs [concl earlier_, concl at_entry] next)))
      in allInI j programs (allInI k programs (exInI p (sy "isChainRecursion" [vj, vk, vp]) whole both_)) end

    (* ---- the left part of a term ----
       The program operand_flag has at a term o(s, t), for a sign o of PA with two places, the pair (∅, ∅), and at a numeral a leaf. *)
    fun applied o' s t = code_app (code_app o' s) t
    fun app_parts f u =          (* |- code_app(f, u) = ((∅, ∅), (f, u)) *)
      let val e = unfold (body_variables (code_app f u)) (code_app f u)
          val inner = case definiens e of Node (_, _, [_, w]) => w | _ => wrong ()
      in trans e (cong (fn w => pair w inner) (sym (M.doubled zero))) end
    val tag = pair zero zero
    val h_tag = M.tree [] tag
    fun applied_parts (o', s, t) =
      let val e1 = app_parts o' s val e2 = app_parts (code_app o' s) t
      in trans e2 (cong (fn w => pair tag (pair w t)) e1) end
    val _ = define_term ("operand_flag", [], T.form 5 [T.form 2 [], T.form 5 [T.form 2 [], T.form 3 []]])
    val () = constructors := !constructors @ ["operand_flag"]
    val own_flag = sym (unfold [] (sy "operand_flag" []))
    val flag_is_program = move is_program own_flag (T.program 5 [left_, T.program 5 [left_, right_]])
    fun flag_is s l = computes (sy "operand_flag" []) s l
    fun moved_flag hx (r : run) = move (fn w => computes w (element hx) (result_of r)) own_flag (#computes r)
    val sum_flag =               (* all o, s, t in trees. operand_flag computes (∅, ∅) for o(s, t) *)
      let val hs = [h_tag, ho, hs, ht]
          val e = applied_parts (vo, vs, vt)
          val hx = two hs (definiens e)
          val r = first_part hs hx (first_part hs hx (second_part hs hx (input hx)))
      in trees_all [ho, List.nth (hs, 2), ht] (move (fn w => flag_is w tag) (sym e) (moved_flag hx r)) end
    val numeral_flag =           (* all n in numerals. operand_flag computes for n some leaf *)
      let
        val n = V "n" val hn = assume (mem (Var n) A.numerals)
        fun body u = conj (T.leaf vt) (flag_is u vt)
        fun goal u = ex_in t trees (body u)
        val zero_parts =         (* 0 = ({∅}, (∅, t')) *)
          let val name_ = case definiens zero_parts of Node (_, _, [_, u]) => u | _ => wrong ()
              val e = unfold (body_variables name_) name_
          in trans zero_parts (cong (fn w => pair (one zero) w) e) end
        fun next hx r = case result_of r of
            Node ("pair", _, [s, t]) => first_part [h0] hx r
          | u => if u = zero then after hx r (left_, h0, T.compute 2 (T.form 2 [], zero, zero) [] [zero] [T.zero_leaf]) else wrong ()
        fun give u (e, hs) =
          let val hx = two hs (definiens e)
              val r = next hx (first_part hs hx (second_part hs hx (input hx)))
              val l = result_of r
              val leaf_ = if l = zero then T.zero_leaf else if l = one zero then T.one_leaf else wrong ()
          in exInI t (body u) (#result r) (andI2 leaf_ (move (fn w => flag_is w l) (sym e) (moved_flag hx r))) end
      in E.numeral_induction (n, goal) (give A.pa_zero (zero_parts, [h0])) (fn (hm, _) =>
          give (A.succ (element hm)) (succ_parts (element hm), [h0, allInE T.numerals_are_trees hm])) end

    (* ---- recursion to the left part ----
       For programs j and k a program p, which gives for (q, o(s, t)) the result of j for the same input, if s has a flag that is a leaf, and the result
       of k for ((q, o(s, t)), p(q, s)), if s has the flag of a term of this form. *)
    val hl = assume (is_tree vl)
    fun whole_term () = applied vo vs vt
    val () = define_form ("isLeftRecursion", ["j", "k", "p"], conj
      (typed_all [hq, ho, hs, ht, hl,
          hy] (imps [T.leaf vl, flag_is vs vl, computes vj (pair vq (whole_term ())) vy] (computes vp (pair vq (whole_term ())) vy)))
      (typed_all [hq, ho, hs, ht, hz, hy] (imps [flag_is vs tag, computes vp (pair vq vs) vz, computes vk (pair (pair vq (whole_term ())) vz) vy]
         (computes vp (pair vq (whole_term ())) vy))))
    val left_recursion =         (* all j, k in programs. some p in programs. isLeftRecursion(j, k, p) *)
      let
        val e = applied_parts (vo, vs, vt)
        val (t1, t2) = case definiens e of Node (_, _, [_, u as Node (_, _, [t1, _])]) => (t1, u) | _ => wrong ()
        val os = pair vo vs
        val raw = definiens e
        val parts_ = [h_tag, hq, ho, hs, ht]
        (* hl: |- the flag of s is a tree, cl: |- it is the flag *)
        fun step hx hs' (earlier : run -> run) (hl, cl) side at_numeral at_term =
          let val (r1, r2) = halves hs' hx (input hx)
              val r_s = second_part hs' hx (second_part hs' hx (first_part hs' hx (second_part hs' hx (second_part hs' hx r1))))
          in as_step hj hk hx (after hx r_s (flag_is_program, hl, cl), r1, r1, earlier (second_part hs' hx r2)) side at_numeral at_term end
        fun unknown hx r = List.foldl (fn (part, r) => part hx r) r [some_right, some_left, some_right, some_right, some_right, some_right, some_left]
        val (l_, flag_l) = (assume (T.leaf vl), assume (flag_is vs vl))
        fun moved_to c = move (fn w => computes (element hj) (pair vq w) vy) e c
        val at_numeral = assume (computes vj (pair vq (whole_term ())) vy)
        val input_ = pair vq raw
        fun numeral_run hz1 hz2 = let val hs' = hz1 :: hz2 :: parts_ val hx = two hs' (pair input_ (pair (element hz1) (element hz2)))
          in step hx hs' (unknown hx) (hl, flag_l) (Leaf l_) (SOME (hj, hy, moved_to at_numeral)) NONE end
        val h = history (#program (numeral_run hz1 hz2))
        val whole = outer h
        val h_raw = two parts_ raw
        fun back c = move (fn w => computes (element whole) (pair vq w) vy) (sym e) c
        val base = #total h hq h_tag (fn z1 => #total h hq (two parts_ t2) (fn z2 =>
          let val r = numeral_run (#1 z1) (#1 z2)
              val zs = two [#1 z1, #1 z2] (pair (element (#1 z1)) (element (#1 z2)))
          in back (#computes (first_result (hq, h_raw) (#program h) (#at_pair h (hq, h_tag, two parts_ t2) z1 z2 (#result r, #computes r)) (#result r,
              zs))) end))
        val flag_t = assume (flag_is vs tag)
        val earlier_ = assume (computes (element whole) (pair vq vs) vz)
        val at_term = assume (computes vk (pair (pair vq (whole_term ())) vz) vy)
        fun total_ ht use = #total h hq ht (fn z => use (ht, z))
        fun join (ha, za) (hb, zb) use = #some_pair h (hq, ha, hb) za zb (fn hv => fn z => use hv (two [ha, hb] (pair (element ha) (element hb)), z))
        val next = total_ h_tag (fn z_tag => total_ ho (fn z_o => total_ hs (fn z_s => total_ ht (fn z_t =>
          join z_o z_s (fn hv1 => fn z_os => join z_tag z_os (fn hv2 => fn z_1 => join z_1 z_t (fn hv3 => fn z_2 =>
          with_total left_ (#1 (#2 z_s)) (fn (hv, cv) =>
            let
              val own = after (two [hq, hs] (pair vq vs)) {program = #program h, result = #1 (#2 z_s), computes = #2 (#2 z_s)} (left_, hv, cv)
              val same_ = unique (List.map member_set [whole, hq, hs, hv, hz]) (#computes own, earlier_)
              val cv = move (fn w => computes (element left_) (element (#1 (#2 z_s))) w) same_ cv
              val hs' = parts_ @ [hv1, hv2, hv3] @ List.map (#1 o #2) [z_tag, z_o, z_s, z_t]
              val zs = two hs' (pair (element (#1 (#2 z_tag))) (element (#1 (#2 z_2))))
              val hx = two hs' (pair input_ (element zs))
              fun earlier r = after hx (List.foldl (fn (part, r) => part hs' hx r) r [second_part, first_part, second_part, second_part, second_part,
                  second_part]) (left_, hz, cv)
              val r = step hx hs' earlier (h_tag, flag_t) (Pair (h0, h0)) NONE (SOME (hk, hy, move (fn w => computes vk (pair (pair vq w) vz) vy) e at_term))
            in back (#computes (first_result (hq, h_raw) (#program h) (#at_pair h (hq, h_tag, #1 z_2) (#2 z_tag) (#2 z_2) (#result r, #computes r))
                (#result r, zs))) end))))))))
        val both_ = close_def_with [q, o', s, t, l, y, z] (sy "isLeftRecursion" [vj, vk, element whole])
          (andI2 (trees_all [hq, ho, hs, ht, hl, hy] (impIs (List.map concl [l_, flag_l, at_numeral]) base))
                 (trees_all [hq, ho, hs, ht, hz, hy] (impIs (List.map concl [flag_t, earlier_, at_term]) next)))
      in allInI j programs (allInI k programs (exInI p (sy "isLeftRecursion" [vj, vk, vp]) whole both_)) end
  end
end;
