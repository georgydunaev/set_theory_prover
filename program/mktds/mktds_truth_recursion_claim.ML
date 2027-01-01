(* program/mktds/mktds_truth_recursion_claim.ML: the recursion along a formula with the nine steps gives for each term and formula c a right record of c: the
   proof about its value, the proof that decides it, and its table of truth proofs. Untrusted: every theorem is a value of MKTDSPedestal.thm.
   Choices: mktds_truth_recursion_claim.ML.dev.md. *)
use "mktds/mktds_truth_recursion_nine_steps.ML";
structure MKTDSTruthClaim =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSProofContexts MKTDSTruthRecords
         MKTDSTruthShapes MKTDSTruthCalls MKTDSTruthNineSteps
    structure A = MKTDSArithmetic
    structure CR = MKTDSCodeRecursion
    structure K = MKTDSArithmeticBounds
    structure L = MKTDSFormulaLevels
    structure M = MKTDSArithmeticNumbers
    structure P = MKTDSTreePrograms
    structure T = MKTDSTruthProgramStatements
    val (element, set_of, trees, programs, computes) = (A.element, A.member_set, M.trees, P.programs, P.computes)
    fun wrong s = raise MKTDS ("truth_claim: " ^ s)
    val [c, g, l, n, p, q, u, v, x] = List.map V ["c", "g", "l", "n", "p", "q", "u", "v", "x"]
    val [vc, vg, vl, vn, vp, vq, vu, vv, vx] = List.map Var [c, g, l, n, p, q, u, v, x]
    val hu = assume (mem vu trees)
  in
    (* q is (the reading of c, v), where the program p gives the record v for c, with the parameter u *)
    val () = define_form ("isComputedPart", ["p", "u", "c", "q"], some_trees [x, v] (conjs [eq vq (pair (T.reading (vx, vc)) vv), T.decodes vx vc,
          computes vp (pair vu vx) vv]))
    fun computed_part p c q = sy "isComputedPart" [p, vu, c, q]

    (* ---- what the recursion did for a term or formula ----
       js: |- the nine programs are programs, with the laws of the steps; clauses: the nine clauses of the recursion of p *)
    type recursion = {hp : thm, clauses : thm list, steps : (thm * thm * (expr * expr * expr * expr -> expr)) list}
    datatype part_kind = Name of thm | Expression of thm                  (* |- the part is a tree *)
    (* from |- isComputedPart(p, u, c, q) and tc: |- c in trees, for c with the symbol i and these parts: use gets
       x, v: |- the code and the record are trees; decoded: |- x decodes to c; equation: |- q = (the reading of c, v); result: |- what the law of the step says
       of v; input: |- the input of the step is a tree; inside: |- q has this input; codes: |- the codes of the parts are trees, with |- they decode to the
       parts; records: for each part with a record |- it is a tree, and |- isComputedPart *)
    type done_ = {x : thm, v : thm, decoded : thm, equation : thm, result : thm, input : thm, inside : unit -> thm, codes : (thm * thm) list,
                  records : (thm * thm) list}
    fun two_trees (h, k) = M.tree [h, k] (pair (element h) (element k))
    fun undo ({hp, clauses, steps} : recursion) i tc kinds h (use : done_ -> thm) =
      let
        val p_ = element hp
        val (hj, step_law, form) = List.nth (steps, i)
        val tree_of_part = fn Name h => h | Expression h => h
        val parts_ = List.map tree_of_part kinds
        val constant = null kinds
      in opened 2 (open_def h) (fn ([hx, hv], th) => (case parts 3 th of
          [e, d, cp] =>
            let
              val clause = impE (at_law (List.nth (clauses, i)) (hu :: hx :: parts_) [] []) d
              val clause = if length kinds = 2 andalso List.all (fn Expression _ => true | _ => false) kinds then open_def clause else clause
            in opened (length kinds) clause (fn (codes, th) =>
                 let
                   val facts = parts (length kinds + 1) th
                   val (decoded, law) = (List.take (facts, length kinds), List.last facts)
                   (* the results for the parts with a record *)
                   fun records [] use = use []
                     | records ((Name ht, hz) :: more) use = records more (fn rs => use ((hz, ht, NONE) :: rs))
                     | records ((Expression ht, hz) :: more) use = with_total hp (two_trees (hu, hz)) (fn (hr, cr) => records more (fn rs =>
                         use ((hz, ht, SOME (hr, cr)) :: rs)))
                 in records (ListPair.zip (kinds, codes)) (fn rs =>
                   let
                     fun reading_tree (hz, ht) = M.tree [hz, quoted_tree ht] (T.reading (element hz, element ht))
                     fun item (hz, ht, NONE) = reading_tree (hz, ht) | item (hz, ht, SOME (hr, _)) = two_trees (reading_tree (hz, ht), hr)
                     val items = List.map item rs
                     val h_input = if constant then h0 else M.tree items (tuple (List.map element items))
                     val at = if constant then hu else two_trees (hu, h_input)
                     val known = List.mapPartial #3 rs
                   in with_total hj at (fn (hw, cj) =>
                        let
                          val cw = impEs (at_law law (List.map #1 known @ [hw]) [] []) (List.map #2 known @ [cj])
                          val same = unique (List.map set_of [hp, two_trees (hu, hx), hw, hv]) (cw, cp)                       (* w = v *)
                          val cv = move (computes (element hj) (element at)) same cj
                          val i_ = element h_input
                          val result = members (at_law step_law (if constant then [hu] else [hu, h_input]) [] [], fn (hw, k) =>
                                move (step_result form (vu, i_)) (unique (List.map set_of [hj, at, hw, hv]) (andE1 k, cv)) (andE2 k))
                          fun record_of ((_, _, NONE), _) = NONE
                            | record_of ((hz, ht, SOME (hr, cr)), dz) =
                                let val hq = two_trees (reading_tree (hz, ht), hr)
                                in SOME (hq, intro (computed_part p_ (element ht) (element hq)) [hz, hr] (andIs [refl (element hq), dz, cr])) end
                          fun inside_ () = intro (inside (left_side e) i_) [reading_tree (hx, tc), hv] (andI2 e (andE1 result))
                        in use {x = hx, v = hv, decoded = d, equation = e, result = result, input = h_input, inside = inside_, codes = ListPair.zip (codes,
                              decoded),
                                records = List.mapPartial record_of (ListPair.zip (rs, decoded))} end) end) end) end
        | _ => wrong "undo") | _ => wrong "undo") end

    (* ---- the claim for one expression c ----
       right_ u: if u is a listed expression, then each part that the recursion computes for u has a right record *)
    fun right_ p u = imp (mem u (listed vl)) (all q (imp (computed_part p u vq) (recorded (vg, vn, u, vq))))
    fun kept p = class c (right_ p vc)                                   (* the class of these expressions *)
    (* the equations of the parts of u = t, for the parts v of u that are variables: |- v = s for the term s, written as in t *)
    fun part_equation es v s = case List.find (fn e => case concl e of Node (_, _, [v', _]) => v' = v) es of
          SOME e => up_to L.symbols (eq v s) e | NONE => wrong "part_equation"
    fun from_sets q prove = case q of                                    (* |- for all sets x1, ..., xn: if e, then ..., by prove *)
          Node ("AllSet", [x], [q]) => allSetI x (from_sets q (fn (hs, e, q) => prove (assume (set (Var x)) :: hs, e, q)))
        | Node ("Imp", _, [e, q]) => impI e (prove ([], assume e, q))
        | _ => wrong "from_sets"
    (* |- right_ p c, for the setting, |- hasPartsIn(c, kept p), and c with the symbol i; typed: |- its parts are names or expressions *)
    fun case_ (recursion : recursion) h_setting below i c typed =
      let
        val p_ = element (#hp recursion)
        val sets = List.map set_of typed
        val hc = assume (mem c (listed vl))
        fun is_name h = case concl h of Node (_, _, [_, t]) => t = T.object_names
        fun tree_of h = if is_name h then name_tree h else expression_tree h
        fun kind h = if is_name h then Name (tree_of h) else Expression (tree_of h)
        val hq = assume (computed_part p_ c vq)
        val own = listed_parts sets hc
        val th = with_parts below (fn {top, down, up} =>
          let
            val members_ = top sets (refl c)
            fun member_ v = case List.find (fn h => element h = v) members_ of SOME h => h | NONE => wrong "member_"
            (* |- the record of the part v of c is right: from |- v in the class of all parts of c, |- v is listed, and |- the recursion computed q *)
            fun recorded_by (hv, h_listed) h =
              let val k = up hv val v = element hv
                  val body = case concl k of Node (_, _, [_, Node (_, [x], [p])]) => impE (class_elim x p v) k | _ => wrong "recorded_by"
              in case concl h of Node (_, _, [_, _, _, q]) => impE (allE q (impE body h_listed)) h | _ => wrong "recorded_by" end
            fun direct h_typed h = recorded_by (member_ (element h_typed), #2 (part_of own (element h_typed))) h
            (* the record of "for all y, (d --> bot)" in an input for "for some y, d" *)
            fun deep_some hq1 h1 q5 (hs, e, goal) =
              let
                val (y, d) = (set_name (hd hs), set_name (List.nth (hs, 1)))
                val inner = oimp d code_bot
                val a = element (hd typed)
                val e1 = part_equation (L.equal_parts (hs @ sets) e) a (A.forall y inner)
                val parts_ = listed_parts (hs @ sets) (move (fn w => mem w (listed vl)) e1 (#2 (part_of own a)))
                val (hy, hd_) = (part_of parts_ y, part_of parts_ d)
                val (ty, td) = (name_tree (#1 hy), expression_tree (#1 hd_))
                val t_bot = M.tree [] code_bot val t_inner = M.tree [td, t_bot] inner val t_all = M.tree [ty, t_inner] (A.forall y inner)
                val d_in = valOf (List.find (fn h => element h = d) (down (hs @ sets) (move (fn w => mem w (class_of (member_ a))) e1 (member_ a))))
              in undo recursion 8 t_all [Name ty, Expression t_inner] (move (fn w => computed_part p_ w (element hq1)) e1 h1) (fn all_ =>
                 undo recursion 7 t_inner [Expression td, Expression t_bot] (#2 (hd (#records all_))) (fn imp_ =>
                   let val (q2, k2) = hd (#records all_)
                       val ([(q3, k3), (q4, _)], (hz, dz)) = (#records imp_, hd (#codes all_))
                   in intro goal [hz, hq1, q2, q3, q4, q5]
                        (andIs [refl (pair (element hq1) (element q5)), dz, #inside all_ (), #inside imp_ (), recorded_by (d_in, #2 hd_) k3]) end)) end
            (* the records of u and b in an input for "for all y, for all z, (y + z = u --> b)" *)
            fun deep_bound (h_reading, hq1) h1 (hs, e, goal) =
              let
                val (z, u, b) = case List.map set_name hs of [z, u, b] => (z, u, b) | _ => wrong "deep_bound"
                val (y, a) = (element (hd typed), element (List.nth (typed, 1)))
                val sum = A.plus (A.variable y) (A.variable z)
                val equation_ = A.equal sum u val inner = oimp equation_ b
                val e1 = part_equation (L.equal_parts (hs @ sets) e) a (A.forall z inner)
                val parts_ = listed_parts (hs @ sets) (move (fn w => mem w (listed vl)) e1 (#2 (part_of own a)))
                val (hz, hu, hb) = (part_of parts_ z, part_of parts_ u, part_of parts_ b)
                val (ty, tz, tu, tb) = (name_tree (hd typed), name_tree (#1 hz), expression_tree (#1 hu), expression_tree (#1 hb))
                val t_sum = M.tree [ty, tz] sum val t_equation = M.tree [t_sum, tu] equation_ val t_inner = M.tree [t_equation, tb] inner
                val inside_a = down (hs @ sets) (move (fn w => mem w (class_of (member_ a))) e1 (member_ a))
                fun in_a v = valOf (List.find (fn h => element h = v) inside_a)
              in undo recursion 8 (M.tree [tz, t_inner] (A.forall z inner)) [Name tz, Expression t_inner] (move (fn w => computed_part p_ w
                    (element hq1)) e1 h1) (fn all_ =>
                 undo recursion 7 t_inner [Expression t_equation, Expression tb] (#2 (hd (#records all_))) (fn imp_ =>
                 undo recursion 5 t_equation [Expression t_sum, Expression tu] (#2 (hd (#records imp_))) (fn eq_ =>
                   let val (q2, _) = hd (#records all_) val (hx, dx) = hd (#codes all_)
                       val [(q3, _), (q4, k4)] = #records imp_ val [(q5, _), (q6, k6)] = #records eq_
                   in intro goal [hx, hq1, q2, q3, q4, q5, q6, h_reading] (andIs [refl (pair (element h_reading) (element hq1)), dx, #inside all_ (),
                        #inside imp_ (), recorded_by (in_a b, #2 hb) k4, #inside eq_ (), recorded_by (in_a u, #2 hu) k6]) end))) end
          in undo recursion i (M.tree (List.map tree_of typed) c) (List.map kind typed) hq (fn {x, v, decoded, equation, result, input = h_input, codes,
                records, ...} =>
               let
                 val (_, _, form) = List.nth (#steps recursion, i)
                 val goal = form (vg, vn, c, element h_input)
                 val same = [refl c, refl (element h_input)]
                 val expressions_ = List.filter (not o is_name) typed
                 val rights = ListPair.map (fn (h, (_, k)) => direct h k) (expressions_, records)
                 val q_trees = List.map #1 records
                 (* the last fact is made for the goal as it stands in the definition *)
                 fun with_last hs facts prove = CR.defined_ goal (fn q => CR.some_members q hs (fn q => CR.conj_of facts q (fn q => from_sets q prove)))
                 val h_right = case i of
                     0 => intro goal [#1 (hd codes), hd typed] (andIs (same @ [#2 (hd codes)]))
                   | 2 => intro goal [hd typed] (andI2 (refl c) (hd rights))
                   | 7 => let val (q1, k1) = hd records in with_last (q_trees @ typed) (same @ rights) (deep_some q1 k1 (List.nth (q_trees, 1))) end
                   | 8 => let val (hz, dz) = hd codes val (q1, k1) = hd records
                              val h_reading = M.tree [hz, quoted_tree (tree_of (hd typed))] (T.reading (element hz, element (hd typed)))
                          in with_last [hz, q1, hd typed, List.nth (typed, 1)] (same @ [dz] @ rights) (deep_bound (h_reading, q1) k1) end
                   | _ => if null typed then andI2 (refl c) (refl zero) else intro goal (q_trees @ typed) (andIs (same @ rights))
                 val is = impEs (at_law (andE2 result) [] [vl, vg, vn, c] []) [h_setting, hc, h_right]
               in intro (recorded (vg, vn, c, vq)) [x, v] (andIs [equation, decoded, is]) end) end)
      in impI (concl hc) (allI q (impI (concl hq) th)) end
    and class_of h = case concl h of Node (_, _, [_, t]) => t | _ => wrong "class_of"
    (* |- some p in programs. for all trees u and x, and l, g, n and c: if u is the setting for l, g and n, c is an expression whose names are in l, and x is a
       code of c, then p gives for (u, x) a right record of c *)
    fun record_law p = all_in u trees (all_in x trees (all l (all g (all n (all c (imps [setting (vu, vl, vg, vn), mem vc (listed vl), T.decodes vx vc]
          (gives_w p (pair vu vx) (fn w => record (vg, vn, vc, w)))))))))
    val nine_steps = [(variable_step, variable_input), (zero_step, zero_input), (next_step, input_form "isNextInput"), (sum_step, input_form "isSumInput"),
          (product_step, input_form "isProductInput"), (equation_step, input_form "isEquationInput"), (falsity_step, falsity_input),
          (implication_step, input_form "isImplicationInput"), (for_all_step, input_form "isForAllInput")]
    (* the symbols in the order of isObjectExpressionClosed, with their places in the recursion *)
    val clauses_ = [(0, fn [y] => A.variable y | _ => wrong "variable"), (1, fn _ => T.zero_), (6, fn _ => code_bot),
          (2, fn [a] => A.succ a | _ => wrong "next")] @ ListPair.map (fn (i, (_, f)) => (i, sy f)) ([3, 4, 5, 7], T.two_symbols) @
          [(8, fn [y, a] => A.forall y a | _ => wrong "for all")]
    val record_program = with_programs (List.map #1 nine_steps) (fn programs_ =>
      members (at_typed CR.formula_recursion (List.map #1 programs_), fn (hp, rec_) =>
        let
          val p_ = element hp
          val recursion = {hp = hp, clauses = List.map open_def (parts 9 (open_def rec_)),
                steps = ListPair.map (fn ((hj, law), (_, form)) => (hj, law, form)) (programs_, nine_steps)}
          val h_setting = assume (setting (vu, vl, vg, vn))
          val kept_ = kept p_
          fun claim c = imp (parts_in (c, kept_)) (right_ p_ c)
          fun case_of (i, f) facts =
            let val typed = List.map #1 facts val c = f (List.map element typed) val below = assume (parts_in (c, kept_))
            in impI (concl below) (case_ recursion h_setting below i c typed) end
          val for_expressions = K.least_induction ("isObjectExpressionClosed", T.expressions) claim (List.map case_of clauses_)
          val tc = assume (mem vc trees)
          val hc = assume (mem vc (listed vl))
          val step = let val below = assume (parts_in (vc, kept_))
                         val right = impI (concl hc) (impE (impE (allInE for_expressions (listed_expression hc)) below) hc)
                         val Node_ = case kept_ of Node (_, [x], [p]) => class_intro x p vc | _ => wrong "kept"
                     in allInI c trees (impI (concl below) (impEs Node_ [set_of tc, right])) end
          val all_kept = impE (allE kept_ trees_by_parts) step
          val (hx, d) = (assume (mem vx trees), assume (T.decodes vx vc))
          val th = with_total hp (two_trees (hu, hx)) (fn (hv, cv) =>
                let
                  val tc = expression_tree (listed_expression hc)
                  val right = impE (class_elim (case kept_ of Node (_, [x], _) => x | _ => c) (case kept_ of Node (_, _, [p]) => p | _ => vc) vc)
                        (allInE all_kept tc)
                  val h_reading = M.tree [hx, quoted_tree tc] (T.reading (vx, vc))
                  val q_ = pair (element h_reading) (element hv)
                  val own = intro (computed_part p_ vc q_) [hx, hv] (andIs [refl q_, d, cv])
                in opened 2 (open_def (impE (allE q_ (impE right hc)) own)) (fn ([hx', hv'], th) =>
                     let val [e, _, is] = parts 3 th
                         val t' = M.tree [hx', quoted_tree tc] (T.reading (element hx', vc))
                         val (_, e') = pair_parts (List.map set_of [h_reading, hv, t', hv']) e
                     in gives_result p_ (pair vu vx) (fn w => record (vg, vn, vc, w)) (hv, cv, move (fn w => record (vg, vn, vc, w)) (sym e') is) end
                     | _ => wrong "record_program") end)
          val premises = List.map concl [h_setting, hc, d]
        in exInI p (record_law vp) hp (allInI u trees (allInI x trees (allIs [l, g, n, c] (impIs premises th)))) end))
  end
end;
