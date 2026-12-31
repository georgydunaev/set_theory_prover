(* program/mktds/mktds_tower_program.ML: Example 4 of S. Artemov, arXiv:2403.12272: a program lists the axioms of the union of PA, PA + Con(PA), ..., so
   section 4.1 holds for this union. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_program_runs.ML.dev.md, "Example 4". *)
use "mktds/mktds_consistency_tower.ML";
use "mktds/mktds_tree_encodings.ML";
use "mktds/mktds_theory_listings.ML";
structure MKTDSTowerProgram =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSProofContexts MKTDSTreeEncodings MKTDSTheoryListings
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure I = MKTDSIteratedConsistency
    structure M = MKTDSArithmeticNumbers
    structure Pr = MKTDSProvability
    structure T = MKTDSTreePrograms
    structure Tower = MKTDSConsistencyTower
    structure W = MKTDSTheoryTowers
    val (element, member_set, trees, omega) = (A.element, A.member_set, M.trees, W.omega)
    fun wrong s = raise MKTDS ("tower_program: " ^ s)
    val (quotation, programs) = (Pr.quotation, T.programs)
    val [x, a, b, u, t, w, n] = List.map V ["x", "a", "b", "u", "t", "w", "n"]
    val [vx, va, vb, vu, vt, vw, vn] = List.map Var [x, a, b, u, t, w, n]
    val [hx, ha, hb, hu, ht] = List.map (assume o is_tree) [vx, va, vb, vu, vt]
    val h0 = M.tree [] zero
    val h1 = M.tree [] (one zero)
    fun two (h, k) = M.tree [h, k] (pair (element h) (element k))
    val [e, s, j, w'] = List.map V ["e", "s", "j", "@w"]
    val [ve, vs, vj, vw'] = List.map Var [e, s, j, w']
  in
    (* ---- the programs for the next formula of the iteration, and for its consistency ----
       consistency_with(a) is, for a tree a, the formula "PA does not prove a --> falsity". from_code h make: |- for the code e in h, some program gives
       for e what make says; make gets the run of the code e and that of a code of the quotation of the formula. *)
    val hs' = assume (is_tree vs)
    val said = oneg (Pr.provable (quotation (oimp vs code_bot)))
    val said_is = allInE (MKTDSArithmeticLaws.renamed (allInI a trees I.consistency_is)) hs'          (* |- consistency_with(s) = said *)
    fun from_codes goal us make =      (* |- some j in programs. for all codes e of trees s, goal(j) *)
      let
        val he = assume (encodes ve vs)
      in members (quotation_program, fn (hq, q_law) =>
          let val hw = assume (encodes vw' (quotation vs))
          in with_codes [value_tree he] [he, hw] us (fn code => fn constants =>
            let
              val ran : thm option ref = ref NONE
              val th = members (impE (allInE (allInE (MKTDSArithmeticLaws.renamed q_law) (code_tree he)) (value_tree he)) (decodes_to he), fn (hw1, h) =>
                let
                  val hx = code_tree he
                  val start = input hx
                  val r = after hx (both hx (constant hx h0) start) (hq, hw1, andE1 h)
                  val (r', facts) = make (hx, [start, r], constants) (fn u => 
                        impE (impE (allE (element hw1) (allI w' (impI (concl hw) (impI (concl he) (code u))))) (andE2 h)) he)
                in ran := SOME (#program r'); claim_result r' ve facts end)
            in exInI j (goal vj) (valOf (!ran)) (allIs [e, s] (impI (concl he) (impE (impI (is_tree vs) th) (value_tree he)))) end) end) end
    and claim_result (r : run) e_ (q, facts) = gives_result (program_of r) e_ q (#result r, #computes r, facts)
    fun next_codes j = all e (all s (imp (encodes ve vs) (gives_w j ve (fn w => encodes w (I.and_its_consistency vs)))))
    fun consistency_values j = all e (all s (imp (encodes ve vs) (gives_w j ve (fn w => eq w (I.consistency_with vs)))))
    val next_program =
      let val u = sy "code_and" [vs, said]
      in from_codes next_codes [u] (fn (hx, runs, constants) => fn code =>
           let val h = code u
               val e' = trans (unfold [] (I.and_its_consistency vs)) (cong (fn w => sy "code_and" [vs, w]) said_is)
           in (run_for hx runs constants (code_of h), (fn w => encodes w (I.and_its_consistency vs), move (encodes (code_of h)) (sym e') h)) end) end
    val consistency_program =
      from_codes consistency_values [said] (fn (hx, runs, constants) => fn code =>
        let val h = code said
            val r = after hx (both hx (constant hx h0) (run_for hx runs constants (code_of h))) (decoder_is_program, value_tree h, decodes_to h)
        in (r, (fn w => eq w (I.consistency_with vs), sym said_is)) end)

    (* ---- the program that lists the axioms ----
       For a tree x its first program gives a code of A(n), where n counts the steps to the right down to a leaf. *)
    val hn = assume (mem vn omega)
    fun has_code p x n = gives_w p (pair zero x) (fn w => encodes w (I.iterated n))
    fun lists p = conj (all_in x trees (ex_in n omega (computes p vx (I.consistency_with (I.iterated vn)))))
                       (all_in n omega (ex_in x trees (computes p vx (I.consistency_with (I.iterated vn)))))
    val axioms_have_program =          (* some p in programs. its results for trees are the formulas "PA with the axiom A(n) is consistent" *)
      members (allInE (MKTDSArithmeticLaws.renamed trees_have_codes) (M.tree [] (oimp code_bot code_bot)), fn (_, c0) =>
      members (next_program, fn (hj, j_law) => members (consistency_program, fn (hk, k_law) =>
        let
          val hc = code_tree c0
          fun second (hs, ht) (r1, r2) ((hy, c) : thm * thm) =
            let val (l, r) = (two (h0, two (hs, ht)), two (r1, r2)) val whole = two (l, r)
            in after whole (right whole (right whole (input whole) (l, r)) (r1, r2)) (hj, hy, c) end
          val [y1, y2] = List.map (assume o is_tree o Var o V) ["@y1", "@y2"]
          val p2 = #program (second (hx, ha) (y1, y2) (hb, assume (computes (element hj) (element y2) vb)))
          val both_ = (#program (constant h0 hc), p2)
          val hp = T.program 6 [#1 both_, #2 both_]
          val p = element hp
          fun at_code h e = move (fn w => encodes (code_of h) w) (sym e) h
          fun base hx l = gives_result p (pair zero (element hx)) (fn w => encodes w (I.iterated zero))
                            (hc, recursion_at_leaf both_ (h0, hx) l (hc, #computes (constant (two (h0, hx)) hc)), at_code c0 I.iteration_begins)
          (* from the results for s and t, that for t a code of A(m): the result for (s, t) is a code of A(m + 1) *)
          fun next (hs, ht) hm (r1, c1) (r2, c2, h) =
            members (impE (at_with [] [element r2, I.iterated (set_name (member_set hm))] (MKTDSArithmeticLaws.renamed j_law)) h, fn (hy, h') =>
              let val r = second (hs, ht) (r1, r2) (hy, andE1 h')
                  val x = pair (element hs) (element ht)
              in gives_result p (pair zero x) (fn w => encodes w (I.iterated (MKTDSArithmeticModel.next (set_name (member_set hm)))))
                   (hy, recursion_at_pair both_ (h0, hs, ht) (r1, c1) (r2, c2) (hy, #computes r), at_code (andE2 h') (allInE I.iteration_goes_on hm)) end)
          fun claim x = ex_in n omega (has_code p x vn)
          fun node (hs, ih1) (ht, ih2) = members (ih1, fn (_, g1) => members (g1, fn (r1, h1) => members (ih2, fn (hm, g2) => members (g2, fn (r2, h2) =>
              exInI n (has_code p (pair (element hs) (element ht)) vn) (W.next_natural hm) (next (hs, ht) hm (r1, andE1 h1) (r2, andE1 h2, andE2 h2))))))
          val each_tree = E.induction ("isTreeClosed", trees, x, claim)
                [(0, fn _ => h0, fn _ => exInI n (has_code p zero vn) W.zero_natural (base h0 T.zero_leaf)),
                 (0, fn _ => h1, fn _ => exInI n (has_code p (one zero) vn) W.zero_natural (base h1 T.one_leaf)),
                 (2, fn hs => two (hd hs, List.last hs), fn ps => node (hd ps) (List.last ps))]
          fun some n = ex_in x trees (has_code p vx n)
          val each_number = allInI n omega (W.natural_induction (n, some vn) (exInI x (has_code p vx zero) h0 (base h0 T.zero_leaf))
                (fn hm => fn ih => members (ih, fn (ht, g) => members (g, fn (r2, h2) =>
                   exInI x (has_code p vx (MKTDSArithmeticModel.next (set_name (member_set hm)))) (two (ht, ht)) (next (ht, ht) hm (r2, andE1 h2) (r2, andE1 h2, andE2 h2))))) hn)
          (* then the second program *)
          val last = T.program 5 [hk, T.program 5 [hp, T.program 4 [T.program 0 [h0], T.program 1 []]]]
          fun finished hx hm g = members (g, fn (hw, h) =>
            members (impE (at_with [] [element hw, I.iterated (set_name (member_set hm))] (MKTDSArithmeticLaws.renamed k_law)) (andE2 h), fn (hy, h') =>
              move (computes (element last) (element hx)) (andE2 h') (#computes (after hx (after hx (both hx (constant hx h0) (input hx)) (hp, hw, andE1 h)) (hk, hy, andE1 h')))))
          val left_ = allInI x trees (members (allInE (MKTDSArithmeticLaws.renamed each_tree) hx, fn (hm, g) =>
                exInI n (computes (element (last)) vx (I.consistency_with (I.iterated vn))) hm (finished hx hm g)))
          val right_ = allInI n omega (members (allInE (MKTDSArithmeticLaws.renamed each_number) hn, fn (hx', g) =>
                exInI x (computes (element (last)) vx (I.consistency_with (I.iterated vn))) hx' (finished hx' hn g)))
        in exInI u (lists vu) (last) (andI2 left_ right_) end)))

    (* ---- the union of PA, PA + Con(PA), ... is a theory that a program lists ---- *)
    val union = image Tower.tower omega
    val union_has_listing =
      members (axioms_have_program, fn (hp, h) =>
        let
          val p = element hp
          val (each_tree, each_number) = (andE1 h, andE2 h)
          val axioms = MKTDSProgramRuns.listed_axioms p
          val sa = assume (set va)
          fun con n = I.consistency_with (I.iterated n)
          val con_set = member_set (allInE (MKTDSArithmeticLaws.renamed (allInI a trees I.consistency_tree)) (andE1 (allInE I.iteration_is_true hn)))
          val added = ex_in n omega (eq va (con vn))
          val cases = disj (mem va A.pa) added
          (* the elements of the theory n are elements of PA or added axioms *)
          val in_stage = mem va (Tower.stage vn)
          fun p_ n = imp (mem va (Tower.stage n)) cases
          val below = W.natural_induction (n, p_ vn)
                (impI (mem va (Tower.stage zero)) (orI1 added (impE (iffE1 (allSetE Tower.stages_begin sa)) (assume (mem va (Tower.stage zero))))))
                (fn hm => fn ih => let val m = element hm val t = mem va (Tower.stage (MKTDSArithmeticModel.next m))
                   in impI t (orE2 (impE (iffE1 (allSetE (allInE (MKTDSArithmeticLaws.renamed Tower.stages_go_on) hm) sa)) (assume t))
                        (impE ih (assume (mem va (Tower.stage m))))
                        (orI2 (mem va A.pa) (exInI n (eq va (con vn)) hm (assume (eq va (con m)))))) end) hn
          val h_union = assume (mem va union)
          fun stage_is n = unfold [] (Tower.stage n)
          val out_ = obtain (A.out_of h_union) (fn (_, h) => 
            let val hm = andE1 h val m = element hm
                val inside = A.into_class (va, image Tower.tower (one m)) sa (fn goal => case goal of
                  Node ("ExIn", [y], [_, p]) => exInI y p (impE (allE m MKTDSSelectorProofs.self_member) (member_set hm)) (andE2 h) | _ => wrong "union")
            in impE (allInE (MKTDSArithmeticLaws.renamed (allInI n omega below)) hm) (move (mem va) (sym (stage_is m)) inside) end)
          (* an element of the theory n is one of the union *)
          fun into_union hm h =
            let val m = element hm
            in obtain (A.out_of (move (mem va) (stage_is m) h)) (fn (x', h) =>
                 let val e = MKTDSTruthClasses.in_one (andE1 h)
                 in A.into_class (va, union) sa (fn goal => case goal of
                      Node ("ExIn", [y], [_, p]) => exInI y p hm (move (fn w => mem (pair w va) Tower.tower) e (andE2 h)) | _ => wrong "union") end) end
          val from_pa = into_union W.zero_natural (impE (iffE2 (allSetE Tower.stages_begin sa)) (assume (mem va A.pa)))
          val from_added = members (assume added, fn (hm, e) =>
            let val m = element hm
            in into_union (W.next_natural hm) (impE (iffE2 (allSetE (allInE (MKTDSArithmeticLaws.renamed Tower.stages_go_on) hm) sa)) (orI2 (mem va (Tower.stage m)) e)) end)
          (* the results of p *)
          val h_axiom = assume (mem va axioms)
          val axiom_out = members (A.out_of h_axiom, fn (hx', c) => members (allInE (MKTDSArithmeticLaws.renamed each_tree) hx', fn (hm, c') =>
            exInI n (eq va (con vn)) hm (unique [member_set hp, member_set hx', sa, impE (allInE (MKTDSArithmeticLaws.renamed (allInI n omega (impI (eq zero zero) con_set))) hm) (refl zero)] (c, c'))))
          val axiom_in = members (assume added, fn (hm, e) => members (allInE (MKTDSArithmeticLaws.renamed each_number) hm, fn (hx', c) =>
            A.into_class (va, axioms) sa (fn goal => case goal of
              Node ("ExIn", [y], [_, q]) => exInI y q hx' (move (fn w => computes p (element hx') w) (sym e) c) | _ => wrong "axioms")))
          fun same _ = by [impI (concl h_union) out_, impI (mem va A.pa) from_pa, impI added from_added, impI (concl h_axiom) axiom_out, impI added axiom_in]
                          (iff (mem va union) (disj (mem va A.pa) (mem va axioms)))
        in exI u (is_listing vu union) p (listing hp union same) end)
    val union_proves_consistency_scheme =         (* all p. if p lists the union: the union proves its consistency scheme *)
      allI (V "p") (at_with [] [Var (V "p"), union] listing_proves_consistency_scheme)
    val union_does_not_prove_consistency =        (* all p. if p lists the union: the union does not prove its consistency as one formula *)
      let val h = assume (is_listing (Var (V "p")) union)
      in allI (V "p") (impI (concl h) (impEs (at_with [] [Var (V "p"), union] listing_does_not_prove_consistency) [h, Tower.union_is_consistent])) end
  end
end;
