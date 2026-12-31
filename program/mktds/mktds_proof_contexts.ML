(* program/mktds/mktds_proof_contexts.ML: programs that build proofs in PA under assumptions. Untrusted: every theorem is a value of MKTDSPedestal.thm.
   Choices: mktds_decision_programs.ML.dev.md.

   A context is a program m that takes (x, c) to a formula, "c under the assumptions x". The smallest context takes (x, c) to c. The context
   context_layer(m, y) takes ((x, h), c) to "for all y, if h, then c" under x in m. In each context programs build the proofs: of what follows by
   modus ponens, of the axioms, and of the theorems of PA. *)
use "mktds/mktds_program_steps.ML";
structure MKTDSProofContexts =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps
    structure A = MKTDSArithmetic
    structure M = MKTDSArithmeticNumbers
    structure T = MKTDSTreePrograms
    structure TP = MKTDSTreeProofs
    val (element, member_set, trees, pa, programs) = (A.element, A.member_set, M.trees, A.pa, T.programs)
    val [f, h, k, m, w, z'] = List.map V ["f", "h", "k", "m", "w", "z'"]
    val [vf, vh, vk, vm, vw, vz'] = List.map Var [f, h, k, m, w, z']
  in
    (* u is a proof of the formula "c under x" *)
    val () = define_form ("isProofUnder", ["m", "x", "c", "u"], ex_in f trees (conj (computes vm (pair vx vc) vf) (proof vu vf pa)))
    fun under m x c u = sy "isProofUnder" [m, x, c, u]
    fun gives p x q = let val w = fresh () in ex_in w trees (conj (computes p x (Var w)) (q (Var w))) end
    fun gives_w p x q = ex_in w trees (conj (computes p x vw) (q vw))
    val mp_input = tuple [vx, va, vb, vu, vv]
    val () = List.app define_form
      [("isDetachment", ["m", "k"], all_in x trees (all_in a trees (all_in b trees (all_in u trees (all_in v trees
          (imps [under vm vx (oimp va vb) vu, under vm vx va vv] (gives_w vk mp_input (under vm vx vb)))))))),
       ("isAxiomProver", ["m", "k"], all_in x trees (all_in a trees (imp (mem va pa) (gives_w vk (pair vx va) (under vm vx va))))),
       ("isTheoremProver", ["m", "c", "k"], all_in x trees (gives_w vk vx (under vm vx vc))),
       ("isContext", ["m"], conjs [is_program vm, ex_in k programs (sy "isDetachment" [vm, vk]), ex_in k programs (sy "isAxiomProver" [vm, vk])])]
    fun context m = sy "isContext" [m]
    fun theorem_prover m c k = sy "isTheoremProver" [m, c, k]

    (* ---- steps in a context, for one input ----
       hx: |- the whole input is a tree. known, constants: for run_for. xr: the run for the assumptions x.
       A judgement is a formula c with the run of a proof of it: tree: |- c in trees, proof: the run, holds: |- isProofUnder(m, x, c, u). *)
    type judgement = {tree : thm, proof : run, holds : thm}
    type opened = {m : expr, detach : thm * thm, axioms : thm * thm, is_context : thm}
    type place = {hx : thm, x : run, known : run list, constants : thm list, context : opened}
    fun formula (j : judgement) = element (#tree j)
    fun open_context h use =       (* h: |- isContext(m) *)
      let val [_, h1, h2] = parts 3 (open_def h)
      in members (h1, fn d => members (h2, fn a => use {m = set_name h, detach = d, axioms = a, is_context = h})) end
    fun program_of_context h = hd (parts 3 (open_def h))                 (* |- m in programs *)
    fun run_at (p : place) u = run_for (#hx p) (#x p :: #known p) (#constants p) u
    fun context_tree (p : place) u = M.tree (List.map #result (#x p :: #known p) @ #constants p) u
    fun opened_law law hs = at_typed (open_def_with (List.map (fn _ => fresh ()) (body_variables (concl law))) law) hs
    (* the result of the program |- k in programs at the input of the run r, from |- gives k (input) q *)
    fun given (p : place) c hk r th use = members (th, fn (hw, h) =>
          use {tree = c, proof = after (#hx p) r (hk, hw, andE1 h), holds = andE2 h})
    fun detach (p : place) (j1 : judgement) (j2 : judgement) use =
      let
        val (hk, law) = #detach (#context p)
        val (a, b) = case formula j1 of Node ("code_imp", _, [a, b]) => (a, b) | _ => raise MKTDS "detach: no implication"
        val () = if a = formula j2 then () else raise MKTDS "detach: not the premise"
        val hb = context_tree p b
        val ha = #tree j2
        val hs = [#result (#x p), ha, hb, #result (#proof j1), #result (#proof j2)]
        val th = impEs (opened_law law hs) [#holds j1, #holds j2]
        val r = tuple_run (#hx p) [#x p, run_at p a, run_at p b, #proof j1, #proof j2]
      in given p hb hk r th use end
    fun axiom (p : place) hq use =               (* hq: |- q in PA *)
      let val (hk, law) = #axioms (#context p)
          val q = element hq
          val tq = context_tree p q
      in given p tq hk (both (#hx p) (#x p) (run_at p q)) (impE (opened_law law [#result (#x p), tq]) hq) use end
    (* the constant theorem c, by the program |- k in programs, |- isTheoremProver(m, c, k) opened *)
    fun theorem (p : place) (tc, hk, law) use = given p tc hk (#x p) (opened_law law [#result (#x p)]) use

    (* ---- the parts of a context ---- *)
    val renamed = MKTDSArithmeticLaws.renamed
    fun gives_result p x q (hw, c, hq) =          (* |- gives p x q, from a result w *)
      exInI w (conj (computes p x vw) (q vw)) hw (andI2 c hq)
    fun result_is hx (r : run) q hq = gives_result (program_of r) (element hx) q (#result r, #computes r, hq)
    (* a program for the input (x1, ..., xn): hs: |- the xi are trees; r: the run for the input hx and its parts *)
    fun with_input hs f = let val hx = tuple_tree hs in f (hx, leaves hx hs (input hx)) end
    fun all_trees hs th = List.foldr (fn (h, th) => case concl h of Node (_, _, [Var x, t]) => allInI x t th | _ => raise MKTDS "all_trees") th hs
    fun some_ q (r : run) th = exInI k (q vk) (#program r) th
    (* |- some k in programs. q(k), for a definition q(k) = "for all inputs hs in trees, if premises, the program k gives ...": body gets the function that
       takes the run and |- the program gives ...; names: for the definition *)
    fun program_for_all q names hs premises body =
      let val r = ref NONE
          val th = body (fn (run, th) => (r := SOME run; th))
          val run = valOf (!r)
      in some_ q run (close_def_with names (q (program_of run)) (all_trees hs (impIs premises th))) end
    fun under_intro (m, x, c, u) (hf, h1, h2) = close_def_with [f] (under m x c u) (exInI f (conj (computes m (pair x c) vf) (proof u vf pa)) hf (andI2 h1 h2))
    fun with_formula h use = members (open_def h, fn (hf, h) => use (hf, andE1 h, andE2 h))
    val [hx, ha, hb, hc, hh, hu, hv, hz] = List.map (assume o is_tree) [vx, va, vb, vc, vh, vu, vv, vz]
    val hm = assume (is_program vm)

    (* ---- the theorems of PA in a context ----
       For each theorem c of PA one program proves c in the context m, whatever the assumptions are: by induction on the theorems, since m has the axioms
       and modus ponens. The induction is for tree_arithmetic, where each formula of a proof is a tree. *)
    val theorems_have_provers =           (* all m. isContext(m) --> all c in trees. if PA proves c, some k in programs. isTheoremProver(m, c, k) *)
      let
        val (h_context, th) = (assume (context vm), assume (proves pa vc))
        fun has_prover c = conj (is_tree c) (ex_in k programs (theorem_prover vm c vk))
        val provers = open_context h_context (fn opened =>
          let
            fun prover hc more body = andI2 hc (program_for_all (theorem_prover vm (element hc)) [x, w] [hx] [] (fn done =>
                  body {hx = hx, x = input hx, known = [], constants = hc :: more, context = opened} (fn (j : judgement) =>
                    done (#proof j, result_is hx (#proof j) (under vm vx (element hc)) (#holds j)))))
            fun base _ h = let val h = A.out_of h in prover (andE2 h) [] (fn p => axiom p (andE1 h)) end
            fun step (a, b) h1 h2 =
              let val sets = [set_ b, member_set (andE1 h2)]
              in members (andE2 h1, fn (hk1, law1) => members (andE2 h2, fn (hk2, law2) =>
                   prover (M.tree (MKTDSJudgements.tree_parts sets (andE1 h1)) b) [andE1 h2] (fn p => fn use =>
                     theorem p (andE1 h1, hk1, law1) (fn j1 => theorem p (andE1 h2, hk2, law2) (fn j2 => detach p j1 j2 use))))) end
            val proved = move (proves TP.tree_pa) (TP.is_part hc) (impE (allE vc TP.tree_theory_proves_parts) th)
          in andE2 (induction TP.tree_pa (x, has_prover vx) base step proved) end)
      in allI m (impI (concl h_context) (allInI c trees (impI (concl th) provers))) end
    (* The program that proves a constant theorem c. [WHY] It is chosen before the input, since a program that is chosen for one input is not the
       same for all inputs. tc: |- c in trees, th: |- PA proves c *)
    fun with_prover (context : opened) (tc, th) use = 
      members (impE (allInE (impE (allE (#m context) theorems_have_provers) (#is_context context)) tc) th, fn (hk, law) => use (tc, hk, law))
    (* a derivation: a judgement, a member of PA, a theorem of PA with its prover, or one derivation applied to others *)
    datatype step = J of judgement | Ax of thm | Th of thm * thm * thm | Mp of step * step
    fun derive_in p s use = case s of
        J j => use j | Ax h => axiom p h use | Th t => theorem p t use
      | Mp (s, t) => derive_in p s (fn j1 => derive_in p t (fn j2 => detach p j1 j2 use))

    (* ---- the smallest context ---- *)
    val identity_context = T.form 3 []
    fun part_right (hx, hc) = let val (x, c) = (element hx, element hc)
      in T.compute 5 (T.form 3 [], pair x c, c) (List.map member_set [hx, hc]) [x, c] [hx, hc] end
    fun part_left (hx, hc) = let val (x, c) = (element hx, element hc)
      in T.compute 3 (T.form 2 [], pair x c, x) (List.map member_set [hx, hc]) [x, c] [hx, hc] end
    val under_nothing =          (* all x c in trees, u. "c under x" is c *)
      let
        val (l, r) = (under identity_context vx vc vu, proof vu vc pa)
        val into = impI r (under_intro (identity_context, vx, vc, vu) (hc, part_right (hx, hc), assume r))
        val out = impI l (with_formula (assume l) (fn (hf, c, p) =>
          move (fn w => proof vu w pa) (unique (List.map member_set [hf, hx, hc]) (c, part_right (hx, hc))) p))
      in all_trees [hx, hc] (allI u (iffI out into)) end
    fun nothing_out hx hc h = case concl h of Node (_, _, [_, _, _, u]) => impE (iffE1 (allE u (allInE (allInE under_nothing hx) hc))) h | _ => raise MKTDS "nothing_out"
    fun nothing_in hx hc p = case concl p of Node (_, _, [u, _, _]) => impE (iffE2 (allE u (allInE (allInE under_nothing hx) hc))) p | _ => raise MKTDS "nothing_in"
    val identity_is_context =
      let
        val m = identity_context
        val detachment = with_input [hx, ha, hb, hu, hv] (fn (hi, parts) =>
          let val (h1, h2) = (assume (under m vx (oimp va vb) vu), assume (under m vx va vv))
              val r = run_for hi parts [] (by_mp vu vv)
              val sets = List.map member_set [hx, ha, hb, hu, hv]
              val p = impEs (at_with sets [pa, vu, vv, va, vb] mp_lemma) [nothing_out hx (M.tree [ha, hb] (oimp va vb)) h1, nothing_out hx ha h2]
              val th = result_is hi r (under m vx vb) (nothing_in hx hb p)
              val th = all_trees [hx, ha, hb, hu, hv] (impIs [concl h1, concl h2] th)
          in some_ (fn k => sy "isDetachment" [m, k]) r (close_def_with [x, a, b, u, v, w] (sy "isDetachment" [m, program_of r]) th) end)
        val axioms = with_input [hx, ha] (fn (hi, parts) =>
          let val h = assume (mem va pa)
              val r = run_for hi parts [] (by_axiom va)
              val th = result_is hi r (under m vx va) (nothing_in hx ha (impE (at_with [member_set ha] [pa, va] axiom_lemma) h))
          in some_ (fn k => sy "isAxiomProver" [m, k]) r (close_def_with [x, a, w] (sy "isAxiomProver" [m, program_of r]) (all_trees [hx, ha] (impI (concl h) th))) end)
      in close_def_with [k] (context m) (andIs [T.program 3 [], detachment, axioms]) end

    (* ---- one more assumption ----
       context_layer(m, y) takes (z, c) to what m gives for (x, "for all y, if h, then c"), where x and h are the parts of z *)
    fun under_all y h c = A.forall y (oimp h c)
    val hy = assume (is_tree vy)
    val sort_y = mem vy A.names
    val hx' = hx and hh' = hh
    val (is_left, is_right) = (computes (T.form 2 []) vz vx, computes (T.form 3 []) vz vh)
    val (cl, cr) = (assume is_left, assume is_right)
    fun layer_run (hg, cg) =            (* cg: |- m has the result g for (x, for all y, if h, then c) *)
      with_input [hz, hc] (fn (hi, [rz, rc]) =>
          let val rx = after hi rz (T.program 2 [], hx, cl) val rh = after hi rz (T.program 3 [], hh, cr)
              val r = run_for hi [rx, rh, rc] [hy] (pair vx (under_all vy vh vc))
          in after hi r (hm, hg, cg) end | _ => raise MKTDS "layer_run")
    val ht_ = M.tree [hx, hy, hh, hc] (pair vx (under_all vy vh vc))
    fun some_formula use = with_total hm ht_ use
    val () = define_term ("context_layer", ["m", "y"], program_of (layer_run (assume (is_tree vf), assume (computes vm (element ht_) vf))))
    val () = constructors := !constructors @ ["context_layer"]
    fun layer m y = sy "context_layer" [m, y]
    val layer_def = unfold [] (layer vm vy)
    val layer_vars = [hm, hy, hz, hx, hh, hc]
    val layer_types = [(m, programs), (y, trees), (z, trees), (x, trees), (h, trees), (c, trees)]
    fun for_all_typed ts th = List.foldr (fn ((x, t), th) => allInI x t th) th ts
    val layer_is_program = allInI m programs (allInI y trees (move is_program (sym layer_def)
          (#program (layer_run (hx, let val c = computes vm (element ht_) vx in assume c end)))))

    val under_layer =            (* "c under z in the layer" is "for all y, if h, then c" under x *)
      let
        val g_ = under_all vy vh vc
        val (l, r) = (under (layer vm vy) vz vc vu, under vm vx g_ vu)
        fun whole (hg, cg) = move (fn w => computes w (pair vz vc) (element hg)) (sym layer_def) (#computes (layer_run (hg, cg)))
        val into = impI r (with_formula (assume r) (fn (hg, cg, p) => under_intro (layer vm vy, vz, vc, vu) (hg, whole (hg, cg), p)))
        val out = impI l (with_formula (assume l) (fn (hf, cf, p) => some_formula (fn (hg, cg) =>
          let val sets = List.map member_set [hf, hg, hz, hc, allInE (allInE (renamed layer_is_program) hm) hy]
              val e = unique sets (cf, whole (hg, cg))
          in under_intro (vm, vx, g_, vu) (hg, cg, move (fn w => proof vu w pa) e p) end)))
      in for_all_typed layer_types (impIs [is_left, is_right] (allI u (iffI out into))) end

    (* ---- members of PA; sets_: from the terms that are trees ---- *)
    fun plain_axiom q m = up_to ["axiom_k", "axiom_s", "axiom_dn"] (mem q pa) m
    fun propositional_member name (a, b, c) ts =
      let val sets = List.map member_set ts
          val [sa, sb, sc] = List.map (is_set sets) [a, b, c]
          val q = sy name (case name of "axiom_k" => [a, b] | "axiom_s" => [a, b, c] | _ => [a])
          val opened_ = case name of "axiom_k" => oimp a (oimp b a) | "axiom_s" => oimp (oimp a (oimp b c)) (oimp (oimp a b) (oimp a c)) | _ => oimp (oneg (oneg a)) a
      in plain_axiom opened_ (A.axiom_member "propositional_axioms" q [sa, sb, sc] [a, b, c] [sa, sb, sc, refl q]) end
    fun axiom_k ts (a, b) = propositional_member "axiom_k" (a, b, zero) ts
    fun axiom_s ts (a, b, c) = propositional_member "axiom_s" (a, b, c) ts
    fun distribution_member hy ts (a, b) =
      let val y = element hy val sets = member_set hy :: List.map member_set ts
          val q = oimp (A.forall y (oimp a b)) (oimp (A.forall y a) (A.forall y b))
      in A.axiom_member "distribution_axioms" q sets [y, a, b] [hy, is_set sets a, is_set sets b, refl q] end
    fun general_member hy hq =       (* |- (for all y, q) in PA, from |- y in names and |- q in PA *)
      let val u = A.forall (element hy) (element hq)
      in A.in_least (u, pa) (is_set [member_set hy, member_set hq] u) (fn (cs, lift) => allInE (allInE (List.last cs) hy) (lift hq)) end
    (* "for all y, if h, then b" from two such derivations, for a --> b and for a *)
    fun under_mp hy ts (h, a, b) s1 s2 =
      let val [p, q] = [oimp h (oimp a b), oimp (oimp h a) (oimp h b)]
          val first = Mp (Mp (Ax (distribution_member hy ts (p, q)), Ax (general_member hy (axiom_s ts (h, a, b)))), s1)
      in Mp (Mp (Ax (distribution_member hy ts (oimp h a, oimp h b)), first), s2) end
    (* "for all y, if h, then a", from a derivation of "for all y, a" *)
    fun weakened hy ts (h, a) s = Mp (Mp (Ax (distribution_member hy ts (a, oimp h a)), Ax (general_member hy (axiom_k ts (a, h)))), s)

    val layer_is_context =       (* all y in names. all m. isContext(m) --> isContext(context_layer(m, y)) *)
      let
        val hy = assume sort_y
        val ty = M.name_tree hy
        val h_context = assume (context vm)
        val hm = program_of_context h_context
        val m' = layer vm vy
        (* the parts of the assumptions z, for the input hi *)
        fun inside opened hi rz constants known use =
          with_total (T.program 2 []) hz (fn (hx, cl) => with_total (T.program 3 []) hz (fn (hh, cr) =>
            let val rx = after hi rz (T.program 2 [], hx, cl) val rh = after hi rz (T.program 3 [], hh, cr)
                fun law hc u = allE u (impEs (at_typed under_layer [hm, ty, hz, hx, hh, hc]) [cl, cr])
                fun out hc th = case concl th of Node (_, _, [_, _, _, u]) => impE (iffE1 (law hc u)) th | _ => raise MKTDS "out"
                fun into hc th = case concl th of Node (_, _, [_, _, _, u]) => impE (iffE2 (law hc u)) th | _ => raise MKTDS "into"
                val p = {hx = hi, x = rx, known = rh :: known, constants = ty :: constants, context = opened}
            in use (p, hh, out, into) end))
        fun close_result (p : place) hi into q hc (j : judgement) = result_is hi (#proof j) q (into hc (#holds j))
        fun wrong _ = raise MKTDS "layer_is_context"
        val h = assume (mem va pa)
        val th = open_context h_context (fn opened =>
          let
            val detachment = with_input [hz, ha, hb, hu, hv] (fn (hi, parts as [rz, _, _, ru, rv]) =>
              let val (h1, h2) = (assume (under m' vz (oimp va vb) vu), assume (under m' vz va vv))
              in program_for_all (fn k => sy "isDetachment" [m', k]) [z, a, b, u, v, w] [hz, ha, hb, hu, hv] [concl h1, concl h2] (fn done =>
                   inside opened hi rz [] parts (fn (p, hh, out, into) =>
                     let val h = element hh
                         val ts = [ty, hh, ha, hb]
                         fun known_ r hc th = J {tree = M.tree (hc :: ts) (under_all vy h (element hc)), proof = r, holds = out hc th}
                     in derive_in p (under_mp hy ts (h, va, vb) (known_ ru (M.tree ts (oimp va vb)) h1) (known_ rv ha h2)) (fn j =>
                          done (#proof j, result_is hi (#proof j) (under m' vz vb) (into hb (#holds j)))) end)) end | _ => wrong ())
            val axioms = with_input [hz, ha] (fn (hi, parts as [rz, _]) =>
              program_for_all (fn k => sy "isAxiomProver" [m', k]) [z, a, w] [hz, ha] [concl h] (fn done =>
                inside opened hi rz [] parts (fn (p, hh, _, into) =>
                  derive_in p (weakened hy [ty, hh, ha] (element hh, va) (Ax (general_member hy h))) (fn j =>
                    done (#proof j, result_is hi (#proof j) (under m' vz va) (into ha (#holds j)))))) | _ => wrong ())
            val program_ = allInE (allInE (renamed layer_is_program) hm) ty
          in close_def_with [k] (context m') (andIs [program_, detachment, axioms]) end)
      in allInI y A.names (allI m (impI (concl h_context) th)) end

    (* ---- the new assumption, and what holds without it ---- *)
    fun layer_law hs =           (* hs: |- m in programs and |- y, x, h, c in trees. |- all u. c under (x, h) in the layer <-> ... *)
      let val [hm, hy, hx, hh, hc] = hs
          val hz = M.tree [hx, hh] (pair (element hx) (element hh))
      in impEs (at_typed under_layer [hm, hy, hz, hx, hh, hc]) [part_left (hx, hh), part_right (hx, hh)] end
    fun out_of_layer hs th = case concl th of Node (_, _, [_, _, _, u]) => impE (iffE1 (allE u (layer_law hs))) th | _ => raise MKTDS "out_of_layer"
    fun into_layer hs th = case concl th of Node (_, _, [_, _, _, u]) => impE (iffE2 (allE u (layer_law hs))) th | _ => raise MKTDS "into_layer"
    fun assumption_input k = gives_w k (pair vx vh) (under (layer vm vy) (pair vx vh) vh)
    fun lift_input k = gives_w k (tuple [vx, vh, vc, vu]) (under (layer vm vy) (pair vx vh) vc)
    val () = List.app define_form
      [("isAssumptionProver", ["m", "y", "k"], all_in x trees (all_in h trees (assumption_input vk))),
       ("isLift", ["m", "y", "k"], all_in x trees (all_in h trees (all_in c trees (all_in u trees
          (imps [not_free vy vc, under vm vx vc vu] (lift_input vk))))))]
    fun vacuous_member hy sc no = let val (y, c) = (element hy, case concl sc of Node (_, _, [c]) => c | c => c) val q = oimp c (A.forall y c)
      in A.axiom_member "vacuous_axioms" q [member_set hy, sc] [y, c] [hy, sc, no, refl q] end
    val (assumption_provers, lifts) =      (* all y in names. all m. isContext(m) --> there are such programs *)
      let
        val hy = assume sort_y
        val ty = M.name_tree hy
        val h_context = assume (context vm)
        val hm = program_of_context h_context
        fun closed_ th = allInI y A.names (allI m (impI (concl h_context) th))
        fun q name k = sy name [vm, vy, k]
        val first = open_context h_context (fn opened => with_input [hx, hh] (fn (hi, parts as [rx, _]) =>
          program_for_all (q "isAssumptionProver") [x, h, w] [hx, hh] [] (fn done =>
            let val p = {hx = hi, x = rx, known = parts, constants = [ty], context = opened}
                fun ax m = Ax (general_member hy m)
            in derive_in p (under_mp hy [ty, hh] (vh, oimp vh vh, vh) (ax (axiom_k [hh] (vh, oimp vh vh))) (ax (axiom_k [hh] (vh, vh)))) (fn j =>
                 done (#proof j, result_is hi (#proof j) (under (layer vm vy) (pair vx vh) vh) (into_layer [hm, ty, hx, hh, hh] (#holds j)))) end)
            | _ => raise MKTDS "assumption_provers"))
        val (no, holds_) = (assume (not_free vy vc), assume (under vm vx vc vu))
        val second = open_context h_context (fn opened => with_input [hx, hh, hc, hu] (fn (hi, parts as [rx, _, _, ru]) =>
          program_for_all (q "isLift") [x, h, c, u, w] [hx, hh, hc, hu] [concl no, concl holds_] (fn done =>
            let val p = {hx = hi, x = rx, known = parts, constants = [ty], context = opened}
                val every = Mp (Ax (vacuous_member hy (member_set hc) no), J {tree = hc, proof = ru, holds = holds_})
            in derive_in p (weakened hy [ty, hh, hc] (vh, vc) every) (fn j =>
                 done (#proof j, result_is hi (#proof j) (under (layer vm vy) (pair vx vh) vc) (into_layer [hm, ty, hx, hh, hc] (#holds j)))) end)
            | _ => raise MKTDS "lifts"))
      in (closed_ first, closed_ second) end
  end
end;
