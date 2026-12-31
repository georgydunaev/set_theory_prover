(* program/mktds/mktds_rule_programs.ML: programs that take proofs in PA and give a proof in PA: one program for each rule, for all formulas. Untrusted: every
   theorem is a value of MKTDSPedestal.thm. Choices: mktds_rule_programs.ML.dev.md.

   A rule has typed inputs hs (|- x in trees, names, pa_terms ...), side conditions, premises a1 ... an and a conclusion c, all made of the inputs. It says:
   some k in programs. for all hs, for all u1 ... un in trees, if the side conditions hold and each ui is a proof of ai in PA, then k gives for the input
   (x1, (..., (u1, ..., un))) a proof of c. The formulas are inputs, so the program puts the axioms of PA together from them. *)
use "mktds/mktds_decision_programs.ML";
use "mktds/mktds_extension_arithmetic.ML";
structure MKTDSRulePrograms =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSProofContexts
    structure A = MKTDSArithmetic
    structure D = MKTDSDecisionPrograms
    structure K = MKTDSArithmeticBounds
    structure M = MKTDSArithmeticNumbers
    structure T = MKTDSTreePrograms
    val (element, member_set, trees, pa, programs) = (A.element, A.member_set, M.trees, A.pa, T.programs)
    val k = V "k" val vk = Var k
  in
    fun gives_proof c w = proof w c pa

    (* ---- inputs of other classes of trees ---- *)
    val terms_are_trees = K.least_induction ("isTermClosed", A.terms) (fn u => mem u trees)
      [fn hs => let val h = #1 (hd hs) in M.tree [M.name_tree h] (A.variable (element h)) end, fn _ => M.tree [] A.pa_zero,
       fn hs => let val h = valOf (#2 (hd hs)) in M.tree [h] (A.succ (element h)) end,
       fn hs => let val [h, h'] = List.map (valOf o #2) hs in M.tree [h, h'] (A.plus (element h) (element h')) end,
       fn hs => let val [h, h'] = List.map (valOf o #2) hs in M.tree [h, h'] (A.times (element h) (element h')) end]
    val tree_classes = ref [(trees, NONE), (A.numerals, SOME T.numerals_are_trees), (A.names, SOME M.names_are_trees), (A.terms, SOME terms_are_trees)]
    fun class_of h = case concl h of Node (_, _, [_, t]) => t | _ => raise MKTDS "class_of"
    (* a new class of inputs, from |- for all x in the class, x in trees *)
    fun add_class th = case concl th of Node (_, _, t :: _) => tree_classes := (t, SOME th) :: !tree_classes | _ => raise MKTDS "add_class"
    fun as_tree h = case List.find (fn (t, _) => t = class_of h) (!tree_classes) of
        SOME (_, NONE) => h | SOME (_, SOME th) => allInE th h | NONE => raise MKTDS "as_tree: a class without a theorem"
    (* exists_program of MKTDSDecisionPrograms for all these classes:
       |- some k in programs. for all hs, if premises, k gives for the input a result w with q w. body gets the tree of the input, the runs of the hs, and the
       function for the end, which takes a run and |- q of its result *)
    fun exists_program hs premises input_ q body =
      let
        val ts = List.map as_tree hs
        val hi = M.tree ts input_
        val run_ = ref NONE
        val th = body (hi, leaves hi ts (input hi)) (fn (r, h) => (run_ := SOME r; result_is hi r q h))
        val run = valOf (!run_)
        val text = D.typed_all hs (imps premises (gives_w vk input_ q))
      in exInI k text (#program run) (all_trees hs (impIs premises th)) end

    (* ---- rules from derivations ----
       Premise i: the premise ai (from 1). Assumed a: the assumption that Lam (a, _) takes away. Axiom: |- q in pa, for a q made of the inputs.
       Theorem: a closed |- PA proves c, whose proof is a constant of the program. *)
    datatype step = Premise of int | Assumed of expr | Lam of expr * step | App of step * step | Classical of expr | Axiom of thm | Theorem of thm
    val connectives = ["code_neg", "code_and", "code_or", "code_iff"]
    fun in_connectives e = case e of
        Node (s, [], es) => if member s connectives then in_connectives (definiens (unfold [] e)) else Node (s, [], List.map in_connectives es)
      | _ => e
    fun up_to_connectives q th = up_to (formula_symbols @ connectives) q th
    fun proof_facts th = case concl th of Node ("isProofOf", _, [u, a, _]) => (u, a) | _ => raise MKTDS "proof_facts"
    fun opened_proof th = let val (u, a) = proof_facts th in up_to_connectives (proof u (in_connectives a) pa) th end
    (* the closed theorems of a derivation get constant proofs, before the program is made: use gets their trees and the derivation without Theorem *)
    fun with_theorems s use = case s of
        Theorem th => let val c = case concl th of Node (_, _, [_, c]) => c | _ => raise MKTDS "Theorem"
                      in members (impE (allInE (MKTDSArithmeticLaws.renamed MKTDSTreeProofs.trees_have_tree_proofs) (M.tree [] c)) th, fn (hu, h) =>
                           use ([hu], MKTDSProofCodes.Known (opened_proof h))) end
      | Lam (a, s) => with_theorems s (fn (ts, d) => use (ts, MKTDSProofCodes.Lam (in_connectives a, d)))
      | App (s, t) => with_theorems s (fn (ts, d) => with_theorems t (fn (ts', d') => use (ts @ ts', MKTDSProofCodes.App (d, d'))))
      | Assumed a => use ([], Hyp (in_connectives a)) | Classical a => use ([], MKTDSProofCodes.Classical (in_connectives a))
      | Axiom h => let val q = element h
                   in use ([], MKTDSProofCodes.Known (opened_proof (impE (at_with [member_set h] [pa, q] axiom_lemma) h))) end
      | Premise i => use ([], Hyp (Var (V ("@" ^ Int.toString i))))       (* its place, filled when the proofs are there *)
    fun fill proofs d = case d of
        Hyp (Var (V s)) => if String.isPrefix "@" s then MKTDSProofCodes.Known (List.nth (proofs, valOf (Int.fromString (String.extract (s, 1, NONE))) - 1)) else d
      | MKTDSProofCodes.Lam (a, d) => MKTDSProofCodes.Lam (a, fill proofs d)
      | MKTDSProofCodes.App (d, d') => MKTDSProofCodes.App (fill proofs d, fill proofs d')
      | _ => d
    (* ts: the trees of the inputs; proofs: |- u is a proof of a in PA. The proof that the derivation d makes of them: |- it is a proof of c *)
    fun built ts d proofs c =
      let val th = derive_with true (List.map member_set ts) pa (fill (List.map opened_proof proofs) d)
          val th = impE (impI (theory pa) th) A.arithmetic_is_theory
      in up_to_connectives (proof (#1 (proof_facts th)) c pa) th end
    fun proof_name i = V ("u" ^ Int.toString i)
    fun proof_inputs premises = List.map (fn (i, _) => assume (mem (Var (proof_name i)) trees)) (numbered premises)
    fun proof_facts_of premises = List.map (fn (i, a) => proof (Var (proof_name i)) a pa) (numbered premises)
    fun input_of hs = tuple (List.map element hs)
    fun proof_rule hs side premises c s =
      with_theorems s (fn (constants, d) =>
        let val hus = proof_inputs premises
            val facts = proof_facts_of premises
        in exists_program (hs @ hus) (side @ facts) (input_of (hs @ hus)) (gives_proof c) (fn (hi, rs) => fn done =>
             let val th = built (constants @ List.map #result rs @ List.map as_tree (hs @ hus)) d (List.map assume facts) c
             in done (run_for hi rs constants (#1 (proof_facts th)), th) end) end)
    (* the use of a rule |- k in programs, law (from members), for the runs rs of its inputs with the theorems hs of their classes; facts: the side conditions
       and |- the proofs are proofs. use gets the run of the new proof and |- it is one *)
    fun use_rule hi (rule : thm * thm) (rs : run list) hs facts use = D.run_program hi rule (tuple_run hi rs) hs facts use
  end
end;
