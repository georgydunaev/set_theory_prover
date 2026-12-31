(* program/mktds/mktds_extension_derivations.ML: propositional derivations of PA inside a complete extension: from a term with hypotheses to a theorem "a is
   provable", by combinators. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_set_theory.ML.dev.md. *)
use "mktds/mktds_extension_smaller.ML";
structure MKTDSExtensionDerivations =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSSteps
    structure R = MKTDSExtensionTruth
    open MKTDSExtensionProofs MKTDSExtensionProvability MKTDSExtensionRulesProvable MKTDSExtensionNumerals MKTDSExtensionNumeralSums MKTDSExtensionNamed
         MKTDSExtensionTuples MKTDSExtensionSmaller
    open MKTDSExtensionTuples.Words
  in
    (* p and q are points for formulas. Assumed p: a hypothesis; Proved th: |- p is provable, or |- u is a proof of p; Under (p, t): p --> q, where t derives q and may use the
       hypothesis p; Twice p: not not p --> p. In the theorem that comes out, not p is p --> falsity. *)
    datatype derivation = Assumed of expr | Proved of thm | By of derivation * derivation | Under of expr * derivation | Twice of expr
      | First of expr * expr | Second of expr * expr * expr                                        (* the axioms p --> q --> p and (p --> q --> r) --> ... *)
    fun no p = p_imp p p_bot
    fun sides p = case p of Node ("point_code_imp", _, [_, p, q]) => (p, q) | _ => raise MKTDS "derivation: not an implication"
    fun formula_of t = case t of
        Assumed p => p
      | Proved th => (case concl th of Node (_, _, [_, Node ("point_says_proof", _, [_, _, p])]) => p | Node (_, _, [_, p]) => p | _ => raise MKTDS "derivation: not provable")
      | By (t, _) => #2 (sides (formula_of t))
      | Under (p, t) => p_imp p (formula_of t)
      | Twice p => p_imp (no (no p)) p
      | First (p, q) => p_imp p (p_imp q p)
      | Second (p, q, r) => p_imp (p_imp p (p_imp q r)) (p_imp (p_imp p q) (p_imp p r))
    fun uses p t = case t of Assumed q => p = q | By (s, t) => uses p s orelse uses p t | Under (q, t) => p <> q andalso uses p t | _ => false
    (* a term without Under *)
    fun combinators t = case t of
        By (s, t) => By (combinators s, combinators t)
      | Under (p, t) =>
          let
            fun out t = if not (uses p t) then By (First (formula_of t, p), t) else case t of
                By (s, t) => let val (q, r) = sides (formula_of s) in By (By (Second (p, q, r), out s), out t) end
              | _ => By (By (Second (p, p_imp p p, p), First (p, p_imp p p)), First (p, p))
          in out (combinators t) end
      | _ => t
    (* |- the formula of t is provable; ts: |- u is a tree, for the parts u of the formulas *)
    fun derived hs ts t =
      let
        fun go t = case t of
            Proved th => th
          | By (s, t) => detached hs (go s) [go t]
          | First (p, q) => axiom_is_provable "axiom_first" hs [true_tree hs ts p, true_tree hs ts q] (symbol "axiom_k" [p, q])
          | Second (p, q, r) => axiom_is_provable "axiom_second" hs (List.map (true_tree hs ts) [p, q, r]) (symbol "axiom_s" [p, q, r])
          | Twice p =>
              let val e = trans (R.definition (p_not (p_not p))) (cong (fn w => p_imp w p_bot) (R.definition (p_not p)))
              in move (fn w => provable_point (p_imp w p)) e (axiom_is_provable "axiom_classical" hs [true_tree hs ts p] (symbol "axiom_dn" [p])) end
          | _ => raise MKTDS "derivation: an open hypothesis"
      in go (combinators t) end
    (* ---- the proof itself ----
       proof_point: its point u; proved_by: u and |- u is a proof of the formula of t, where each Proved th in t has the form |- u is a proof of p. *)
    fun proof_point t =
      let
        fun go t = case t of
            Proved h => (case concl h of Node (_, _, [_, Node ("point_says_proof", _, [_, u, _])]) => u | _ => raise MKTDS "proof_point: no proof is given")
          | By (s, t) => symbol "by_mp" [go s, go t]
          | First (p, q) => symbol "by_axiom" [symbol "axiom_k" [p, q]]
          | Second (p, q, r) => symbol "by_axiom" [symbol "axiom_s" [p, q, r]]
          | Twice p => symbol "by_axiom" [symbol "axiom_dn" [p]]
          | _ => raise MKTDS "derivation: an open hypothesis"
      in go (combinators t) end
    fun proved_by hs ts t =
      let
        fun axiom_ rule_name (f, ps) e =          (* e: from the axiom as a point to the formula that the derivation gives it *)
          let val a = symbol f ps
              val ax = use_rule rule_name hs (List.map (true_tree hs ts) ps) (judgement ("says_axiom", [a]))
              val u = symbol "by_axiom" [a]
          in (u, move (fn w => proves_point (u, w)) (trans (R.definition a) e) (use_rule "proof_axiom" hs (ax :: ts) (proves_point (u, a)))) end
        fun go t = case t of
            Proved h => (case concl h of Node (_, _, [_, Node ("point_says_proof", _, [_, u, _])]) => (u, h) | _ => raise MKTDS "proved_by: no proof is given")
          | By (s, t) =>
              let val ((f, h1), (g, h2)) = (go s, go t)
                  val (p, q) = sides (formula_of s)
                  val u = symbol "by_mp" [f, g]
              in (u, by_theorem detachment [(3, p)] hs (h1 :: h2 :: ts) (proves_point (u, q))) end
          | First (p, q) => axiom_ "axiom_first" ("axiom_k", [p, q]) (refl (formula_of t))
          | Second (p, q, r) => axiom_ "axiom_second" ("axiom_s", [p, q, r]) (refl (formula_of t))
          | Twice p => axiom_ "axiom_classical" ("axiom_dn", [p])
              (trans (cong (fn w => p_imp w p) (R.definition (p_not (p_not p)))) (cong (fn w => p_imp (p_imp w p_bot) p) (R.definition (p_not p))))
          | _ => raise MKTDS "derivation: an open hypothesis"
      in go (combinators t) end
  end
end;
