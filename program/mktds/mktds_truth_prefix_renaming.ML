(* program/mktds/mktds_truth_prefix_renaming.ML: programs for two rules of PA about "for all n_, if n_ is this pair, then c": another variable in the pair, and
   a quantifier that c does not need. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_truth_prefix_facts.ML.dev.md. *)
use "mktds/mktds_truth_prefix_levels.ML";
structure MKTDSTruthPrefixRenaming =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSTruthPrefixRules MKTDSTruthPrefixLevels
    structure A = MKTDSArithmetic
    structure Q = MKTDSQuantifierRules
    structure RP = MKTDSRulePrograms
    val (forall, exists, iff_) = (A.forall, MKTDSExtensionTruth.exists, Q.iff_)
    datatype step = datatype RP.step
    val [h, h', c, e, g, a, b] = List.map (Var o V) ["h", "h'", "c", "e", "g", "a", "b"]
  in
    (* ---- another variable ----
       h speaks of the parameter v, and h' in the same way of the variable y: e, "v = y", gives h --> h' and h' --> h. So
       "for all v, for all n_, h --> c" is the same as "for all y, for all n_, h' --> c", and so with "for some v" and "for some y" *)
    val renaming_inputs = hy :: codes_of ["h", "h'", "e", "c"]
    val renaming_side = [not_free y_ h, not_free y_ c, not_free v_ h', not_free v_ c, not_free n_ e]
    val renaming_premises = [oimp e (oimp h h'), oimp e (oimp h' h), some_ v_ e, some_ y_ e]
    local
      val k = known_of renaming_inputs renaming_side
      val (z, z') = (forall n_ (oimp h c), forall n_ (oimp h' c))
      (* e --> z --> z', from e --> h' --> h *)
      fun one_way (h, z) (h', z') i = into_all_under k hn (e, z, oimp h' c) (By (oimp e (oimp z (oimp h' c)), Lam (e, Lam (z, Lam (h',
            App (App (itself k hn (oimp h c), Assumed z), modus (Premise 1) [Assumed e, Assumed h'])))), [Given i]))
      val (forth, back) = (one_way (h, z) (h', z') 2, one_way (h', z') (h, z) 1)
      fun turned (z, z') d = By (oimp e (oimp (oneg z') (oneg z)), Lam (e, Lam (oneg z', Lam (z, App (Assumed (oneg z'), modus (Premise 1) [Assumed e,
         Assumed z])))), [d])
      (* (for all x, z) --> for all x', z', from e --> z --> z' and "for some x, e" *)
      fun moved_all hx hx' (z, z') some d =
        let val (x, x') = (A.element hx, A.element hx') val all_ = forall x z
            val at_x = By (oimp e (oimp all_ z'), Lam (e, Lam (all_, modus (Premise 1) [Assumed e, App (itself k hx z, Assumed all_)])), [d])
        in into_all k hx' (all_, z') (out_of_some k hx (e, oimp all_ z') some at_x) end
    in
      val renamed_for_all = rule renaming_inputs renaming_side renaming_premises (iff_ (forall v_ z, forall y_ z'))
            (equivalence (forall v_ z, forall y_ z') (moved_all hv hy (z, z') (Given 3) forth) (moved_all hy hv (z', z) (Given 4) back))
      val renamed_for_some =
        let val (no, no') = (oneg z, oneg z')
            val (some, some') = (exists v_ z, exists y_ z')
            fun out (x, no) (x', no') some some' d = By (oimp some some', Lam (some, Lam (forall x' no', App (Assumed some, App (Premise 1, Assumed (forall
               x' no'))))), [d])
        in rule renaming_inputs renaming_side renaming_premises (iff_ (some, some')) (equivalence (some, some')
             (out (v_, no) (y_, no') some some' (moved_all hy hv (no', no) (Given 4) (turned (z, z') forth)))
             (out (y_, no') (v_, no) some' some (moved_all hv hy (no, no') (Given 3) (turned (z', z) back)))) end
    end

    (* ---- a quantifier that is not needed ----
       h: n_ is this pair, g: the formula with this number does not begin with the quantifier. a speaks of the move y, b does not, and under h and g they say
       the same. So g --> ((for all n_, h --> for all y, a) <-> for all n_, h --> b), and so with "for some y" *)
    val passing_inputs = hy :: codes_of ["h", "g", "a", "b"]
    val passing_side = [not_free y_ h, not_free y_ g, not_free y_ b, not_free n_ g]
    local
      val k = known_of passing_inputs passing_side
      fun and_ (c, d) = sy "code_and" [c, d]
      val premises = [oimp (and_ (h, g)) (oimp a b), oimp (and_ (h, g)) (oimp b a)]
      (* g --> h --> q --> for all y, a, from g --> h --> q --> a *)
      fun all_after (q, a) d =
        let val all_ = forall y_ a val g' = and_ (g, h)
        in parted' (into_all_under k hy (g', q, a) (By (oimp g' (oimp q a), Lam (g', modus (Premise 1) [Q.and_first (g, h) (Assumed g'),
             Q.and_second (g, h) (Assumed g')]), [d]))) (q, all_) end
      and parted' d (q, all_) = By (oimp g (oimp h (oimp q all_)), Lam (g, Lam (h, App (Premise 1, Q.and_intro (g, h) (Assumed g) (Assumed h)))), [d])
      fun passed c (out, back) =       (* out: g --> h --> c --> b, back: g --> h --> b --> c *)
        let
          val (z, z') = (forall n_ (oimp h c), forall n_ (oimp h b))
          fun one_way (c, z) (c', z') d = into_all_under k hn (g, z, oimp h c') (By (oimp g (oimp z (oimp h c')), Lam (g, Lam (z, Lam (h,
                modus (Premise 1) [Assumed g, Assumed h, App (App (itself k hn (oimp h c), Assumed z), Assumed h)]))), [d]))
          val goal = oimp g (iff_ (z, z'))
        in rule passing_inputs passing_side premises goal (By (goal, Lam (g, Q.iff_intro (z, z') (App (Premise 1, Assumed g)) (App (Premise 2, Assumed g))),
             [one_way (c, z) (b, z') out, one_way (b, z') (c, z) back])) end
      val (d1, d2) = (parted (h, g, oimp a b) (Given 1), parted (h, g, oimp b a) (Given 2))
    in
      val passing_for_all =
        let val c = forall y_ a
        in passed c (By (oimp g (oimp h (oimp c b)), Lam (g, Lam (h, Lam (c, modus (Premise 1) [Assumed g, Assumed h, App (itself k hy a, Assumed c)]))), [d1]),
             all_after (b, a) d2) end
      val passing_for_some =
        let val c = exists y_ a val none = forall y_ (oneg a)
            (* g --> h --> not b --> for all y, not a *)
            val none_ = all_after (oneg b, oneg a) (By (oimp g (oimp h (oimp (oneg b) (oneg a))), Lam (g, Lam (h, Lam (oneg b, Lam (a,
                  App (Assumed (oneg b), modus (Premise 1) [Assumed g, Assumed h, Assumed a]))))), [d1]))
        in passed c (By (oimp g (oimp h (oimp c b)), Lam (g, Lam (h, Lam (c, App (Classical b, Lam (oneg b, App (Assumed c, modus (Premise 1)
                  [Assumed g, Assumed h, Assumed (oneg b)])))))), [none_]),
             By (oimp g (oimp h (oimp b c)), Lam (g, Lam (h, Lam (b, Lam (none, App (App (itself k hy (oneg a), Assumed none),
                  modus (Premise 1) [Assumed g, Assumed h, Assumed b]))))), [d2])) end
    end
  end
end;
