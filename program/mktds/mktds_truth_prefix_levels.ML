(* program/mktds/mktds_truth_prefix_levels.ML: programs for rules of PA: what the formula "for some y (or for all y), a" says, where a is a truth formula
   without its first quantifier, from what the formula a says for each move. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices:
   mktds_truth_prefix_facts.ML.dev.md. *)
use "mktds/mktds_truth_prefix_rules.ML";
structure MKTDSTruthPrefixLevels =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSTruthPrefixRules
    structure A = MKTDSArithmetic
    structure F = MKTDSArithmeticFormulas
    structure PI = MKTDSProgramInstances
    structure Q = MKTDSQuantifierRules
    structure RP = MKTDSRulePrograms
    structure S = MKTDSTruthProgramStatements
    val (element, forall, exists) = (A.element, A.forall, MKTDSExtensionTruth.exists)
    fun and_ (c, d) = sy "code_and" [c, d]
    val iff_ = Q.iff_
    val both = Q.and_intro
    datatype step = datatype RP.step
    fun var s = Var (V s)
  in
    val (v_, k_) = (hd S.own_names, List.nth (S.own_names, 1))             (* the parts of the first move *)
    val [hn, hv, hk] = List.map PI.name_theorem [F.n_, v_, k_]
    val hy = assume (mem vy A.names)
    val y_ = element hy
    val n_ = F.n_
    (* c2 --> c1 --> c3, from (c1 and c2) --> c3 *)
    fun parted (p, q, r) d = By (oimp q (oimp p r), Lam (q, Lam (p, App (Premise 1, both (p, q) (Assumed p) (Assumed q)))), [d])
    (* from d: p --> q --> a, where y is free neither in p nor in q: p --> q --> for all y, a *)
    fun into_all_under k hy (p, q, a) d =
      let val all_ = forall (element hy) a
      in By (oimp p (oimp q all_), Lam (p, Lam (q, App (App (distribution k hy (q, a), App (Premise 1, Assumed p)), App (vacuous k hy q, Assumed q)))),
           [into_all k hy (p, oimp q a) d]) end
    fun modus s ps = List.foldl (fn (p, s) => App (s, p)) s ps
    (* p <-> q, from two derivations *)
    fun equivalence (p, q) d1 d2 = By (iff_ (p, q), Q.iff_intro (p, q) (Premise 1) (Premise 2), [d1, d2])

    (* ---- the values of the move ----
       h1: n_ is the number of the whole formula at the list, h2: n_ is that of the part at the longer list; e1: the move y can be written as (v, k);
       e2: y = (v, k); e3: y = k. a says what the matrix says for the move y, d the same for the part, v and k *)
    val [h1, h2, e1, e2, e3, a, d] = List.map var ["h1", "h2", "e1", "e2", "e3", "a", "d"]
    val level_inputs = hy :: codes_of ["h1", "h2", "e1", "e2", "e3", "a", "d"]
    val level_side = List.map (not_free y_) [h1, h2, d] @ List.map (not_free v_) [h1, a] @ List.map (not_free k_) [h1, h2, a] @ [not_free n_ d]
    val at_level = known_of level_inputs level_side
    val some_parts = oneg (forall v_ (forall k_ (oneg e1)))
    val exist_ = [some_parts, some_ y_ e2, some_ y_ e3, some_ k_ e3, some_ n_ h1, some_ n_ h2]
    (* The four facts are derivations of (h1 and e1) --> d --> a, (h1 and e2) --> a --> d, (h2 and e3) --> a --> d and (h2 and e3) --> d --> a. The results:
       h1 --> ((for all y, a) --> for all v, k, d), and back, and h2 --> ((for all y, a) --> for all k, d), and back *)
    fun for_all_moves (a, d) (f1, f2, f3, f4) =
      let
        val (all_a, all_k, all_both) = (forall y_ a, forall k_ d, forall v_ (forall k_ d))
        val inst = itself at_level
        (* e --> h --> all_ --> c, from f: (h and e) --> b --> c and s: b, from all_ *)
        fun under (h, e, all_, b, c) f s = By (oimp e (oimp h (oimp all_ c)), Lam (e, Lam (h, Lam (all_, modus (Premise 1) [Assumed e, Assumed h, s
           (Assumed all_)]))),
              [parted (h, e, oimp b c) f])
        fun from_a s = App (inst hy a, s)
        fun from_d s = App (inst hk d, s)
        fun from_both s = from_d (App (inst hv all_k, s))
        (* p, from e1 --> p, where p is without v and k *)
        fun without_parts p f =
          let val (no_e, no_p) = (oneg e1, oneg p)
              val t = By (oimp no_p no_e, Lam (no_p, Lam (e1, App (Assumed no_p, App (Premise 1, Assumed e1)))), [f])
              val t = into_all at_level hv (no_p, forall k_ no_e) (into_all at_level hk (no_p, no_e) t)
          in By (p, App (Classical p, Lam (no_p, App (Premise 1, App (Premise 2, Assumed no_p)))), [Given 5, t]) end
        fun to_ (h, all_, c) = oimp h (oimp all_ c)
        val back1 = into_all_under at_level hy (h1, all_both, a) (without_parts (to_ (h1, all_both, a)) (under (h1, e1, all_both, d, a) f1 from_both))
        val out1 = into_all_under at_level hv (h1, all_a, all_k) (into_all_under at_level hk (h1, all_a, d)
              (out_of_some at_level hy (e2, to_ (h1, all_a, d)) (Given 6) (under (h1, e2, all_a, a, d) f2 from_a)))
        val out2 = into_all_under at_level hk (h2, all_a, d) (out_of_some at_level hy (e3, to_ (h2, all_a, d)) (Given 7) (under (h2, e3, all_a, a, d) f3
           from_a))
        val back2 = into_all_under at_level hy (h2, all_k, a) (out_of_some at_level hk (e3, to_ (h2, all_k, a)) (Given 8) (under (h2, e3, all_k, d, a) f4
           from_d))
      in ((out1, back1), (out2, back2)) end
    (* z = "for all n_, h --> c" is c' for the value of n_ that h gives it: the derivations of z --> c' and c' --> z, from h --> (c --> c') and h --> (c'
       --> c) *)
    fun at_value (h, c, c') some (out, back) =
      let val z = forall n_ (oimp h c)
          val s = By (oimp h (oimp z c'), Lam (h, Lam (z, modus (Premise 1) [Assumed h, App (App (itself at_level hn (oimp h c), Assumed z), Assumed h)])),
             [out])
          val t = By (oimp c' (oimp h c), Lam (c', Lam (h, modus (Premise 1) [Assumed h, Assumed c'])), [back])
      in (out_of_some at_level hn (h, oimp z c') some s, into_all at_level hn (c', oimp h c) t) end
    fun under_name h (c, c') f = By (oimp (forall (element h) c) (forall (element h) c'), App (distribution at_level h (c, c'), Premise 1), [Gen (h, f)])
    fun followed (p, q, r) d1 d2 = By (oimp p r, Lam (p, App (Premise 2, App (Premise 1, Assumed p))), [d1, d2])
    fun fact h e (p, q) = oimp (and_ (h, e)) (oimp p q)
    (* "for all n_, h1 --> for all y, a" is "for all v, for all n_, h2 --> for all y, a" *)
    val for_all_level =
      let
        val (all_a, all_k) = (forall y_ a, forall k_ d) val all_both = forall v_ all_k
        val (r1, r2) = for_all_moves (a, d) (Given 1, Given 2, Given 3, Given 4)
        val (z1, z2) = (forall n_ (oimp h1 all_a), forall n_ (oimp h2 all_a))
        val (o1, b1) = at_value (h1, all_a, all_both) (Given 9) r1
        val (o2, b2) = at_value (h2, all_a, all_k) (Given 10) r2
        val goal = (z1, forall v_ z2)
      in rule level_inputs level_side ([fact h1 e1 (d, a), fact h1 e2 (a, d), fact h2 e3 (a, d), fact h2 e3 (d, a)] @ exist_) (iff_ goal)
           (equivalence goal (followed (z1, all_both, forall v_ z2) o1 (under_name hv (all_k, z2) b2))
                             (followed (forall v_ z2, all_both, z1) (under_name hv (z2, all_k) o2) b1)) end
    val for_some_level =       (* the same with "for some" *)
      let
        val (no_a, no_d) = (oneg a, oneg d)
        fun turned (h, e) (p, q) f = let val g = and_ (h, e)
          in By (oimp g (oimp (oneg q) (oneg p)), Lam (g, Lam (oneg q, Lam (p, App (Assumed (oneg q), modus (Premise 1) [Assumed g, Assumed p])))), [f]) end
        val (all_a, all_k) = (forall y_ no_a, forall k_ no_d) val all_both = forall v_ all_k
        val some_a = exists y_ a
        val (r1, r2) = for_all_moves (no_a, no_d) (turned (h1, e1) (a, d) (Given 1), turned (h1, e2) (d, a) (Given 2), turned (h2, e3) (d, a) (Given 4),
              turned (h2, e3) (a, d) (Given 3))
        fun negated (h, p, q) f =               (* h --> (not q --> not p), from h --> (p --> q) *)
          By (oimp h (oimp (oneg q) (oneg p)), Lam (h, Lam (oneg q, Lam (p, App (Assumed (oneg q), modus (Premise 1) [Assumed h, Assumed p])))), [f])
        fun renamed_ c f = By (c, Premise 1, [f])
        val (z1, z2) = (forall n_ (oimp h1 some_a), forall n_ (oimp h2 some_a))
        fun level (h, all_) some (out, back) = at_value (h, some_a, oneg all_) some
              (renamed_ (oimp h (oimp some_a (oneg all_))) (negated (h, all_, all_a) back), renamed_ (oimp h (oimp (oneg all_) some_a)) (negated (h, all_a,
                 all_) out))
        val (o1, b1) = level (h1, all_both) (Given 9) r1
        val (o2, b2) = level (h2, all_k) (Given 10) r2
        val no_z = oneg z2 val some_z = exists v_ z2 val all_z = forall v_ no_z
        val to_k = By (oimp no_z all_k, Lam (no_z, App (Classical all_k, Lam (oneg all_k, App (Assumed no_z, App (Premise 1, Assumed (oneg all_k)))))), [b2])
        val from_k = By (oimp all_k no_z, Lam (all_k, Lam (z2, modus (Premise 1) [Assumed z2, Assumed all_k])), [o2])
        val out = By (oimp z1 some_z, Lam (z1, Lam (all_z, modus (Premise 1) [Assumed z1, App (Premise 2, Assumed all_z)])), [o1, under_name hv (no_z,
           all_k) to_k])
        val back = By (oimp some_z z1, Lam (some_z, App (Premise 1, Lam (all_both, App (Assumed some_z, App (Premise 2, Assumed all_both))))),
              [b1, under_name hv (all_k, no_z) from_k])
      in rule level_inputs level_side ([fact h1 e1 (a, d), fact h1 e2 (d, a), fact h2 e3 (a, d), fact h2 e3 (d, a)] @ exist_) (iff_ (z1, some_z))
           (equivalence (z1, some_z) out back) end
  end
end;
