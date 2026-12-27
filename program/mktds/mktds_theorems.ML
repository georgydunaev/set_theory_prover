(* program/mktds/mktds_theorems.ML: theorem schemes of MKTDS, and theorems that use them. Load after
   mktds_truth_classes.ML. Untrusted: every theorem is a value of MKTDSPedestal.thm. *)

structure MKTDSTheorems =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction
    val (P, Q) = (Meta ("P", Form), Meta ("Q", Form))
    val T = Meta ("T", Term)
    val (x, y) = (MV "x", MV "y")
    (* p[t/x] as the pedestal writes it *)
    fun at t x p = put [] t x p
  in
    type scheme = {name : string, meaning : string, theorem : thm}
    (* a use of a scheme in a proof: its name and the side conditions of the instance *)
    type use = string * cond list
    type entry = {name : string, meaning : string, uses : use list, theorem : thm}

    (* the proofs of the schemes, for uses with metavariables (MKTDSSchemes.instance) *)
    structure Proofs =
    struct
      local open MKTDSSchemes in
        val all_and =
          let val h = all x (conj P Q) val th = allE (Var x) (assume h)
          in impI h (andI2 (allI x (andE1 th)) (allI x (andE2 th))) end
        val vacuous_all = with_conditions [NotFree (x, P)] (impI P (allI x (assume P)))
        val all_imp =
          let val h = all x (imp P Q)
          in impI h (impI P (allI x (impE (allE (Var x) (assume h)) (assume P)))) end
        val rename_all = let val h = all x P in impI h (allI y (allE (Var y) (assume h))) end
        val ex_intro = let val p = at T x P in impI p (exI x P T (assume p)) end
        val ex_elim =
          let val (h, e) = (all x (imp P Q), ex x P)
          in impI h (impI e (exE (assume e) (impE (allE (Var x) (assume h)) (assume P)))) end
        val double_negation_intro =
          let val n = neg P in impI P (notI n (notE (assume n) (assume P))) end
        val class_member =
          let
            val m = mem T (class x P)
            val right = conj (set T) (at T x P)
            val r = assume right
            (* all x. x in {x | P} --> isSet x; y is the bound variable in the definition of Set *)
            val h = mem (Var x) (class x P)
            val some = exI y (mem (Var x) (Var y)) (class x P) (with_conditions [Distinct (x, y)] (assume h))
            val sets = allI x (impI h (impE (iffE2 (allE (Var x) (definition "isSet" [x, y]))) some))
            val elim = andI2 (impE (allE T sets) (assume m)) (impE (class_elim x P T) (assume m))
          in iffI (impI m elim) (impI right (impEs (class_intro x P T) [andE1 r, andE2 r])) end
      end
    end

    val schemes : scheme list = List.map (fn (n, m, p) => {name = n, meaning = m, theorem = MKTDSSchemes.theorem p})
      let open Proofs in
      [("all_and", "a universal quantifier distributes over a conjunction", all_and),
       ("vacuous_all", "a formula in which x is not free may be quantified over x", vacuous_all),
       ("all_imp", "a premise in which x is not free moves out of the quantifier", all_imp),
       ("rename_all", "the bound variable of a universal formula may be renamed", rename_all),
       ("ex_intro", "an instance gives the existential formula", ex_intro),
       ("ex_elim", "what follows from every instance follows from the existential formula", ex_elim),
       ("double_negation_intro", "a formula implies its double negation; compare the theorem double_negation_selected", double_negation_intro),
       ("class_member", "the elements of {x | P} are the sets that satisfy P", class_member)] end

    (* ---- the use of schemes ---- *)
    val used : use list ref = ref []
    fun scheme name a =
      case List.find (fn s : scheme => #name s = name) schemes of
        NONE => raise MKTDS ("no scheme " ^ name)
      | SOME s => let val th = instantiate a (#theorem s) in (used := !used @ [(name, conds th)]; th) end
    (* the proof is run, then every side condition is proved and discharged *)
    fun entry (name, meaning, proof) : entry =
      let
        val _ = used := []
        val th = MKTDSSideConditions.discharge_all (proof ())
      in
        if is_theorem th andalso null (hyps th) then {name = name, meaning = meaning, uses = !used, theorem = th}
        else raise MKTDS ("not a theorem: " ^ name)
      end

    local
      val (x, y, z) = (V "x", V "y", V "z")
      val (vx, vy, vz) = (Var x, Var y, Var z)
      val empty = sy "empty_class" []
      fun given th = fn () => th
      (* {x | x is not in x} *)
      val not_own = neg (mem vx vx)
      val r = class x not_own
      fun russell () =
        let
          val member = scheme "class_member" {vars = [("x", x), ("y", y)], exprs = [("P", not_own), ("T", r)]}
          val out = notI (mem r r) (notE (andE2 (impE (iffE1 member) (assume (mem r r)))) (assume (mem r r)))
        in notI (set r) (notE out (impE (iffE2 member) (andI2 (assume (set r)) out))) end
      (* some set has no elements *)
      fun empty_set () =
        let
          val none = all y (neg (mem vy vx))
          val nothing = scheme "class_member" {vars = [("x", V "u"), ("y", V "v")], exprs = [("P", bot ()), ("T", vy)]}
          val in_empty = mem vy empty
          val absurd = impE (iffE1 nothing) (impE (replace z (mem vy vz) (unfold [V "u"] empty)) (assume in_empty))
          val p = conj (set vx) none
          val th = andI2 MKTDSSideConditions.empty_is_set (allI y (notI in_empty (andE2 absurd)))
        in impE (scheme "ex_intro" {vars = [("x", x)], exprs = [("P", p), ("T", empty)]}) th end
      fun renamed () =
        let val p = imp (set vx) (ex z (mem vx vz))
        in scheme "rename_all" {vars = [("x", x), ("y", y)], exprs = [("P", p)]} end
    in
      val entries : entry list = List.map entry
        [("empty_is_set", "the empty class is a set", given MKTDSSideConditions.empty_is_set),
         ("pair_is_set", "an ordered pair of sets is a set", given MKTDSSideConditions.pair_is_set),
         ("pair_injective", "equal ordered pairs of sets have equal components", given MKTDSSideConditions.pair_injective),
         ("empty_set_exists", "some set has no elements", empty_set),
         ("russell_class_is_proper", "the class of the sets that are not in themselves is no set", russell),
         ("renamed", "an example: a bound variable renamed by the scheme rename_all", renamed)] @
        (* coded theories, selector proofs (docs/explain/SELECTOR_PROOFS.md) and examples *)
        List.map (fn (name, meaning, th) => entry (name, meaning, given th))
        let
          open MKTDSProofCodes MKTDSSelectorProofs MKTDSTruthClasses
        in
          [("axiom_lemma", "in a coded theory, by_axiom(a) is a proof of the axiom a", axiom_lemma),
           ("mp_lemma", "in a coded theory, by_mp(u, v) is a proof by modus ponens", mp_lemma),
           ("proof_is_nonempty", "the empty class is no proof", proof_is_nonempty),
           ("more_axioms", "a proof stays a proof when axioms are added", more_axioms),
           ("double_negation_selected", "a selector proof: for each formula a an explicit proof of its double negation introduction",
            double_negation_selected),
           ("proof_in_directed_union", "a proof from a directed union of theories is a proof from one of them", proof_in_directed_union),
           ("selector_gives_instances", "if a series has a selector proof in d, then d proves each of its formulas", selector_gives_instances),
           ("consistent_selector_is_right", "in a consistent theory the selector of a selector proof gives a proof of each formula",
            consistent_selector_is_right),
           ("no_selector_for_falsity", "in a consistent theory falsity is in no series with a selector proof", no_selector_for_falsity),
           ("unprovable_is_instance_provable", "if d does not prove a, it proves of each named u that u is no proof of a",
            unprovable_is_instance_provable),
           ("loeb", "the theorem of Loeb: if d proves that a follows from the provability of a, then d proves a", loeb),
           ("consistency_unprovable", "the second incompleteness theorem: a consistent d does not prove its consistency formula",
            consistency_unprovable),
           ("boxed_only_if", "d proves that f is provable only if d proves f from its consistency, if d proves b(not f) from not f",
            boxed_only_if),
           ("boxed_if", "d proves that f is provable if d proves f from its consistency, and b(f) from f", boxed_if),
           ("consistency_scheme_provable", "d proves that for each x the formula 'x is no proof of Bot' is provable", consistency_scheme_provable),
           ("consistency_scheme_not_strongly_provable", "a consistent d does not prove 'x is no proof of Bot' for all x at once",
            consistency_scheme_not_strongly_provable),
           ("unprovability_of_inconsistency_not_provable",
            "if d does not prove b(Bot), d does not prove that for each x the formula 'x is no proof of b(Bot)' is provable",
            unprovability_of_inconsistency_not_provable),
           ("implication_induction", "induction on implications: no set is built from implications without end", implication_induction),
           ("truth_class_exists", "for each class w of atoms there is a class of the formulas that are true when w is", truth_class_exists),
           ("truth_class_is_sound", "what is proved from true formulas is true", truth_class_is_sound),
           ("propositional_logic_consistent", "propositional logic does not prove falsity", propositional_logic_consistent),
           ("instance_of_open_variable", "the instance of the open variable at t is t", instance_of_open_variable),
           ("selector_proof_example", "a consistent theory with a selector proof", selector_proof_example),
           ("consistency_example", "a consistent theory that satisfies the hypotheses of consistency_scheme_not_strongly_provable",
            consistency_example),
           ("inconsistency_example", "a theory that satisfies the hypotheses of unprovability_of_inconsistency_not_provable",
            inconsistency_example)]
        end
    end
  end
end;
