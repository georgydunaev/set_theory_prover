(* program/mktds/mktds_theorems.ML: the theorem schemes and theorems of MKTDS. The schemes, and the theorems that use them, are
   read from library.mktds; the other theorems have their proofs in Standard ML. Untrusted: every theorem is a value of MKTDSPedestal.thm. *)
use "shared/libs/entry_names.ML";
use "mktds/mktds_reader.ML";
use "mktds/mktds_explicit_selectors.ML";
use "mktds/mktds_tree_programs.ML";
use "mktds/mktds_provability_conditions.ML";
use "mktds/mktds_open_provability.ML";
use "mktds/mktds_consistency_selector.ML";
use "mktds/mktds_recursive_selector.ML";
use "mktds/mktds_partial_truth.ML";
use "mktds/mktds_contentual_proofs.ML";
use "mktds/mktds_added_axioms.ML";
use "mktds/mktds_set_provability.ML";
use "mktds/mktds_set_consistency.ML";
use "mktds/mktds_added_axiom.ML";
use "mktds/mktds_operator_with_axiom.ML";
use "mktds/mktds_arithmetic_extensions.ML";
use "mktds/mktds_proof_number_pairs.ML";
use "mktds/mktds_true_provability.ML";
use "mktds/mktds_iterated_consistency.ML";
use "mktds/mktds_consistency_tower.ML";
use "mktds/mktds_coded_mktds.ML";
use "mktds/mktds_own_consistency.ML";
structure MKTDSTheorems =
struct
  local
    open MKTDSLanguage MKTDSPedestal
    structure R = MKTDSReader
  in
    (* source: the declaration in library.mktds, with its proof; NONE: the proof is in Standard ML *)
    type scheme = {name : string, meaning : string, theorem : thm, source : string option}
    type entry = {name : string, meaning : string, uses : R.use list, theorem : thm, source : string option}

    (* the theorems with proofs in Standard ML *)
    fun sml_entry (name, meaning, th) : entry =
      if is_theorem th andalso null (hyps th) then {name = name, meaning = meaning, uses = [], theorem = th, source = NONE}
      else raise MKTDS ("not a theorem: " ^ name)
    val sets : entry list = List.map sml_entry
      [("empty_is_set", "the empty class is a set", MKTDSSetFacts.empty_is_set),
       ("pair_is_set", "an ordered pair of sets is a set", MKTDSSetFacts.pair_is_set),
       ("pair_injective", "equal ordered pairs of sets have equal components", MKTDSSetFacts.pair_injective)]

    (* ---- library.mktds; it may cite the theorems above ---- *)
    val library_path = "mktds/library.mktds"
    val (declarations, library_source) =
      R.read_file {scheme = fn _ => NONE,
                   theorem = fn s => Option.map #theorem (List.find (fn e : entry => #name e = s) sets)} library_path
    val schemes : scheme list = List.mapPartial (fn R.Scheme {name, meaning, proof, source, ...} =>
        SOME {name = name, meaning = meaning, theorem = MKTDSSchemes.theorem proof, source = SOME source} | _ => NONE) declarations
    val read_entries : entry list = List.mapPartial (fn R.Theorem {name, meaning, uses, theorem, source, ...} =>
        SOME {name = name, meaning = meaning, uses = uses, theorem = theorem, source = SOME source} | _ => NONE) declarations
    (* the proof of a scheme, for uses with metavariables (MKTDSSchemes.instance) *)
    fun proof_of_scheme s =
      case List.find (fn R.Scheme {name, ...} => name = s | _ => false) declarations of
        SOME (R.Scheme {proof, ...}) => proof | _ => raise MKTDS ("no scheme " ^ s)

    (* ---- the labels "usage discouraged" (decision systems/discouraged-usage) ----
       [WHY] citations has the declarations of library.mktds only: a proof in Standard ML does not record what it cites. *)
    val labels : (string * DiscouragedUsage.Advice) list ref =
      ref (List.mapPartial (fn R.Discouraged l => SOME l | _ => NONE) declarations)
    fun demonstration (row as (name, _, _)) =
      let val l = (name, {reason = DiscouragedUsage.Demonstration, use = [], allowed = []})
      in DiscouragedUsage.checkLabel (!labels) l; labels := !labels @ [l]; row end
    val citations : (string * string list) list = List.mapPartial (fn
        R.Scheme {name, cites, ...} => SOME (name, cites) | R.Theorem {name, cites, ...} => SOME (name, cites)
      | R.Discouraged _ => NONE) declarations

    (* [WHY] (operator, 2026-12-29) the formalisation of selector proofs is a library over MKTDS with an outline of its own, and the
       pages of MKTDS do not repeat it: decision mktds/library *)
    val system_entries : entry list = sets @ read_entries
    (* coded theories, selector proofs (docs/explain/SELECTOR_PROOFS.md) and examples *)
    val library_entries : entry list =
      List.map sml_entry
        let
          open MKTDSProofCodes MKTDSSelectorProofs MKTDSTruthClasses MKTDSExplicitSelectors MKTDSTreePrograms MKTDSArithmetic MKTDSArithmeticEquations MKTDSTheoryTowers
               MKTDSMetalemmaVerifier MKTDSArithmeticBounds MKTDSArithmeticLaws MKTDSArithmeticDivisibility MKTDSArithmeticSets MKTDSNamedSets MKTDSArithmeticNumbers
               MKTDSSubstitutionValues MKTDSArithmeticSearch
          fun from_consistency th = MKTDSPedestal.impI (MKTDSPedestal.concl MKTDSArithmeticSets.hc) th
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
           ("inconsistency_scheme_only_instances",
            "if d does not prove b(Bot), it proves of each named u that u is no proof of b(Bot), but not that for each x the formula 'x is no proof of b(Bot)' is provable",
            inconsistency_scheme_only_instances),
           ("strong_proof_gives_selector", "from a proof of a universal formula a selector for its instances, if the instantiation axioms are in d",
            strong_proof_gives_selector),
           ("consistency_scheme_selected", "d proves 's(x) is a proof of: x is no proof of Bot' for the explicit selector s, built from a term t for: Bot --> x is no proof of Bot",
            consistency_scheme_selected),
           ("consistency_scheme_has_selector", "the term t exists, so the consistency scheme has an explicit selector", consistency_scheme_has_selector),
           ("consistency_scheme_has_selector_proof", "the consistency scheme with its explicit selector has a selector proof",
            consistency_scheme_has_selector_proof),
           ("explicit_gives_provable", "if d proves that t is a proof of a, it proves that a is provable", explicit_gives_provable),
           ("inconsistency_scheme_has_no_selector", "if d does not prove b(Bot), no term is a selector for the scheme 'x is no proof of b(Bot)'",
            inconsistency_scheme_has_no_selector),
           ("numerals_are_terms", "the numerals are terms of Peano arithmetic", numerals_are_terms),
           ("arithmetic_is_theory", "coded Peano arithmetic contains propositional logic", arithmetic_is_theory),
           ("arithmetic_generalisation", "the rule of generalisation: if PA proves a, it proves 'for all y, a'", arithmetic_generalisation),
           ("arithmetic_has_instance_axioms", "PA has the instantiation axioms for its terms", arithmetic_has_instance_axioms),
           ("arithmetic_has_instances", "PA proves each instance of a universal formula at a numeral from the formula", arithmetic_has_instances),
           ("arithmetic_proves_zero_plus", "a proof by induction in PA: for all x, 0 + x = x", arithmetic_proves_zero_plus),
           ("closed_terms_are_terms", "a closed term is a term of Peano arithmetic", closed_terms_are_terms),
           ("closed_terms_have_no_variables", "no variable is free in a closed term", closed_terms_have_no_variables),
           ("numerals_are_closed", "the numerals are closed terms", numerals_are_closed),
           ("closed_terms_have_values", "for each closed term t, PA proves t = k for some numeral k", closed_terms_have_values),
           ("different_numerals_refuted", "PA refutes each equation between two different numerals", different_numerals_refuted),
           ("arithmetic_decides_equations", "PA proves or refutes each equation between closed terms", arithmetic_decides_equations),
           ("substitution_of_itself", "a variable put for itself changes nothing", substitution_of_itself),
           ("closed_terms_can_be_put", "a closed term can be put for each variable in each code", closed_terms_can_be_put),
           ("substitution_keeps_absence", "a variable that is not free in c and t is not free in c with t put for a variable",
            substitution_keeps_absence),
           ("bounded_all_proved", "PA proves 'for all y up to t, c' if it proves each instance of c up to t", bounded_all_proved),
           ("bounded_all_refuted", "PA refutes 'for all y up to t, c' if it refutes one instance of c up to t", bounded_all_refuted),
           ("bounded_all_decided", "PA decides 'for all y up to t, c' if it decides the instances of c at the numerals", bounded_all_decided),
           ("plus_associates", "PA proves the law (a + b) + n = a + (b + n) for closed terms", plus_associates),
           ("plus_commutes", "PA proves the law a + n = n + a for closed terms", plus_commutes),
           ("times_associates", "PA proves the law (a * b) * n = a * (b * n) for closed terms", times_associates),
           ("times_commutes", "PA proves the law a * n = n * a for closed terms", times_commutes),
           ("times_plus", "PA proves the law a * (b + n) = a * b + a * n for closed terms", times_plus),
           ("plus_cancels", "if PA proves a + b = a + c, it proves b = c", plus_cancels),
           ("numerals_compare", "of two numerals, one is the other plus a numeral, by a proof in PA", numerals_compare),
           ("product_is_invertible", "a product of numbers that are invertible modulo m is invertible modulo m", product_is_invertible),
           ("divisor_is_not_invertible", "if m > 1 divides a and a is invertible modulo m, PA proves falsity", divisor_is_not_invertible),
           ("finite_sets_have_names", "two numbers name the members up to n of a class, by divisibility, if PA is consistent", finite_sets_have_names),
           ("number_pair_injective", "if PA is consistent and proves (a + b) * (a + b) + a = (c + d) * (c + d) + c, it proves a = c and b = d",
            number_pair_injective),
           ("codes_are_trees", "codes are built from the empty set and its singleton by pairs", codes_are_trees),
           ("proofs_are_trees", "proofs built from trees are trees", proofs_are_trees),
           ("numbers_are_numerals", "only trees have numbers, and these are numerals", numbers_are_numerals),
           ("trees_have_numbers", "each tree has a number", trees_have_numbers),
           ("number_is_unique", "if PA is consistent, two trees are equal exactly if their numbers are", number_is_unique),
           ("each_pair_has_a_name", "each pair of a proof and a formula, both trees, has a numeral as its name", each_pair_has_a_name),
           ("substitution_parts", "what the result of a substitution is, for each kind of code", substitution_parts),
           ("substitution_is_unique", "a substitution has one result", substitution_is_unique),
           ("programs_have_one_result", "a program on trees has at most one result for each input", programs_have_one_result),
           ("programs_are_total", "a program on trees has a result for each tree", programs_are_total),
           ("instances_are_primitive_recursive", "for each code c one program computes c(n) from the numeral n", instances_are_primitive_recursive),
           ("strong_proof_gives_primitive_recursive_selector", "if PA proves 'for all x, c', the instances of c have a primitive recursive selector",
            strong_proof_gives_primitive_recursive_selector),
           ("truth_definition_is_correct", "PA proves for each sentence c of level n that c is equivalent to: truth_definition(n) says that c is true",
            MKTDSPartialTruth.truth_definition_is_correct),
           ("falsity_is_never_true", "PA proves for each n that truth_definition(n) does not say that falsity is true", MKTDSPartialTruth.falsity_is_never_true),
           ("what_a_proof_proves_is_true", "PA proves for each proof u of a sentence of level n: each formula that u proves is true, by truth_definition(n)",
            MKTDSContentualProofs.what_a_proof_proves_is_true),
           ("truth_excludes_falsity", "if PA proves that each formula that u proves is true, it proves that u is no proof of falsity",
            MKTDSContentualProofs.truth_excludes_falsity),
           ("deduction_theorem_for_classes", "a theory with a class z of axioms proves c exactly if the theory proves k --> c for a conjunction k of members of z",
            MKTDSAddedAxioms.deduction_theorem),
           ("proofs_of_set_theory", "set_theory, which is ZF with numbers, proves c exactly if some w is a proof of c from its axioms",
            MKTDSSetProvability.proofs_of_set_theory),
           ("set_theory_proves_consistency_scheme", "set_theory proves for each number n that 'n is no proof of falsity in set_theory' is provable in set_theory",
            MKTDSSetProvability.set_theory_proves_consistency_scheme),
           ("set_theory_does_not_prove_consistency", "if set_theory is consistent, it does not prove the one formula 'falsity is not provable in set_theory'",
            MKTDSSetConsistency.set_theory_does_not_prove_consistency),
           ("numerals_split", "PA proves 'for all y, c' if it proves c for 0, ..., n and for the numbers greater than n", numerals_split),
           ("least_is_decided", "PA decides 'the least number with r has q' as it decides q at the least numeral for which it proves r",
            least_is_decided),
           ("name_rules", "each name is empty or a shorter name with a bit in front", MKTDSProofRules.name_rules),
           ("term_rules", "each term of PA is a variable, zero, a successor, a sum or a product", MKTDSProofRules.term_rules),
           ("proof_rules", "each proof is an axiom or a proof by modus ponens from two proofs", MKTDSProofRules.proof_rules),
           ("closing_is_unique", "the numerals of an environment, put for its variables in a code, give one result", MKTDSArithmeticValues.closing_is_unique),
           ("codes_are_closed", "in each code the numerals of an environment can be put for its variables", MKTDSArithmeticValues.codes_are_closed),
           ("equation_is_decided", "an equation holds in an environment exactly if PA proves it for the values", MKTDSArithmeticTruth.equation_is_decided),
           ("negation_is_decided", "if PA decides a, it decides not a, which holds exactly if a does not", MKTDSArithmeticTruth.negation_is_decided),
           ("conjunction_is_decided", "if PA decides a and b, it decides 'a and b', which holds exactly if both hold",
            MKTDSArithmeticTruth.conjunction_is_decided),
           ("disjunction_is_decided", "if PA decides a and b, it decides 'a or b', which holds exactly if one of them holds",
            MKTDSArithmeticTruth.disjunction_is_decided),
           ("bounded_all_is_decided", "'for all y up to t, c' holds exactly if c holds for each numeral up to the value of t",
            MKTDSArithmeticTruth.bounded_all_is_decided),
           ("bounded_some_is_decided", "'for some y up to t, c' holds exactly if c holds for a numeral up to the value of t",
            MKTDSArithmeticTruth.bounded_some_is_decided),
           ("number_names_one_tree", "if PA is consistent and proves two codes of numbers equal, they are numbers of the same tree",
            from_consistency MKTDSTrueNumbers.equal_trees),
           ("rules_describe_true_numbers",
            "if a and b name the smaller numbers of true judgements, one formula of PA says that n is the number of a true judgement",
            from_consistency MKTDSTrueNumbers.rules_describe_true_numbers),
           ("proof_predicate_of_arithmetic", "a formula of PA is its proof predicate: PA proves or refutes each instance, as it should",
            MKTDSProofPredicate.proof_predicate_of_arithmetic),
           ("consistency_instances_provable", "for each u with a number, PA proves that u is no proof of falsity",
            MKTDSProofPredicate.consistency_instances_provable),
           ("tree_theory_proves_parts", "if PA proves a, then PA with the axioms that are trees proves the tree part of a", MKTDSTreeProofs.tree_theory_proves_parts),
           ("trees_have_tree_proofs", "if PA proves a tree, some tree is a proof of it", MKTDSTreeProofs.trees_have_tree_proofs),
           ("least_is_equivalent", "if n is the least numeral for which PA proves r, then PA proves that q(n) is equivalent to 'the least number with r has q'",
            from_consistency least_is_equivalent),
           ("results_are_codes", "a term that is a code, put for a variable in a code, gives a code", results_are_codes),
           ("substituted_variable_is_absent", "a variable that is not free in t is not free in c with t put for it", substituted_variable_is_absent),
           ("number_of_pair_has_parts", "a tree with the number of a pair is a pair of trees", from_consistency MKTDSTrueNumbers.number_of_pair_has_parts),
           ("trees_have_quotations", "each tree has a quotation", MKTDSDiagonalLemma.trees_have_quotations),
           ("quotation_is_number", "the value of a quotation of a tree is the number of the tree", MKTDSDiagonalLemma.quotation_is_number),
           ("quotation_is_unique", "a tree has one quotation", MKTDSProvability.quotation_is_unique),
           ("fixed_points_exist", "the diagonal lemma: for a formula f and a formula a, some g is provably equivalent to: f of the number of g and its quotation, implies a",
            MKTDSDiagonalLemma.fixed_points_exist),
           ("provable_from_theorem", "if PA proves a and the closed term t has the number of a, PA proves the formula 'the formula with the number t is provable'",
            MKTDSProvability.provable_from_theorem),
           ("theorems_are_provable", "the first condition of Hilbert, Bernays and Loeb: if PA proves a, it proves that a is provable",
            MKTDSProvability.theorems_are_provable),
           ("in_complete_extensions_is_provable", "if each complete extension of PA has the formula a, PA proves a",
            MKTDSFreshNames.given_consistency MKTDSCompleteExtensions.in_complete_extensions_is_provable),
           ("second_derivability_condition", "the second condition: PA proves that if 'a implies c' and a are provable, c is provable",
            MKTDSExtensionProvability.second_derivability_condition),
           ("third_derivability_condition", "the third condition: PA proves that if a is provable, it is provable that a is provable",
            MKTDSExtensionConditions.third_derivability_condition),
           ("provability_has_fixed_points", "for each set a some g is provably equivalent to: g is provable, implies a",
            MKTDSProvabilityConditions.provability_has_fixed_points),
           ("arithmetic_provability_value", "the class arithmetic_provability gives a set a the formula 'a is provable'", MKTDSProvabilityConditions.arithmetic_provability_value),
           ("provability_is_operator", "'a is provable in PA' satisfies the conditions of Hilbert, Bernays and Loeb", MKTDSProvabilityConditions.provability_is_operator),
           ("operator_has_fixed_points", "'a is provable in PA' has the fixed points that the theorem of Loeb needs", MKTDSProvabilityConditions.operator_has_fixed_points),
           ("loeb_for_arithmetic", "the theorem of Loeb for PA: if PA proves 'if a is provable, then a', it proves a", MKTDSProvabilityConditions.loeb_for_arithmetic),
           ("arithmetic_does_not_prove_consistency", "the second incompleteness theorem for PA: PA does not prove that falsity is not provable",
            MKTDSProvabilityConditions.arithmetic_does_not_prove_consistency),
           ("open_provability_value", "the class open_provability gives a set a the formula 'a is provable at the numeral of n', where n is free in a",
            MKTDSOpenProvability.open_provability_value),
           ("open_provability_is_operator", "'a is provable at the numeral of n' satisfies the conditions of Hilbert, Bernays and Loeb",
            MKTDSOpenProvability.open_provability_is_operator),
           ("proofs_are_recognised", "PA proves: if n is a proof of a, this is provable at the numeral of n",
            MKTDSConsistencySelector.proofs_are_recognised),
           ("other_numbers_are_recognised", "PA proves: if n is no proof of a, this is provable at the numeral of n",
            MKTDSConsistencySelector.other_numbers_are_recognised),
           ("falsity_proof_formula", "'n is a proof of Bot' is a proof formula for PA",
            MKTDSConsistencySelector.falsity_proof_formula),
           ("provability_proof_formula", "'n is a proof of b(Bot)' is a proof formula for PA",
            MKTDSConsistencySelector.provability_proof_formula),
           ("consistency_scheme_provable_in_arithmetic", "PA proves its consistency scheme: for each n, 'n is no proof of Bot' is provable",
            MKTDSConsistencySelector.consistency_scheme_provable_in_arithmetic),
           ("consistency_scheme_not_strongly_provable_in_arithmetic", "PA does not prove 'n is no proof of Bot' for all n at once",
            MKTDSConsistencySelector.consistency_scheme_not_strongly_provable_in_arithmetic),
           ("provable_has_least_proof", "PA proves: if a is provable at the numeral of n, exactly one number is the least proof",
            MKTDSConsistencySelector.provable_has_least_proof),
           ("consistency_selector_is_total", "the selector of the consistency scheme: PA proves that for each n exactly one number is the least proof of 'n is no proof of Bot'",
            MKTDSConsistencySelector.consistency_selector_is_total),
           ("least_consistency_proof_is_unique", "at most one numeral is, provably in PA, the least proof of 'n is no proof of Bot'",
            MKTDSRecursiveSelector.least_consistency_proof_is_unique),
           ("selector_gives_least_proofs", "the selector gives for each numeral n a numeral that is, provably in PA, the least proof of 'n is no proof of Bot'",
            MKTDSRecursiveSelector.selector_gives_least_proofs),
           ("selector_is_primitive_recursive", "the selector of the consistency scheme of PA is primitive recursive",
            MKTDSRecursiveSelector.selector_is_primitive_recursive),
           ("deduction_theorem", "a theory with the axiom a proves c exactly if the theory proves a --> c",
            MKTDSAddedAxiom.deduction_theorem),
           ("operator_with_axiom", "a provability operator of d gives one of d with one more axiom",
            MKTDSOperatorWithAxiom.operator_with_axiom),
           ("fixed_points_with_axiom", "if the operator has fixed points, so has the one with the axiom",
            MKTDSOperatorWithAxiom.fixed_points_with_axiom),
           ("own_consistency_scheme", "if d recognises the proofs of a --> Bot, it proves the consistency scheme of d with a",
            MKTDSOperatorWithAxiom.own_consistency_scheme),
           ("consistency_scheme_of_extension", "PA proves the consistency scheme of PA with the axiom a: for each n, 'n is no proof of Bot from a' is provable from a",
            MKTDSArithmeticExtensions.consistency_scheme_of_extension),
           ("extension_does_not_prove_consistency", "if PA with the axiom a is consistent, it does not prove that it is",
            MKTDSArithmeticExtensions.extension_does_not_prove_consistency),
           ("pairs_are_decided", "PA decides its proof predicate at the number of each pair of numerals",
            MKTDSProofPairPredicate.pairs_are_decided),
           ("true_provability_is_proved", "if 'a is provable' is true in the standard model, PA proves a",
            MKTDSTrueProvability.true_provability_is_proved),
           ("iteration_begins", "the first of the iterated consistency statements is a theorem of logic",
            MKTDSIteratedConsistency.iteration_begins),
           ("iteration_goes_on", "the next one says the one before, and that PA with this axiom is consistent",
            MKTDSIteratedConsistency.iteration_goes_on),
           ("iteration_is_true", "the iterated consistency statements are true in the standard model",
            MKTDSIteratedConsistency.iteration_is_true),
           ("stage_is_extension", "the theory n of the consistency tower proves what PA proves from the statement n",
            MKTDSConsistencyTower.stage_is_extension),
           ("stage_is_consistent", "each theory of the consistency tower is consistent",
            MKTDSConsistencyTower.stage_is_consistent),
           ("stage_proves_consistency_before", "each theory of the tower proves the consistency of the one before, which this one does not prove",
            MKTDSConsistencyTower.stage_proves_consistency_before),
           ("union_is_consistent", "the union of PA, PA + Con(PA), ... is consistent",
            MKTDSConsistencyTower.union_is_consistent),
           ("proof_from_union", "a proof from this union is a proof from one of its theories",
            MKTDSConsistencyTower.proof_from_union),
           ("coded_theory_is_theory", "MKTDS as a coded theory contains propositional logic",
            MKTDSCodedMKTDS.coded_theory_is_theory),
           ("coded_generalisation", "the coded theory has the rule of generalisation: with a it proves 'for all y, a'",
            MKTDSCodedMKTDS.coded_generalisation),
           ("coded_theory_grows", "more signs and more definitions give a larger theory",
            MKTDSCodedMKTDS.coded_theory_grows),
           ("extended_mktds_is_larger", "the theory with the definitions of its own description contains coded MKTDS",
            MKTDSOwnConsistency.extended_mktds_is_larger),
           ("trees_have_names", "each tree has a name in the language of MKTDS",
            MKTDSOwnConsistency.trees_have_names),
           ("tree_names_are_terms", "the name of a tree is a term of extended_mktds",
            MKTDSOwnConsistency.tree_names_are_terms),
           ("instances_are_substitutions", "the name of a tree, put for x in 'x is no proof of Bot in coded_mktds', gives the member of the scheme",
            MKTDSOwnConsistency.instances_are_substitutions),
           ("strong_consistency_gives_instances", "if extended_mktds proves the one formula with x, it proves each member of the scheme",
            MKTDSOwnConsistency.strong_consistency_gives_instances),
           ("own_scheme_provable", "extended_mktds proves its scheme in the form 'for each x it is provable', if it recognises proofs",
            MKTDSOwnConsistency.own_scheme_provable),
           ("own_scheme_not_strongly_provable", "with fixed points, if consistent, it does not prove the one formula",
            MKTDSOwnConsistency.own_scheme_not_strongly_provable),
           ("meaning_of_substitution", "in the standard model, a term put for a variable gives the number of the term to the variable", MKTDSArithmeticModel.meaning_of_substitution),
           ("term_value_is_natural", "in the standard model, the value of a term is a natural number", MKTDSArithmeticModel.term_value_is_natural),
           ("arithmetic_axioms_are_true", "every axiom of PA is true in the standard model", MKTDSArithmeticModel.arithmetic_axioms_are_true),
           ("arithmetic_is_sound", "what PA proves is true in the standard model", MKTDSArithmeticModel.arithmetic_is_sound),
           ("arithmetic_is_consistent", "PA does not prove falsity", MKTDSArithmeticModel.arithmetic_is_consistent),
           ("naturals_have_a_bound", "two natural numbers are elements of a third one", naturals_have_a_bound),
           ("tower_begins", "the tower of theories begins with d", tower_begins),
           ("tower_goes_on", "each theory of the tower has one more axiom than the one before", tower_goes_on),
           ("tower_grows", "each theory of the tower is contained in the later ones", tower_grows),
           ("tower_is_directed", "the theories of the tower are directed", tower_is_directed),
           ("proof_in_tower", "a proof from the union of the tower is a proof from one of its theories", proof_in_tower),
           ("tower_is_consistent", "the union of a tower of consistent theories is consistent", tower_is_consistent),
           ("quotation_of_name_unique", "a name has one quotation", quotation_of_name_unique),
           ("names_have_quotations", "each name has a quotation", names_have_quotations),
           ("codes_have_quotations", "each code has a quotation", codes_have_quotations),
           ("not_free_parts", "what 'x is not free in a code' says of the parts of the code", not_free_parts),
           ("free_for_parts", "what 't is free for x in a code' says of the parts of the code", free_for_parts),
           ("different_names_verified", "a theory with the rules of codes proves that two different names are different", different_names_verified),
           ("not_free_verified", "a theory with the rules of codes proves 'x is not free in c' for each name x and code c for which it holds",
            not_free_verified),
           ("free_for_verified", "a theory with the rules of codes proves 't is free for x in c' for all codes for which it holds",
            free_for_verified),
           demonstration ("consistent_theory_proves_rules", "a consistent theory with the rules of codes", consistent_theory_proves_rules),
           ("implication_induction", "induction on implications: no set is built from implications without end", implication_induction),
           ("truth_class_exists", "for each class w of atoms there is a class of the formulas that are true when w is", truth_class_exists),
           ("truth_class_is_sound", "what is proved from true formulas is true", truth_class_is_sound),
           ("propositional_logic_consistent", "propositional logic does not prove falsity", propositional_logic_consistent),
           ("instance_of_open_variable", "the instance of the open variable at t is t", instance_of_open_variable),
           demonstration ("selector_proof_example", "a consistent theory with a selector proof", selector_proof_example),
           demonstration ("consistency_example", "a consistent theory that satisfies the hypotheses of consistency_scheme_not_strongly_provable",
            consistency_example),
           demonstration ("inconsistency_example", "a theory that satisfies the hypotheses of unprovability_of_inconsistency_not_provable",
            inconsistency_example),
           demonstration ("inconsistency_scheme_example", "a theory with a name of a pair, that satisfies the hypotheses of inconsistency_scheme_only_instances",
            inconsistency_scheme_example),
           demonstration ("consistency_selector_example", "a consistent theory that satisfies the hypotheses of consistency_scheme_has_selector",
            consistency_selector_example),
           demonstration ("no_selector_example", "a theory that satisfies the hypotheses of inconsistency_scheme_has_no_selector", no_selector_example)]
        end
    val entries : entry list = system_entries @ library_entries
    val () = EntryNames.check "MKTDS"
      {statements = List.map #1 MKTDSPedestal.axioms @ List.map (fn s : scheme => #name s) schemes @ List.map (fn e : entry => #name e) entries,
       symbols = List.map (fn s : symbol => #name s) primitives @ List.map (fn d : definition => #name d) (MKTDSPedestal.definitions ())}
  end
end;
