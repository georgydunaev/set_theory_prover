#!/usr/bin/env python3
"""PLAN 12 (#8480): each program/mktd1/theories/*.mktd1 file, read by
program/mktd1/theories/mktd1_reader.ML, proves exactly the statements that the SML library file it
translates (program/mktd1/library/<same stem>.ML) named, within the size budget; a wrong step is
refused. Loads the MKTD1A library, which reads the .mktd1 files (mktd1/library/foundations.ML), from
the heap of tools/heap_debug.sh (saved first when it is stale, which takes minutes).

[WHY] The statements of the SML file are the specification: RECORDED holds them as
tools/mktd1_statements.ML printed them while the library still loaded the SML file. A file is not read a second
time on top of the library, where its definitions are registered already. Two statements were nested conjunctions in SML and
are one conjunction of three here (decision mktd1/list-connectives). The size budget of a
deleted SML file is in tools/mktd1_source_sizes.py (DELETED_SML)."""

import os
import re
import subprocess
import tempfile
import sys
import unittest

sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "tools"))
from mktd1_source_sizes import DELETED_SML, size  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
THEORIES = os.path.join(ROOT, "program", "mktd1", "theories")
LIBRARY = os.path.join(ROOT, "program", "mktd1", "library")
FILES = sorted(f for f in os.listdir(THEORIES) if f.endswith(".mktd1"))

# the statements of the SML files, file by file, in the order of the file
RECORDED = {
    "binary_intersection.mktd1": [
        ("lem_member_of_intersection",
         '(forall (A:Class)forall (B:Class)forall (w:Class)((w in (A n+ B)) <--> ((w in A) /\\ (w in B))))'),
        ("lem_intersection_transitive",
         '(forall (K:Class)forall (L:Class)((isTransClass(K) /\\ isTransClass(L)) --> isTransClass((K n+ L))))'),
    ],
    "class_of_ordinals.mktd1": [
        ("lem_member_of_ordinals_is_set",
         '(forall (x in ON)(x set))'),
        ("lem_member_of_ordinals_is_ordinal",
         '(forall (x in ON)isOrdClass(x))'),
        ("lem_set_ordinal_in_ordinals",
         '(forall (x:Class)(((x set) /\\ isOrdClass(x)) --> (x in ON)))'),
        ("lem_member_of_ordinal_is_ordinal",
         '(forall (B:Class)forall (a:Class)((isOrdClass(B) /\\ (a in B)) --> isOrdClass(a)))'),
        ("lem_ordinals_transitive",
         'isTransClass(ON)'),
        ("thm_ordinals_is_ordinal",
         'isOrdClass(ON)'),
    ],
    "empty_set.mktd1": [
        ("lem_empty_set_has_no_member",
         '(forall (x:Class)(x notin EmptySet))'),
        ("thm_empty_set_is_subclass",
         '(forall (X:Class)(EmptySet c= X))'),
        ("lem_subclass_of_empty_set_is_empty",
         '(forall (X:Class)((X c= EmptySet) --> (X=EmptySet)))'),
        ("lem_empty_set_is_ordinal",
         'isOrdClass(EmptySet)'),
    ],
    "intensionality.mktd1": [
        ("thm_intensionality",
         '(forall (X:Class)forall (Y:Class)(((X set) /\\ (Y set)) --> ((forall (W:Class)((X in W) <--> (Y in W))) --> (X=Y))))'),
    ],
    "omega_inductive.mktd1": [
        ("thm_omega_inductive",
         'isIndClass(omega)'),
        ("lem_omega_in_inductive_class",
         '(forall (Q:Class)(isIndClass(Q) --> (omega c= Q)))'),
    ],
    "ordinal_successor.mktd1": [
        ("thm_transitive_successor_sub_power",
         '(forall (a:Class)(isTransClass(a) --> ((a u+ {a}) c= Power(a))))'),
        ("lem_pair_of_equals_is_singleton",
         '(forall (a:Class)({a,a}={a}))'),
        ("lem_successor_of_ordinal_is_ordinal",
         '(forall (B:Class)(isOrdClass(B) --> isOrdClass((B u+ {B}))))'),
    ],
    "ordinals_inductive.mktd1": [
        ("thm_ordinals_inductive",
         'isIndClass(ON)'),
    ],
    "recursion_coherence.mktd1": [
        ("lem_restriction_is_subclass",
         '(forall (F:Class)forall (A:Class)(Restrict(F,A) c= F))'),
        ("lem_equal_restrictions",
         '(forall (F:Class)forall (H:Class)forall (B:Class)(GraphAgree(F,H) --> ((forall (C in B)(F(C)=H(C))) --> (Restrict(F,B)=Restrict(H,B)))))'),
        ("lem_recursion_solutions_agree",
         '(forall (G:Class)forall (F:Class)forall (H:Class)forall (K:Class)forall (L:Class)(RecursionLaw(F,G,K) --> (RecursionLaw(H,G,L) --> (isTransClass((K n+ L)) --> (GraphAgree(F,H) --> forall (A in (K n+ L))((Restrict(F,A)=Restrict(H,A)) /\\ ((F(A)=G(Restrict(F,A))) /\\ (F(A)=H(A)))))))))'),
        ("thm_transfinite_approx_coherence",
         '(forall (G:Class)forall (g:Class)forall (h:Class)forall (A:Class)((TransfiniteApprox(G,g) /\\ (TransfiniteApprox(G,h) /\\ (GraphAgree(g,h) /\\ (A in (Dom(g) n+ Dom(h)))))) --> ((Restrict(g,A)=Restrict(h,A)) /\\ ((g(A)=G(Restrict(g,A))) /\\ (g(A)=h(A))))))'),
        ("thm_transfinite_recursion_equation",
         '(forall (G:Class)forall (g:Class)forall (F:Class)forall (A:Class)((TransfiniteApprox(G,g) --> ((g set) /\\ (g c= TransfiniteRec(G)))) /\\ (((forall (B in ON)exists (h:Class)(TransfiniteApprox(G,h) /\\ ((B in Dom(h)) /\\ ((F(B)=h(B)) /\\ (Restrict(F,B)=Restrict(h,B)))))) /\\ (A in ON)) --> (F(A)=G(Restrict(F,A))))))'),
        ("thm_transfinite_recursion_uniqueness",
         '(forall (G:Class)forall (F:Class)forall (H:Class)forall (A:Class)(((RecursionLaw(F,G,ON) /\\ RecursionLaw(H,G,ON)) /\\ (GraphAgree(F,H) /\\ (A in ON))) --> ((Restrict(F,A)=Restrict(H,A)) /\\ (F(A)=H(A)))))'),
    ],
    "union_closure.mktd1": [
        ("lem_union_closed_from_identity_witness",
         '(forall (U:Class)forall (f:Class)(((isTransClass(U) /\\ isIndexedUnionClosed(U)) /\\ ((f class-function) /\\ ((V c= Dom(f)) /\\ forall (a in V)(f(a)=a)))) --> forall (x in U)(Unionx in U)))'),
    ],
    "von_neumann_hierarchy.mktd1": [
        ("lem_von_neumann_step_on_stage",
         '(forall (f:Class)forall (V:Class)forall (A:Class)(((Dom(f)=A) /\\ forall (b in A)(f(b)=V(b))) --> (VonNeumannStepG(f)=Union{y|exists (b in A)(y=Power(V(b)))})))'),
        ("thm_von_neumann_hierarchy_by_transfinite_recursion",
         '(forall (F:Class)forall (V:Class)forall (A:Class)(((forall (b:Class)(b notin Dom(F))) --> (VonNeumannStepG(F)=EmptySet)) /\\ (((V(A)=VonNeumannStepG(F)) /\\ ((Dom(F)=A) /\\ FamEqOver(F,V,A))) --> ((VonNeumannStepG(F)=Union{y|exists (b in A)(y=Power(V(b)))}) /\\ (V(A)=Union{y|exists (b in A)(y=Power(V(b)))})))))'),
    ],
    "universe_is_a_stage.mktd1": [
        ("lem_stage_of_universe",
         '(forall (F:Class)forall (U:Class)(isVStageSequence(F) --> (isNonemptyLimitOrd((U n+ ON)) --> (MapsInto(F,(U n+ ON),U) --> (F((U n+ ON))=Union{Y|exists (B in (U n+ ON))(Y=F(B))})))))'),
        ("thm_von_neumann_stage_sub_universe",
         '(forall (V:Class)forall (U:Class)((isVStageSequence(V) /\\ (isTransClass(U) /\\ (isNonemptyLimitOrd((U n+ ON)) /\\ MapsInto(V,(U n+ ON),U)))) --> (V((U n+ ON)) c= U)))'),
        ("thm_universe_sub_von_neumann_stage",
         '(forall (V:Class)forall (R:Class)forall (U:Class)((isVStageSequence(V) /\\ (SetRankLaws(R,V) /\\ (isNonemptyLimitOrd((U n+ ON)) /\\ (MapsInto(V,(U n+ ON),U) /\\ MapsInto(R,U,U))))) --> (U c= V((U n+ ON)))))'),
        ("lem_universe_eq_stage",
         '(forall (F:Class)forall (R:Class)forall (U:Class)((isVStageSequence(F) /\\ (SetRankLaws(R,F) /\\ ((U class-universe) /\\ (MapsInto(F,(U n+ ON),U) /\\ MapsInto(R,U,U))))) --> (isNonemptyLimitOrd((U n+ ON)) /\\ (U=F((U n+ ON))))))'),
        ("thm_universe_eq_von_neumann_stage_inter_on",
         '(forall (U:Class)((isVStageSequence(VStageGraph) /\\ (SetRankLaws(SetRankGraph,VStageGraph) /\\ ((U class-universe) /\\ (MapsInto(VStageGraph,(U n+ ON),U) /\\ MapsInto(SetRankGraph,U,U))))) --> (isNonemptyLimitOrd((U n+ ON)) /\\ (U=VStageGraph((U n+ ON))))))'),
    ],
    "universe_ordinals.mktd1": [
        ("lem_transitive_inter_ordinals_is_ordinal",
         '(forall (U:Class)(isTransClass(U) --> isOrdClass((U n+ ON))))'),
        ("lem_universe_contains_subclasses",
         '(forall (U:Class)forall (B:Class)forall (X:Class)((U class-universe) --> ((B in U) --> ((X c= B) --> (X in U)))))'),
        ("lem_universe_contains_empty_set",
         '(forall (U:Class)((U class-universe) --> (EmptySet in U)))'),
        ("lem_universe_contains_ordinal_successor",
         '(forall (U:Class)forall (a:Class)((U class-universe) --> ((a in U) --> (isOrdClass(a) --> ((a u+ {a}) in U)))))'),
        ("thm_universe_inter_on_is_ordinal",
         '(forall (U:Class)((U class-universe) --> isOrdClass((U n+ ON))))'),
        ("thm_universe_inter_on_is_limit_ordinal",
         '(forall (U:Class)((U class-universe) --> isNonemptyLimitOrd((U n+ ON))))'),
    ],
    "universal_class_inductive.mktd1": [
        ("thm_universal_class_inductive",
         'isIndClass(V)'),
    ],
    "universal_class_not_cardinal.mktd1": [
        ("lem_singleton_of_set_is_set",
         '(forall (a:Class)((a set) --> ({a} set)))'),
        ("thm_universal_class_not_cardinal",
         '(~isCard(V))'),
    ],
    "class_induction.mktd1": [
        ("thm_transitive_class_induction",
         '(forall (K:Class)forall (A:Class)((isTransClass(K) /\\ ((K n+ Power(A)) c= A)) --> (K c= A)))'),
    ],
    "proper_classes.mktd1": [
        ("thm_not_in_self",
         '(forall (x:Class)(x notin x))'),
        ("thm_burali_forti_on_proper",
         '(ON proper)'),
        ("thm_v_is_proper_class",
         '(V proper)'),
    ],
    "ordinal_comparison.mktd1": [
        ("lem_ordinal_induction",
         '(forall (P:Class)((forall (k in ON)((forall (z in k)(z in P)) --> (k in P))) --> (ON c= P)))'),
        ("lem_ordinal_member_is_subclass",
         '(forall (a:Class)forall (b:Class)((a in ON) --> ((b in a) --> (b c= a))))'),
        ("lem_ordinal_comparison_symmetric",
         '(forall (a:Class)forall (b:Class)(((a in b) \\/ ((a=b) \\/ (b in a))) --> ((b in a) \\/ ((b=a) \\/ (a in b)))))'),
        ("lem_ordinal_inclusion_from_comparison",
         '(forall (a:Class)forall (b:Class)((a in ON) --> ((b notin a) --> ((forall (z in a)((z in b) \\/ ((z=b) \\/ (b in z)))) --> (a c= b)))))'),
        ("lem_ordinal_trichotomy",
         '(forall (A in ON)forall (B in ON)((A in B) \\/ ((A=B) \\/ (B in A))))'),
        ("lem_nonempty_ordinal_subclass_has_least_element",
         '(forall (S:Class)((S c= ON) --> ((exists (z:Class)(z in S)) --> exists (m in S)forall (y in S)((m=y) \\/ (m in y)))))'),
        ("lem_nonempty_ordinal_subclass_contains_intersection",
         '(forall (S:Class)((S c= ON) --> ((exists (z:Class)(z in S)) --> (InterS in S))))'),
    ],
    "cardinal_bounds.mktd1": [
        ("lem_cardinality_inclusion_from_ordinal_bounds",
         '(forall (X:Class)forall (D:Class)((forall (a in ON)((D <= a) --> (X <= a))) --> (|X| c= |D|)))'),
        ("thm_set_by_ordinal_injection_bounds",
         '(forall (X:Class)forall (D:Class)((D set) --> ((forall (a in ON)((D <= a) --> (X <= a))) --> (X set))))'),
    ],
    "class_preuniverses.mktd1": [
        ("thm_empty_limit_ordinal",
         'isLimitOrd(EmptySet)'),
        ("thm_omega_not_class_preuniverse",
         '(~(omega class-preuniverse))'),
        ("thm_identity_class_function",
         '((IdentityClassFunction class-function) /\\ (Dom(IdentityClassFunction)=V) /\\ forall (a in V)(IdentityClassFunction(a)=a))'),
        ("thm_universe_union_closed_from_indexed_union",
         '(forall (U:Class)((isTransClass(U) /\\ isIndexedUnionClosed(U)) --> forall (x in U)(Unionx in U)))'),
    ],
    "empty_recursion_approximation.mktd1": [
        ("thm_empty_recursion_approximation",
         '(forall (G:Class)ApproxOn(G,EmptySet,EmptySet))'),
    ],
    "family_models.mktd1": [
        ("lem_sigma_model",
         '(forall (F:Class)forall (x:Class)forall (y:Class)((F family) --> (((x in Dom(F)) /\\ (y in F(x))) <--> ((x,y) in {s|exists (a:Class)exists (b:Class)((s=(a,b)) /\\ (a in Dom(F)) /\\ (b in F(a)))}))))'),
    ],
    "kuratowski_injectivity.mktd1": [
        ("lem_kuratowski_pair_injective",
         '(forall (a:Class)forall (b:Class)forall (c:Class)forall (d:Class)((((a set) /\\ (b set)) /\\ ((c set) /\\ (d set))) --> ((opairK(a,b)=opairK(c,d)) --> ((a=c) /\\ (b=d)))))'),
    ],
    "projection_sets.mktd1": [
        ("lem_tagged_projection_set",
         '(forall (s:Class)forall (L:Class)((L set) --> (pr(s)(L) set)))'),
        ("lem_dunaev_pair_set_iff",
         '(forall (A:Class)forall (B:Class)(((A,B) set) <--> ((A set) /\\ (B set))))'),
        ("lem_value_at_proper_class",
         '(forall (F:Class)forall (a:Class)((a proper) --> (F(a)=V)))'),
        ("lem_von_neumann_stage_at_on",
         '(VStageGraph(ON)=V)'),
        # not from the SML file: added with program/mktd1/library/ordered_pairs.ML
        ("lem_kuratowski_pair_set",
         '(forall (a:Class)forall (b:Class)(((a set) /\\ (b set)) --> (opairK(a,b) set)))'),
    ],
    "proper_universe.mktd1": [
        ("lem_proper_tight_class_is_universal",
         '(forall (U:Class)(((U proper) /\\ isTight(U)) --> (U=V)))'),
        ("lem_proper_universe_eq_von_neumann_stage",
         '(forall (U:Class)(((U proper) /\\ (U class-universe)) --> (isNonemptyLimitOrd((U n+ ON)) /\\ (U=VStageGraph((U n+ ON))))))'),
    ],
    "regularity.mktd1": [
        ("thm_epsilon_induction_iff_regularity",
         '((forall (X:Class)((Power(X) c= X) --> (V c= X))) <--> (forall (A:Class)((exists (x:Class)(x in A)) --> exists (x in A)forall (y in x)(y notin A))))'),
        ("thm_regularity",
         '(forall (A:Class)((exists (x:Class)(x in A)) --> exists (x in A)forall (y in x)(y notin A)))'),
    ],
    "type_conditionals.mktd1": [
        ("thm_simple_conditional_true",
         '(forall (A:Class)forall (B:Class)([| CIF T THEN A ELSE B FI |]=A))'),
        ("thm_simple_conditional_false",
         '(forall (A:Class)forall (B:Class)([| CIF F THEN A ELSE B FI |]=B))'),
        ("thm_dependent_conditional_true",
         '(forall (x:Class)forall (y:Class)forall (X:Class)forall (Y:Class)((x in X) --> ([| CIF T THEN x ELSE y FI |] in [| CIF T THEN X ELSE Y FI |])))'),
        ("thm_dependent_conditional_false",
         '(forall (x:Class)forall (y:Class)forall (X:Class)forall (Y:Class)((y in Y) --> ([| CIF F THEN x ELSE y FI |] in [| CIF F THEN X ELSE Y FI |])))'),
    ],
    "universal_class_cardinality.mktd1": [
        ("thm_cardinality_of_universal_class", "(|V|=ON)"),
        ("thm_ordinals_cardinal", "isCard(ON)"),
    ],
    "cardinal_regular.mktd1": [
        ("thm_infinite_union_bound",
         '(forall (X:Class)forall (I:Class)((omega <= X) --> ((I <= X) --> ((forall (x in I)(x <= X)) --> (UnionI <= X)))))'),
        ("thm_countable_union",
         '(forall (I:Class)((I <= omega) --> ((forall (x in I)(x <= omega)) --> (UnionI <= omega))))'),
        ("thm_successor_cardinal_regular",
         '(forall (X:Class)forall (B:Class)((omega <= X) --> ((B c= SuccCard(X)) --> ((B < SuccCard(X)) --> (UnionB in SuccCard(X))))))'),
    ],
    "cardinal_successor.mktd1": [
        ("lem_ordinal_cardinality_sub",
         '(forall (a in ON)(|a| c= a))'),
        ("lem_successor_cardinal_member",
         '(forall (X:Class)forall (a:Class)((a in SuccCard(X)) <--> ((a in ON) /\\ (a <= X))))'),
        ("lem_successor_cardinal_sub_ordinals",
         '(forall (X:Class)(SuccCard(X) c= ON))'),
        ("thm_successor_cardinal_ordinal",
         '(forall (X:Class)isOrdClass(SuccCard(X)))'),
        ("lem_successor_cardinal_sub_larger_set",
         '(forall (X:Class)forall (Y:Class)((Y set) --> ((X < Y) --> (SuccCard(X) c= |Y|))))'),
        ("thm_successor_cardinal_set",
         '(forall (X:Class)((X set) --> (SuccCard(X) set)))'),
        ("thm_successor_cardinal_in_on",
         '(forall (X:Class)((X set) --> (SuccCard(X) in ON)))'),
        ("thm_successor_cardinal_of_proper_class",
         '(forall (X:Class)((X proper) --> (SuccCard(X)=ON)))'),
        ("thm_set_less_than_successor_cardinal",
         '(forall (X:Class)((X set) --> (X < SuccCard(X))))'),
        ("thm_successor_cardinal_least",
         '(forall (X:Class)forall (Y:Class)((X < Y) --> (SuccCard(X) <= Y)))'),
        ("thm_less_iff_successor_cardinal_le",
         '(forall (X:Class)forall (Y:Class)((X set) --> ((X < Y) <--> (SuccCard(X) <= Y))))'),
        ("thm_less_successor_cardinal_iff",
         '(forall (X:Class)forall (Y:Class)((X set) --> ((Y < SuccCard(X)) <--> (Y <= X))))'),
        ("thm_successor_cardinal_is_cardinal",
         '(forall (X:Class)isCard(SuccCard(X)))'),
    ],
    "function_restrictions.mktd1": [
        ("lem_restriction_is_function",
         '(forall (F:Class)forall (D:Class)((F class-function) --> ((D set) --> (Restrict(F,D) function))))'),
        ("lem_restriction_in_functions",
         '(forall (F:Class)forall (a:Class)forall (B:Class)((F class-function) --> ((a set) --> ((a c= Dom(F)) --> ((forall (x in a)(F(x) in B)) --> (Restrict(F,a) in Functions(a,B)))))))'),
    ],
    "cardinal_cofinality.mktd1": [
        ("thm_cofinality",
         '(forall (a in ON)(((Cofinality(a) in ON) /\\ (Cofinality(a) c= a)) /\\ exists (g in Functions(Cofinality(a),a))forall (x in a)exists (y in Cofinality(a))(x c= g(y))))'),
    ],
    "universe_height.mktd1": [
        ("thm_class_universe_cardinality",
         '(forall (U:Class)((U class-universe) --> (|U|=(U n+ ON))))'),
        ("thm_class_universe_strong_limit",
         '(forall (U:Class)((U class-universe) --> forall (x in U)(|Power(x)| in |U|)))'),
        ("thm_class_universe_regular",
         '(forall (U:Class)((U class-universe) --> forall (B:Class)((B c= |U|) --> ((B < |U|) --> (UnionB in |U|)))))'),
        ("thm_inaccessible_above_ordinal",
         '(forall (a in ON)exists (U:Class)((U universe) /\\ (a in |U|)))'),
    ],
    "cardinal_aleph_powers.mktd1": [
        ("thm_aleph_power",
         '(forall (F:Class)forall (Y:Class)(((F(EmptySet)=omega) /\\ forall (x in omega)(F((x u+ {x}))=SuccCard(F(x)))) --> (((omega <= Y) /\\ (Y set)) --> forall (x in omega)(|Functions(Y,F(x))|=|ClassProduct(Power(Y),F(x))|))))'),
    ],
    "cardinal_induction_cases.mktd1": [
        ("thm_in_own_successor_cardinal",
         '(forall (X in ON)(X in SuccCard(X)))'),
        ("thm_cardinal_induction_by_cases",
         '(forall (P:Class)((EmptySet in P) --> ((forall (k in ON)(isCard(k) --> ((k in P) --> (SuccCard(k) in P)))) --> ((forall (k in ON)(isLimitCard(k) --> ((forall (m in k)(isCard(m) --> (m in P))) --> (k in P)))) --> forall (k in ON)(isCard(k) --> (k in P))))))'),
        ("thm_limit_cardinal_closed",
         '(forall (k in ON)(isLimitCard(k) --> forall (m:Class)(((m in k) /\\ isCard(m)) --> (SuccCard(m) in k))))'),
    ],
    "universal_class_size.mktd1": [
        ("thm_set_less_than_universal_class", "(forall (B in V)(B < V))"),
    ],
    "universal_class_tightness.mktd1": [
        ("thm_universal_tightness_iff_proper_class_injections",
         '(isTight(V) <--> (forall (B:Class)((B proper) --> (V <= B))))'),
        ("thm_universal_tightness_implies_ordinal_injection",
         '(isTight(V) --> (V <= ON))'),
    ],
    "unordered_set_pair.mktd1": [
        ("thm_unordered_set_pair",
         '(forall (a:Class)forall (b:Class)(((a set) /\\ (b set)) --> (({a,b} set) /\\ forall (z:Class)((z in {a,b}) <--> ((z=a) \\/ (z=b))))))'),
        ("thm_singleton_is_set",
         '(forall (a:Class)((a set) --> ({a} set)))'),
    ],
}


def sml_file(name):
    return os.path.join(LIBRARY, name[: -len(".mktd1")] + ".ML")


# shared files of general lemmas (decision mktd1/shared-lemmas): no SML file, no budget of their own
SHARED = [f for f in FILES if not os.path.exists(sml_file(f)) and f[: -len(".mktd1")] not in DELETED_SML]

SCRIPT = r'''
fun lemmas path = List.mapPartial (fn Mktd1Reader.Lemma l => SOME l | _ => NONE) (Mktd1Reader.readEntries path);
val _ = (lemmas "WRONG_FILE"; print "WRONG-ACCEPTED\n") handle Mktd1Reader.Mktd1Error m => print ("WRONG-REFUSED " ^ m ^ "\n");
val _ = (ignore (Mktd1Reader.readEntries "DEF_RULE_FILE");
         if Thm.Stmt_Expression (Thm.named_theorem "lem_test_def_and_rule") =
            Thm.Stmt_Expression (Mktd1Reader.theorem "lem_test_def_and_rule") andalso
            List.exists (fn (n, _) => n = "rul_test_and_comm") (!SeqKitBase.alias_notes)
         then print ("DEF-RULE-OK " ^ AnsiiParser.printAnsiiTruth (SeqKitBase.concl (Mktd1Reader.theorem "lem_test_def_and_rule")) ^ "\n")
         else print "DEF-RULE-ERR mismatch\n")
        handle e => print ("DEF-RULE-ERR " ^ exnMessage e ^ "\n");
val _ = (Mktd1Reader.readEntries "BAD_DEF_FILE"; print "BAD-DEF-ACCEPTED\n")
        handle Mktd1Reader.Mktd1Error m => print ("BAD-DEF-REFUSED " ^ m ^ "\n");
val _ = (Mktd1Reader.readEntries "LABEL_FILE";
         case DiscouragedUsage.advice "def_test_label" of
             SOME {reason = DiscouragedUsage.ModelSpecific, use = ["lem_test_a", "lem_test_b"], allowed = ["lem_test_c"]} => print "LABEL-OK\n"
           | _ => print "LABEL-ERR\n")
        handle e => print ("LABEL-ERR " ^ exnMessage e ^ "\n");
val _ = List.app (fn f => (Mktd1Reader.readEntries f; print "BAD-LABEL-ACCEPTED\n")
                    handle Mktd1Reader.Mktd1Error m => print ("BAD-LABEL-REFUSED " ^ m ^ "\n")) [BAD_LABEL_FILES];
val _ = (Mktd1Reader.readEntries "BAD_RULE_FILE"; print "BAD-RULE-ACCEPTED\n")
        handle Mktd1Reader.Mktd1Error m => print ("BAD-RULE-REFUSED " ^ m ^ "\n");
'''

WRONG = """theory MKTD1A;
lemma wrong : forall A B. CIF T THEN A ELSE B FI = B
proof take A B; show CIF T THEN A ELSE B FI = B by use (if_true {T} [A, B]) top; qed;
"""

DEF_RULE = """theory MKTD1A;
definition def_test_sub_self (X) : TestSubSelf(X) <--> X c= X;
definition def_test_pair_self (X) : testPairSelf(X) = {X, X};
definition def_test_mem_sub (A) elem z : z in TestMemSub(A) <--> z set /\\ z c= A;
defAlias def_test_sub_self_alias := def_test_sub_self;
rule rul_test_and_comm [A B] (h : A c= B /\\ B c= A) : B c= A /\\ A c= B
proof
  show B c= A /\\ A c= B by andI (andE2 h) (andE1 h);
qed;
lemma lem_test_def_and_rule : forall X. X set --> TestSubSelf(X) /\\ (X in TestMemSub(X)) /\\ (testPairSelf(X) = {X, X})
proof
  take X; assume sx : X set;
  have sub : X c= X by eqSub1 (refl [X]);
  have p1 : TestSubSelf(X) by bwd (unfold def_test_sub_self_alias [X]) sub;
  have sw : X c= X /\\ X c= X by rul_test_and_comm [X, X] (andI sub sub);
  have p2 : X in TestMemSub(X) by bwd (unfold def_test_mem_sub [X, X]) (andI sx (andE1 sw));
  have p3 : testPairSelf(X) = {X, X} by unfold def_test_pair_self [X];
  show TestSubSelf(X) /\\ (X in TestMemSub(X)) /\\ (testPairSelf(X) = {X, X}) by andI p1 p2 p3;
qed;
"""

BAD_DEF = """theory MKTD1A;
definition def_bad_unclosed (X) : BadUnclosed(X) <--> X = Y;
"""

BAD_RULE = """theory MKTD1A;
rule rul_bad [A B] (h : A c= B) : B c= A
proof
  show B c= A by h;
qed;
"""


LABEL = """theory MKTD1A;
discouraged def_test_label : model-specific use lem_test_a lem_test_b allowed lem_test_c;
"""

# a reason that does not exist, a reason without an entry to use, a label given twice, a word in the wrong place
BAD_LABELS = ["def_test_1 : old-fashioned use lem_test_a", "def_test_2 : weaker", "def_test_label : weaker use lem_test_a",
              "def_test_3 : weaker instead lem_test_a", "def_test_4 : unchecked allowed"]


def lemma_names(path):
    with open(path, encoding="utf-8") as f:
        return re.findall(r"^lemma\s+([A-Za-z0-9_']+)\s*:", f.read(), re.M)


class TestMktd1Reader(unittest.TestCase):
    def test_files_prove_the_library_statements(self):
        subprocess.run(["bash", "tools/heap_debug.sh", "save"], cwd=ROOT, check=True,
                       capture_output=True, timeout=1800)
        with tempfile.TemporaryDirectory() as tmp:
            wrong = os.path.join(tmp, "wrong.mktd1")
            with open(wrong, "w", encoding="utf-8") as f:
                f.write(WRONG)
            def_rule = os.path.join(tmp, "def_rule.mktd1")
            with open(def_rule, "w", encoding="utf-8") as f:
                f.write(DEF_RULE)
            bad_def = os.path.join(tmp, "bad_def.mktd1")
            with open(bad_def, "w", encoding="utf-8") as f:
                f.write(BAD_DEF)
            bad_rule = os.path.join(tmp, "bad_rule.mktd1")
            with open(bad_rule, "w", encoding="utf-8") as f:
                f.write(BAD_RULE)
            label = os.path.join(tmp, "label.mktd1")
            with open(label, "w", encoding="utf-8") as f:
                f.write(LABEL)
            bad_labels = [os.path.join(tmp, f"bad_label_{i}.mktd1") for i in range(len(BAD_LABELS))]
            for path, text in zip(bad_labels, BAD_LABELS):
                with open(path, "w", encoding="utf-8") as f:
                    f.write(f"theory MKTD1A;\ndiscouraged {text};\n")
            script = os.path.join(tmp, "check.ML")
            with open(script, "w", encoding="utf-8") as f:
                f.write(
                    SCRIPT.replace("WRONG_FILE", wrong)
                    .replace("DEF_RULE_FILE", def_rule)
                    .replace("BAD_DEF_FILE", bad_def)
                    .replace("BAD_LABEL_FILES", ", ".join(f'"{path}"' for path in bad_labels))
                    .replace("LABEL_FILE", label)
                    .replace("BAD_RULE_FILE", bad_rule)
                )
            res = subprocess.run(["bash", "tools/heap_debug.sh", "gen", os.path.join(ROOT, "tools", "mktd1_statements.ML"), script], cwd=ROOT,
                                 capture_output=True, text=True, timeout=900,
                                 env=dict(os.environ, OBELISK_GEN_DIR=tmp))
            self.assertEqual(res.returncode, 0, (res.stdout + res.stderr)[-3000:])
            with open(os.path.join(tmp, "MKTD1A_STATEMENTS.txt"), encoding="utf-8") as f:
                proved = dict(line.rstrip("\n").split("  ", 1) for line in f)
        out = res.stdout + res.stderr
        for name in FILES:
            for lemma in lemma_names(os.path.join(THEORIES, name)):
                self.assertIn(lemma, proved, name)
            for lemma, statement in RECORDED.get(name, []):
                self.assertEqual(proved[lemma], statement, name)
        self.assertIn("WRONG-REFUSED", out, out[-3000:])
        self.assertIn("DEF-RULE-OK ", out, out[-3000:])
        self.assertNotIn("DEF-RULE-ERR", out, out[-3000:])
        self.assertIn("BAD-DEF-REFUSED", out, out[-3000:])
        self.assertIn("BAD-RULE-REFUSED", out, out[-3000:])
        self.assertIn("LABEL-OK", out, out[-3000:])
        self.assertEqual(out.count("BAD-LABEL-REFUSED"), len(BAD_LABELS), out[-3000:])

    def test_same_names_as_the_recorded_statements(self):
        for name in (f for f in FILES if f not in SHARED):
            with self.subTest(name):
                expected = [lemma for lemma, _ in RECORDED[name]]
                self.assertEqual(lemma_names(os.path.join(THEORIES, name)), expected)

    def test_budget(self):
        for name in (f for f in FILES if f not in SHARED):
            with self.subTest(name):
                budget = (os.path.getsize(sml_file(name)) if os.path.exists(sml_file(name))
                          else DELETED_SML[name[: -len(".mktd1")]])
                self.assertLessEqual(size(name), budget)


if __name__ == "__main__":
    unittest.main()
