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
from mktd1_source_sizes import DELETED_SML, within_budget  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
THEORIES = os.path.join(ROOT, "program", "mktd1", "theories")
LIBRARY = os.path.join(ROOT, "program", "mktd1", "library")
FILES = sorted(f for f in os.listdir(THEORIES) if f.endswith(".mktd1"))

# the statements of the SML files, file by file, in the order of the file
RECORDED = {
    "cardinal_cofinality_laws.mktd1": [
        ("thm_cofinality_least",
         '(forall (a:Class)forall (S:Class)((a in ON) --> (((S c= a) /\\ forall (x in a)exists (y in S)(x c= y)) --> (Cofinality(a) c= |S|))))'),
        ("thm_cofinal_subclass_exists",
         '(forall (a in ON)exists (S:Class)(((S c= a) /\\ forall (x in a)exists (y in S)(x c= y)) /\\ (|S|=Cofinality(a))))'),
        ("thm_cofinality_is_cardinal",
         '(forall (a in ON)isCard(Cofinality(a)))'),
        ("thm_cardinal_less_cofinal_power",
         '(forall (K in ON)(isCard(K) --> ((omega c= K) --> (K < Functions(Cofinality(K),K)))))'),
        ("thm_cofinality_of_power_class",
         '(forall (X:Class)((X set) --> ((omega <= X) --> (X < Cofinality(|Power(X)|)))))'),
        ("thm_cofinality_of_successor_cardinal",
         '(forall (X:Class)((X set) --> ((omega <= X) --> (Cofinality(SuccCard(X))=SuccCard(X)))))'),
        ("lem_aleph_omega_cofinal",
         '(forall (A:Class)(isAlephSequence(A) --> ((A[omega] c= A(omega)) /\\ forall (x in A(omega))exists (y in A[omega])(x c= y))))'),
        ("thm_power_of_omega_is_not_aleph_omega",
         '(forall (A:Class)(isAlephSequence(A) --> (|Power(omega)| != A(omega))))'),
    ],
    "cardinal_hausdorff.mktd1": [
        ("lem_successor_cardinal_closed",
         '(forall (X:Class)forall (a:Class)((omega <= X) --> ((a in SuccCard(X)) --> ((a u+ {a}) in SuccCard(X)))))'),
        ("lem_function_into_successor_bounded",
         '(forall (X:Class)forall (Y:Class)forall (f:Class)((omega <= X) --> ((Y < SuccCard(X)) --> ((f in Functions(Y,SuccCard(X))) --> exists (d in SuccCard(X))(f in Functions(Y,d))))))'),
        ("thm_functions_into_successor_bounded",
         '(forall (X:Class)forall (Y:Class)((omega <= X) --> (((Y set) /\\ (Y < SuccCard(X))) --> (Functions(Y,SuccCard(X)) <= ClassProduct(Functions(Y,X),SuccCard(X))))))'),
        ("lem_class_injects_into_functions",
         '(forall (Y:Class)forall (A:Class)((Y set) --> ((exists (y:Class)(y in Y)) --> (A <= Functions(Y,A)))))'),
        ("thm_hausdorff_formula",
         '(forall (X:Class)forall (Y:Class)(((omega <= X) /\\ (X set)) --> (((omega <= Y) /\\ (Y set)) --> (|Functions(Y,SuccCard(X))|=|ClassProduct(Functions(Y,X),SuccCard(X))|))))'),
    ],
    "cardinal_infinite_squares.mktd1": [
        ("thm_product_injects_into_ordinal_product",
         '(forall (a:Class)forall (b:Class)(((a in ON) /\\ (b in ON)) --> (ClassProduct(a,b) <= OrdProd(a,b))))'),
        ("thm_omega_closed_under_sum",
         '(forall (m:Class)forall (n:Class)(((m in omega) /\\ (n in omega)) --> (OrdSum(m,n) in omega)))'),
        ("thm_omega_closed_under_product",
         '(forall (m:Class)forall (n:Class)(((m in omega) /\\ (n in omega)) --> (OrdProd(m,n) in omega)))'),
        ("lem_sum_injects_into_product_with_omega",
         '(forall (A:Class)forall (B:Class)((B <= A) --> (ClassSum(A,B) <= ClassProduct(A,omega))))'),
        ("lem_sum_from_square",
         '(forall (A:Class)forall (B:Class)((omega <= A) --> ((ClassProduct(A,A) <= A) --> ((B <= A) --> (ClassSum(A,B) <= A)))))'),
        ("lem_singleton_injects",
         '(forall (A:Class)forall (a:Class)forall (b in A)({a} <= A))'),
        ("lem_ordinal_union_member",
         '(forall (a:Class)forall (x:Class)forall (y:Class)((a in ON) --> ((x in a) --> ((y in a) --> ((x u+ y) in a)))))'),
        ("lem_ordinal_in_successor",
         '(forall (a:Class)forall (b:Class)(((a in ON) /\\ (b in ON)) --> ((a c= b) --> (a in (b u+ {b})))))'),
        ("lem_cardinal_not_below_member",
         '(forall (K:Class)forall (x:Class)(isCard(K) --> ((x in K) --> ((x in ON) --> ~(K <= x)))))'),
        ("lem_successor_square_is_smaller",
         '(forall (a:Class)forall (d:Class)(((a in ON) /\\ ((omega c= a) /\\ isCard(a))) --> ((forall (b in a)((omega c= b) --> (ClassProduct(b,b) <= b))) --> ((d in a) --> ~(a <= ClassProduct((d u+ {d}),(d u+ {d})))))))'),
        ("lem_infinite_cardinal_square",
         '(forall (a:Class)(((a in ON) /\\ ((omega c= a) /\\ isCard(a))) --> ((forall (b in a)((omega c= b) --> (ClassProduct(b,b) <= b))) --> (ClassProduct(a,a) <= a))))'),
        ("lem_square_from_cardinality",
         '(forall (A:Class)((ClassProduct(|A|,|A|) <= |A|) --> (ClassProduct(A,A) <= A)))'),
        ("lem_infinite_cardinality_contains_omega",
         '(forall (A:Class)((omega <= A) --> (omega c= |A|)))'),
        ("thm_infinite_ordinal_square",
         '(forall (a in ON)((omega c= a) --> (ClassProduct(a,a) <= a)))'),
        ("lem_infinite_class_has_member",
         '(forall (A:Class)((omega <= A) --> exists (y:Class)(y in A)))'),
        ("thm_infinite_class_square",
         '(forall (A:Class)((omega <= A) --> (|ClassProduct(A,A)|=|A|)))'),
        ("lem_infinite_square_injects",
         '(forall (A:Class)((omega <= A) --> (ClassProduct(A,A) <= A)))'),
        ("thm_infinite_class_product",
         '(forall (A:Class)forall (B:Class)((omega <= A) --> ((B <= A) --> ((exists (y:Class)(y in B)) --> (|ClassProduct(A,B)|=|A|)))))'),
        ("thm_infinite_class_sum",
         '(forall (A:Class)forall (B:Class)((omega <= A) --> ((B <= A) --> (|ClassSum(A,B)|=|A|))))'),
        ("thm_infinite_class_union",
         '(forall (A:Class)forall (B:Class)((omega <= A) --> ((B <= A) --> (|(A u+ B)|=|A|))))'),
        ("lem_infinite_class_has_two_members",
         '(forall (A:Class)((omega <= A) --> exists (p:Class)exists (q:Class)(((p in A) /\\ (q in A)) /\\ (p != q))))'),
        ("lem_successor_injects",
         '(forall (X:Class)forall (a:Class)((omega <= X) --> ((a <= X) --> ((a u+ {a}) <= X))))'),
        ("thm_infinite_cardinal_successor_closed",
         '(forall (K:Class)forall (a:Class)((K in ON) --> (isCard(K) --> ((omega c= K) --> ((a in K) --> ((a u+ {a}) in K))))))'),
    ],
    "cardinal_power_laws.mktd1": [
        ("lem_value_of_functions",
         '(forall (X:Class)forall (A:Class)forall (f:Class)forall (x:Class)((f in Functions(X,A)) --> ((x in X) --> (f(x) in A))))'),
        ("thm_functions_monotone_values",
         '(forall (X:Class)forall (A:Class)forall (B:Class)((X set) --> ((A <= B) --> (Functions(X,A) <= Functions(X,B)))))'),
        ("lem_surjection_from_injection",
         '(forall (X:Class)forall (Y:Class)((X <= Y) --> ((exists (x:Class)(x in X)) --> exists (h:Class)((h class-function) /\\ ((forall (y in Y)(h(y) in X)) /\\ forall (x in X)exists (y in Y)(h(y)=x))))))'),
        ("thm_functions_monotone_domain",
         '(forall (X:Class)forall (Y:Class)forall (A:Class)((Y set) --> ((X <= Y) --> ((exists (y:Class)(y in A)) --> (Functions(X,A) <= Functions(Y,A))))))'),
        ("thm_functions_size_cong",
         '(forall (X:Class)forall (Y:Class)forall (A:Class)forall (B:Class)(((X set) /\\ (Y set)) --> (((|X|=|Y|) /\\ (|A|=|B|)) --> ((exists (y:Class)(y in A)) --> (|Functions(X,A)|=|Functions(Y,B)|)))))'),
        ("thm_functions_into_product",
         '(forall (X:Class)forall (A:Class)forall (B:Class)((X set) --> (|Functions(X,ClassProduct(A,B))|=|ClassProduct(Functions(X,A),Functions(X,B))|)))'),
        ("thm_functions_on_product",
         '(forall (X:Class)forall (Y:Class)forall (A:Class)(((X set) /\\ (Y set)) --> (|Functions(ClassProduct(X,Y),A)|=|Functions(Y,Functions(X,A))|)))'),
        ("thm_functions_on_sum",
         '(forall (X:Class)forall (Y:Class)forall (A:Class)(((X set) /\\ (Y set)) --> (|Functions(ClassSum(X,Y),A)|=|ClassProduct(Functions(X,A),Functions(Y,A))|)))'),
        ("thm_two_valued_functions",
         '(forall (X:Class)forall (p:Class)forall (q:Class)((X set) --> ((((p set) /\\ (q set)) /\\ (p != q)) --> (|Functions(X,{p,q})|=|Power(X)|))))'),
    ],
    "cardinal_powers.mktd1": [
        ("thm_power_class_injects_into_functions",
         '(forall (X:Class)forall (A:Class)forall (p:Class)forall (q:Class)((X set) --> ((((p in A) /\\ (q in A)) /\\ (p != q)) --> (Power(X) <= Functions(X,A)))))'),
        ("thm_functions_inject_into_power_of_square",
         '(forall (X:Class)forall (A:Class)((X set) --> ((A <= Power(X)) --> (Functions(X,A) <= Power(ClassProduct(X,X))))))'),
        ("thm_infinite_functions_cardinality",
         '(forall (X:Class)forall (A:Class)forall (p:Class)forall (q:Class)(((omega <= X) /\\ (X set)) --> ((((p in A) /\\ (q in A)) /\\ (p != q)) --> ((A <= Power(X)) --> (|Functions(X,A)|=|Power(X)|)))))'),
    ],
    "function_classes.mktd1": [
        ("lem_member_of_functions",
         '(forall (X:Class)forall (A:Class)forall (f in Functions(X,A))((f function) /\\ ((Dom(f)=X) /\\ forall (x in X)(f(x) in A))))'),
        ("lem_functions_intro",
         '(forall (X:Class)forall (A:Class)forall (f:Class)((f function) --> ((Dom(f)=X) --> ((forall (x in X)(f(x) in A)) --> (f in Functions(X,A))))))'),
        ("thm_functions_agreeing_sub",
         '(forall (X:Class)forall (f:Class)forall (g:Class)((((f class-function) /\\ (g class-function)) /\\ ((Dom(f)=X) /\\ (Dom(g)=X))) --> ((forall (x in X)(f(x)=g(x))) --> (f c= g))))'),
        ("thm_functions_extensional",
         '(forall (X:Class)forall (A:Class)forall (f:Class)forall (g:Class)(((f in Functions(X,A)) /\\ (g in Functions(X,A))) --> ((forall (x in X)(f(x)=g(x))) --> (f=g))))'),
        ("lem_functions_set",
         '(forall (X:Class)forall (A:Class)((X set) --> ((A set) --> (Functions(X,A) set))))'),
    ],
    "koenig_inequality.mktd1": [
        ("thm_koenig",
         '(forall (F:Class)forall (G:Class)(((Dom(F) set) /\\ (Dom(G)=Dom(F))) --> ((forall (x in Dom(F))(F(x) < G(x))) --> (Sigma(F) < Pi(G)))))'),
        ("thm_koenig_cofinality",
         '(forall (S:Class)forall (A:Class)(((S set) /\\ (A c= UnionS)) --> ((forall (x in S)(x < A)) --> (A < Functions(S,A)))))'),
    ],
    "choice_along_ordinals.mktd1": [
        ("lem_equal_values_equal_images",
         '(forall (F:Class)forall (H:Class)forall (A:Class)((forall (x in A)(F(x)=H(x))) --> (F[A]=H[A])))'),
    ],
    "exhaustion_by_rank.mktd1": [
        ("lem_least_rank_member",
         '(forall (W:Class)forall (R:Class)((forall (x in W)(R(x) in ON)) --> ((exists (x:Class)(x in W)) --> exists (x in W)forall (y in W)(R(x) c= R(y)))))'),
        ("lem_image_injects",
         '(forall (F:Class)forall (A:Class)(F[A] <= A))'),
        ("thm_exhaustion_by_rank",
         '(forall (K:Class)forall (W:Class)forall (R:Class)((K in ON) --> ((forall (w in W)(R(w) in ON)) --> ((forall (w in W)~(K <= {v|(v in W) /\\ (R(v) c= R(w))})) --> (W <= K)))))'),
    ],
    "injections.mktd1": [
        ("lem_card_less_eq_from_injection",
         '(forall (G:Class)forall (A:Class)forall (B:Class)((G class-function) --> ((Dom(G)=A) --> ((G[A] c= B) --> ((G injective) --> (A <= B))))))'),
        ("lem_injection_values",
         '(forall (A:Class)forall (B:Class)((A <= B) --> exists (f:Class)((f class-function) /\\ ((A c= Dom(f)) /\\ ((forall (x in A)(f(x) in B)) /\\ forall (x:Class)forall (y:Class)((x in A) --> ((y in A) --> ((f(x)=f(y)) --> (x=y)))))))))'),
    ],
    "cardinal_cantor.mktd1": [
        ("thm_cantor_no_injection",
         '(forall (X:Class)((X set) --> ~(Power(X) <= X)))'),
        ("thm_cantor",
         '(forall (X:Class)((X < Power(X)) <--> (X set)))'),
        ("thm_class_injects_into_power_class",
         '(forall (X:Class)(X <= Power(X)))'),
        ("thm_proper_classes_same_cardinality",
         '(forall (X:Class)forall (Y:Class)((X proper) --> ((Y proper) --> (|X|=|Y|))))'),
        ("thm_proper_power_class_same_cardinality",
         '(forall (X:Class)((X proper) --> (|Power(X)|=|X|)))'),
        ("thm_no_largest_set_size",
         '(forall (X:Class)((X set) --> exists (Y:Class)((Y set) /\\ (X < Y))))'),
        ("thm_set_cardinals_proper",
         '({k|(k in ON) /\\ isCard(k)} proper)'),
        ("thm_power_class_monotone",
         '(forall (X:Class)forall (Y:Class)((X <= Y) --> (Power(X) <= Power(Y))))'),
        ("thm_power_class_cardinality_cong",
         '(forall (X:Class)forall (Y:Class)((|X|=|Y|) --> (|Power(X)|=|Power(Y)|)))'),
    ],
    "cardinal_products.mktd1": [
        ("thm_pair_in_class_product",
         '(forall (A:Class)forall (B:Class)forall (u:Class)forall (v:Class)(((u,v) in ClassProduct(A,B)) <--> ((u in A) /\\ (v in B))))'),
        ("lem_pair_in_class_product",
         '(forall (A:Class)forall (B:Class)forall (a:Class)forall (b:Class)((a in A) --> ((b in B) --> ((a,b) in ClassProduct(A,B)))))'),
        ("lem_class_product_projections",
         '(forall (A:Class)forall (B:Class)forall (z in ClassProduct(A,B))((pr1(z) in A) /\\ ((pr2(z) in B) /\\ (z=(pr1(z),pr2(z))))))'),
        ("lem_class_product_member_eq",
         '(forall (A:Class)forall (B:Class)forall (C:Class)forall (D:Class)forall (u:Class)forall (v:Class)((u in ClassProduct(A,B)) --> ((v in ClassProduct(C,D)) --> ((pr1(u)=pr1(v)) --> ((pr2(u)=pr2(v)) --> (u=v))))))'),
        ("thm_class_product_monotone",
         '(forall (A:Class)forall (B:Class)forall (C:Class)forall (D:Class)((A <= C) --> ((B <= D) --> (ClassProduct(A,B) <= ClassProduct(C,D)))))'),
        ("thm_class_product_cardinality_cong",
         '(forall (A:Class)forall (B:Class)forall (C:Class)forall (D:Class)((|A|=|C|) --> ((|B|=|D|) --> (|ClassProduct(A,B)|=|ClassProduct(C,D)|))))'),
        ("lem_class_product_swap",
         '(forall (A:Class)forall (B:Class)(ClassProduct(A,B) <= ClassProduct(B,A)))'),
        ("thm_class_product_commutative",
         '(forall (A:Class)forall (B:Class)(|ClassProduct(A,B)|=|ClassProduct(B,A)|))'),
        ("lem_class_product_associate",
         '(forall (A:Class)forall (B:Class)forall (C:Class)(ClassProduct(ClassProduct(A,B),C) <= ClassProduct(A,ClassProduct(B,C))))'),
        ("thm_class_product_associative",
         '(forall (A:Class)forall (B:Class)forall (C:Class)(|ClassProduct(ClassProduct(A,B),C)|=|ClassProduct(A,ClassProduct(B,C))|))'),
        ("lem_class_injects_into_product_at",
         '(forall (A:Class)forall (B:Class)forall (b in B)(A <= ClassProduct(A,B)))'),
        ("thm_class_injects_into_product",
         '(forall (A:Class)forall (B:Class)((exists (b:Class)(b in B)) --> (A <= ClassProduct(A,B))))'),
        ("thm_product_with_singleton_tag",
         '(forall (A:Class)forall (a:Class)forall (x in ClassProduct(A,{a}))(pr2(x)=a))'),
        ("thm_class_product_singleton",
         '(forall (A:Class)forall (b:Class)((b set) --> (|ClassProduct(A,{b})|=|A|)))'),
        ("thm_class_product_empty",
         '(forall (A:Class)(ClassProduct(A,EmptySet)=EmptySet))'),
        ("thm_class_product_set",
         '(forall (A:Class)forall (B:Class)((A set) --> ((B set) --> (ClassProduct(A,B) set))))'),
        ("thm_class_product_proper",
         '(forall (A:Class)forall (B:Class)((A proper) --> ((exists (b:Class)(b in B)) --> (ClassProduct(A,B) proper))))'),
    ],
    "cardinal_sums.mktd1": [
        ("lem_union_into_disjoint_parts",
         '(forall (P:Class)forall (Q:Class)forall (U:Class)forall (W:Class)forall (C:Class)((P <= U) --> ((Q <= W) --> ((U c= C) --> ((W c= C) --> ((forall (x:Class)~((x in U) /\\ (x in W))) --> ((P u+ Q) <= C)))))))'),
        ("lem_sum_tags_differ",
         '(set0 != set1)'),
        ("lem_tagged_copies",
         '(forall (K:Class)(((K <= ClassProduct(K,{set0})) /\\ (ClassProduct(K,{set0}) <= K)) /\\ ((K <= ClassProduct(K,{set1})) /\\ (ClassProduct(K,{set1}) <= K))))'),
        ("lem_tagged_parts_disjoint",
         '(forall (A:Class)forall (B:Class)forall (x:Class)~((x in ClassProduct(A,{set0})) /\\ (x in ClassProduct(B,{set1}))))'),
        ("lem_class_sum_members",
         '(forall (A:Class)forall (B:Class)forall (z:Class)((z in ClassSum(A,B)) <--> ((z in ClassProduct(A,{set0})) \\/ (z in ClassProduct(B,{set1})))))'),
        ("lem_class_sum_parts",
         '(forall (A:Class)forall (B:Class)((ClassProduct(A,{set0}) c= ClassSum(A,B)) /\\ (ClassProduct(B,{set1}) c= ClassSum(A,B))))'),
        ("lem_tagged_in",
         '(forall (K:Class)forall (t:Class)forall (x in K)((t set) --> ((x,t) in ClassProduct(K,{t}))))'),
        ("thm_class_sum_left_member",
         '(forall (A:Class)forall (B:Class)forall (x in A)((x,set0) in ClassSum(A,B)))'),
        ("thm_class_sum_right_member",
         '(forall (A:Class)forall (B:Class)forall (x in B)((x,set1) in ClassSum(A,B)))'),
        ("lem_class_sum_into_disjoint_parts",
         '(forall (A:Class)forall (B:Class)forall (U:Class)forall (W:Class)forall (C:Class)((A <= U) --> ((B <= W) --> ((U c= C) --> ((W c= C) --> ((forall (x:Class)~((x in U) /\\ (x in W))) --> (ClassSum(A,B) <= C)))))))'),
        ("thm_union_injects_into_sum",
         '(forall (A:Class)forall (B:Class)((A u+ B) <= ClassSum(A,B)))'),
        ("thm_class_injects_into_sum",
         '(forall (A:Class)forall (B:Class)(A <= ClassSum(A,B)))'),
        ("thm_class_sum_monotone",
         '(forall (A:Class)forall (B:Class)forall (C:Class)forall (D:Class)((A <= C) --> ((B <= D) --> (ClassSum(A,B) <= ClassSum(C,D)))))'),
        ("thm_class_sum_cardinality_cong",
         '(forall (A:Class)forall (B:Class)forall (C:Class)forall (D:Class)((|A|=|C|) --> ((|B|=|D|) --> (|ClassSum(A,B)|=|ClassSum(C,D)|))))'),
        ("lem_disjoint_symmetric",
         '(forall (U:Class)forall (W:Class)((forall (x:Class)~((x in U) /\\ (x in W))) --> forall (x:Class)~((x in W) /\\ (x in U))))'),
        ("lem_class_sum_swap",
         '(forall (A:Class)forall (B:Class)(ClassSum(A,B) <= ClassSum(B,A)))'),
        ("thm_class_sum_commutative",
         '(forall (A:Class)forall (B:Class)(|ClassSum(A,B)|=|ClassSum(B,A)|))'),
        ("thm_class_sum_empty",
         '(forall (A:Class)(|ClassSum(A,EmptySet)|=|A|))'),
        ("lem_products_disjoint",
         '(forall (A:Class)forall (P:Class)forall (Q:Class)((forall (x:Class)~((x in P) /\\ (x in Q))) --> forall (x:Class)~((x in ClassProduct(A,P)) /\\ (x in ClassProduct(A,Q)))))'),
        ("lem_class_product_right_subclass",
         '(forall (A:Class)forall (P:Class)forall (Q:Class)((P c= Q) --> (ClassProduct(A,P) c= ClassProduct(A,Q))))'),
        ("lem_class_product_sum_join",
         '(forall (A:Class)forall (B:Class)forall (C:Class)(ClassSum(ClassProduct(A,B),ClassProduct(A,C)) <= ClassProduct(A,ClassSum(B,C))))'),
        ("lem_class_product_sum_split",
         '(forall (A:Class)forall (B:Class)forall (C:Class)(ClassProduct(A,ClassSum(B,C)) <= ClassSum(ClassProduct(A,B),ClassProduct(A,C))))'),
        ("thm_class_product_distributive",
         '(forall (A:Class)forall (B:Class)forall (C:Class)(|ClassProduct(A,ClassSum(B,C))|=|ClassSum(ClassProduct(A,B),ClassProduct(A,C))|))'),
        ("lem_class_sum_associate",
         '(forall (A:Class)forall (B:Class)forall (C:Class)(ClassSum(ClassSum(A,B),C) <= ClassSum(A,ClassSum(B,C))))'),
        ("thm_class_sum_associative",
         '(forall (A:Class)forall (B:Class)forall (C:Class)(|ClassSum(ClassSum(A,B),C)|=|ClassSum(A,ClassSum(B,C))|))'),
        ("thm_class_sum_set",
         '(forall (A:Class)forall (B:Class)((A set) --> ((B set) --> (ClassSum(A,B) set))))'),
    ],
    "cardinality_of_sets.mktd1": [
        ("lem_cardinality_without_bound",
         '(forall (X:Class)((~(exists (a:Class)(a in {a|(a in ON) /\\ (X <= a)}))) --> (|X|=ON)))'),
        ("lem_proper_class_without_bound",
         '(forall (X:Class)((X proper) --> (|X|=ON)))'),
        ("lem_class_of_cardinality_ordinals_is_proper",
         '(forall (X:Class)((|X|=ON) --> (X proper)))'),
        ("thm_proper_class_iff_cardinality_ordinals",
         '(forall (X:Class)((X proper) <--> (|X|=ON)))'),
        ("lem_set_injects_into_ordinal_cardinal",
         '(forall (X:Class)((X set) --> ((|X| in ON) /\\ (X <= |X|))))'),
    ],
    "class_injection_bounds.mktd1": [
        ("thm_subclass_implies_card_less_eq",
         '(forall (X:Class)forall (D:Class)((X c= D) --> (X <= D)))'),
        ("thm_card_less_eq_transitive",
         '(forall (X:Class)forall (D:Class)forall (a:Class)((X <= D) --> ((D <= a) --> (X <= a))))'),
        ("lem_card_less_eq_reflexive",
         '(forall (X:Class)(X <= X))'),
        ("lem_injection_implies_cardinality_inclusion",
         '(forall (X:Class)forall (D:Class)((X <= D) --> (|X| c= |D|)))'),
        ("lem_card_le_implies_cardinal_le",
         '(forall (X:Class)forall (D:Class)((X <= D) --> (|X| <= |D|)))'),
        ("lem_strict_cardinal_comparison_implies_class_comparison",
         '(forall (X:Class)forall (D:Class)((|X| < |D|) --> (X < D)))'),
        ("thm_set_from_injection_into_set",
         '(forall (X:Class)forall (D:Class)((X <= D) --> ((D set) --> (X set))))'),
    ],
    "alephs.mktd1": [
        ("lem_successor_cardinal_map_value",
         '(forall (x in ON)({p|exists (x in ON)(p=(x,SuccCard(x)))}(x)=SuccCard(x)))'),
        ("lem_iterated_successor_cardinals",
         '(isAlephSequence(OrdIteration({p|exists (x in ON)(p=(x,SuccCard(x)))},omega)) /\\ forall (b in ON)(OrdIteration({p|exists (x in ON)(p=(x,SuccCard(x)))},omega)(b) in ON))'),
        ("thm_aleph_sequence_exists",
         '(exists (F:Class)isAlephSequence(F))'),
        ("lem_aleph_member",
         '(forall (F:Class)forall (b:Class)forall (z:Class)(isAlephSequence(F) --> ((b in ON) --> ((z in F(b)) <--> ((z in omega) \\/ exists (c in b)(z in SuccCard(F(c))))))))'),
        ("lem_aleph_contains_omega",
         '(forall (F:Class)forall (b:Class)(isAlephSequence(F) --> ((b in ON) --> (omega c= F(b)))))'),
        ("lem_aleph_contains_step",
         '(forall (F:Class)forall (b:Class)forall (d:Class)(isAlephSequence(F) --> ((b in ON) --> ((d in b) --> (SuccCard(F(d)) c= F(b))))))'),
        ("lem_aleph_in_on",
         '(forall (F:Class)forall (b:Class)(isAlephSequence(F) --> ((b in ON) --> (F(b) in ON))))'),
        ("thm_aleph_strictly_increasing",
         '(forall (F:Class)forall (b:Class)forall (c:Class)(isAlephSequence(F) --> ((b in ON) --> ((c in b) --> (F(c) in F(b))))))'),
        ("thm_aleph_is_cardinal",
         '(forall (F:Class)forall (b:Class)(isAlephSequence(F) --> ((b in ON) --> (((F(b) in ON) /\\ isCard(F(b))) /\\ (omega c= F(b))))))'),
        ("lem_ordinal_sub_aleph",
         '(forall (F:Class)forall (a:Class)(isAlephSequence(F) --> ((a in ON) --> (a c= F(a)))))'),
        ("thm_infinite_cardinal_is_aleph",
         '(forall (F:Class)forall (K:Class)(isAlephSequence(F) --> ((((K in ON) /\\ isCard(K)) /\\ (omega c= K)) --> exists (b in ON)(K=F(b)))))'),
    ],
    "ordinal_limits.mktd1": [
        ("lem_equal_to_union",
         '(forall (K:Class)forall (T:Class)((forall (y in K)(y c= T)) --> ((forall (z in T)exists (y in K)(z in y)) --> (T=UnionK))))'),
        ("lem_limit_of_values",
         '(forall (K:Class)forall (T in ON)((T=UnionK) --> ((forall (z:Class)forall (y:Class)((z in T) --> ((y in K) --> (y in T)))) --> isLimitOrd(T))))'),
        ("lem_successor_in_limit",
         '(forall (b:Class)forall (c:Class)(((b in ON) /\\ isLimitOrd(b)) --> ((c in b) --> (((c in ON) /\\ ((c u+ {c}) in ON)) /\\ (((c u+ {c}) in b) /\\ (c in (c u+ {c})))))))'),
        ("thm_ordinal_sum_limit",
         '(forall (a:Class)forall (b:Class)(((a in ON) /\\ (b in ON)) --> (isLimitOrd(b) --> ((EmptySet in b) --> (OrdSum(a,b)=Union{y|exists (c in b)(y=OrdSum(a,c))})))))'),
        ("thm_ordinal_sum_is_limit",
         '(forall (a:Class)forall (b:Class)(((a in ON) /\\ (b in ON)) --> (isLimitOrd(b) --> ((EmptySet in b) --> isLimitOrd(OrdSum(a,b))))))'),
        ("thm_ordinal_product_limit",
         '(forall (a:Class)forall (b:Class)(((a in ON) /\\ (b in ON)) --> (isLimitOrd(b) --> (OrdProd(a,b)=Union{y|exists (c in b)(y=OrdProd(a,c))}))))'),
        ("thm_ordinal_product_is_limit",
         '(forall (a:Class)forall (b:Class)(((a in ON) /\\ (b in ON)) --> (isLimitOrd(b) --> isLimitOrd(OrdProd(a,b)))))'),
        ("thm_ordinal_power_limit",
         '(forall (a:Class)forall (b:Class)(((a in ON) /\\ (b in ON)) --> (isLimitOrd(b) --> ((EmptySet in b) --> (OrdPow(a,b)=Union{y|exists (c in b)(y=OrdPow(a,c))})))))'),
        ("thm_ordinal_power_is_limit",
         '(forall (a:Class)forall (b:Class)(((a in ON) /\\ (b in ON)) --> (isLimitOrd(b) --> ((EmptySet in b) --> (((EmptySet u+ {EmptySet}) in a) --> isLimitOrd(OrdPow(a,b)))))))'),
    ],
    "ordinal_order.mktd1": [
        ("lem_zero_ordinal",
         '(EmptySet in ON)'),
        ("lem_ordinal_successor",
         '(forall (a in ON)((a u+ {a}) in ON))'),
        ("lem_not_in_subclass",
         '(forall (a:Class)forall (b in a)~(a c= b))'),
        ("thm_ordinal_subclass_cases",
         '(forall (a:Class)forall (b:Class)(((a in ON) /\\ (b in ON)) --> ((a c= b) --> ((a in b) \\/ (a=b)))))'),
        ("thm_ordinal_subclass_of_member",
         '(forall (a:Class)forall (b:Class)forall (c:Class)((((a in ON) /\\ (b in ON)) /\\ (c in ON)) --> ((a c= b) --> ((b in c) --> (a in c)))))'),
        ("thm_ordinal_successor_subclass",
         '(forall (b:Class)forall (c:Class)(((b in ON) /\\ (c in ON)) --> ((b in c) --> ((b u+ {b}) c= c))))'),
        ("lem_equal_if_not_less",
         '(forall (a:Class)forall (b:Class)(((a in ON) /\\ (b in ON)) --> ((a notin b) --> ((b notin a) --> (a=b)))))'),
        ("thm_ordinal_successor_injective",
         '(forall (A:Class)forall (B:Class)(((A in ON) /\\ (B in ON)) --> (((A u+ {A})=(B u+ {B})) --> (A=B))))'),
        ("lem_ordinal_with_member_contains_zero",
         '(forall (a:Class)forall (x:Class)((a in ON) --> ((x in a) --> (EmptySet in a))))'),
        ("lem_ordinal_below",
         '(forall (b:Class)forall (c:Class)((b in ON) --> ((c in b) --> (c in ON))))'),
        ("lem_ordinal_under_member",
         '(forall (a:Class)forall (b:Class)forall (c:Class)(((a in ON) /\\ (c in ON)) --> ((a c= b) --> ((b in c) --> (a in c)))))'),
    ],
    "ordinal_powers.mktd1": [
        ("lem_ordinal_power_map_value",
         '(forall (a in ON)forall (x in ON)(OrdPowerMap(a)(x)=OrdProd(x,a)))'),
        ("lem_ordinal_power_map_closed",
         '(forall (a in ON)forall (x in ON)(OrdPowerMap(a)(x) in ON))'),
        ("thm_ordinal_power_in_on",
         '(forall (a:Class)forall (b:Class)(((a in ON) /\\ (b in ON)) --> (OrdPow(a,b) in ON)))'),
        ("thm_ordinal_power_one_step",
         '(forall (a:Class)forall (b:Class)(((a in ON) /\\ (b in ON)) --> forall (z:Class)((z in OrdPow(a,b)) <--> ((z in (EmptySet u+ {EmptySet})) \\/ exists (c in b)(z in OrdProd(OrdPow(a,c),a))))))'),
        ("thm_ordinal_power_positive",
         '(forall (a:Class)forall (b:Class)(((a in ON) /\\ (b in ON)) --> (EmptySet in OrdPow(a,b))))'),
        ("lem_ordinal_power_step",
         '(forall (a:Class)forall (b:Class)forall (d:Class)(((a in ON) /\\ (b in ON)) --> ((d in b) --> (OrdProd(OrdPow(a,d),a) c= OrdPow(a,b)))))'),
        ("lem_ordinal_power_least",
         '(forall (a:Class)forall (b:Class)forall (X:Class)(((a in ON) /\\ (b in ON)) --> ((EmptySet in X) --> ((forall (d in b)(OrdProd(OrdPow(a,d),a) c= X)) --> (OrdPow(a,b) c= X)))))'),
        ("lem_ordinal_power_contains_one",
         '(forall (a:Class)forall (b:Class)(((a in ON) /\\ (b in ON)) --> ((EmptySet u+ {EmptySet}) c= OrdPow(a,b))))'),
        ("thm_ordinal_power_zero",
         '(forall (a in ON)(OrdPow(a,EmptySet)=(EmptySet u+ {EmptySet})))'),
        ("thm_ordinal_power_successor",
         '(forall (a:Class)forall (b:Class)(((a in ON) /\\ (b in ON)) --> ((EmptySet in a) --> (OrdPow(a,(b u+ {b}))=OrdProd(OrdPow(a,b),a)))))'),
        ("thm_ordinal_power_one",
         '(forall (a in ON)((EmptySet in a) --> (OrdPow(a,(EmptySet u+ {EmptySet}))=a)))'),
        ("thm_ordinal_one_power",
         '(forall (b in ON)(OrdPow((EmptySet u+ {EmptySet}),b)=(EmptySet u+ {EmptySet})))'),
        ("thm_ordinal_power_right_weakly_monotone",
         '(forall (a:Class)forall (b:Class)forall (c:Class)((((a in ON) /\\ (b in ON)) /\\ (c in ON)) --> ((b c= c) --> (OrdPow(a,b) c= OrdPow(a,c)))))'),
        ("lem_ordinal_power_less",
         '(forall (a:Class)forall (b:Class)forall (c:Class)(((a in ON) /\\ (b in ON)) --> (((EmptySet u+ {EmptySet}) in a) --> ((c in b) --> (OrdPow(a,c) in OrdPow(a,b))))))'),
        ("thm_ordinal_power_right_monotone",
         '(forall (a:Class)forall (b:Class)forall (c:Class)((((a in ON) /\\ (b in ON)) /\\ (c in ON)) --> (((EmptySet u+ {EmptySet}) in a) --> ((b in c) --> (OrdPow(a,b) in OrdPow(a,c))))))'),
        ("thm_ordinal_power_left_cancellation",
         '(forall (a:Class)forall (b:Class)forall (c:Class)((((a in ON) /\\ (b in ON)) /\\ (c in ON)) --> (((EmptySet u+ {EmptySet}) in a) --> ((OrdPow(a,b)=OrdPow(a,c)) --> (b=c)))))'),
        ("thm_ordinal_power_left_monotone",
         '(forall (a:Class)forall (b:Class)forall (c:Class)((((a in ON) /\\ (b in ON)) /\\ (c in ON)) --> ((a c= b) --> (OrdPow(a,c) c= OrdPow(b,c)))))'),
        ("thm_ordinal_power_contains_exponent",
         '(forall (a:Class)forall (b:Class)(((a in ON) /\\ (b in ON)) --> (((EmptySet u+ {EmptySet}) in a) --> (b c= OrdPow(a,b)))))'),
        ("thm_ordinal_power_of_sum",
         '(forall (a:Class)forall (b:Class)forall (c:Class)((((a in ON) /\\ (b in ON)) /\\ (c in ON)) --> (OrdPow(a,OrdSum(b,c))=OrdProd(OrdPow(a,b),OrdPow(a,c)))))'),
        ("thm_ordinal_power_of_product",
         '(forall (a:Class)forall (b:Class)forall (c:Class)((((a in ON) /\\ (b in ON)) /\\ (c in ON)) --> (OrdPow(a,OrdProd(b,c))=OrdPow(OrdPow(a,b),c))))'),
    ],
    "ordinal_products.mktd1": [
        ("lem_ordinal_product_map_value",
         '(forall (a in ON)forall (x in ON)(OrdProductMap(a)(x)=OrdSum(x,a)))'),
        ("lem_ordinal_product_map_closed",
         '(forall (a in ON)forall (x in ON)(OrdProductMap(a)(x) in ON))'),
        ("thm_ordinal_product_in_on",
         '(forall (a:Class)forall (b:Class)(((a in ON) /\\ (b in ON)) --> (OrdProd(a,b) in ON)))'),
        ("thm_ordinal_product_one_step",
         '(forall (a:Class)forall (b:Class)(((a in ON) /\\ (b in ON)) --> forall (z:Class)((z in OrdProd(a,b)) <--> ((z in EmptySet) \\/ exists (c in b)(z in OrdSum(OrdProd(a,c),a))))))'),
        ("thm_ordinal_product_members",
         '(forall (a:Class)forall (b:Class)(((a in ON) /\\ (b in ON)) --> forall (z:Class)((z in OrdProd(a,b)) <--> (exists (c in b)exists (r in a)(z=OrdSum(OrdProd(a,c),r))))))'),
        ("lem_ordinal_product_place",
         '(forall (a:Class)forall (b:Class)forall (u:Class)forall (v:Class)(((a in ON) /\\ (b in ON)) --> ((u in b) --> ((v in a) --> (OrdSum(OrdProd(a,u),v) in OrdProd(a,b))))))'),
        ("thm_ordinal_product_member",
         '(forall (a:Class)forall (b:Class)forall (c:Class)forall (d:Class)(((((a in ON) /\\ (b in ON)) /\\ (c in ON)) /\\ (d in ON)) --> ((c in b) --> ((d in a) --> (OrdSum(OrdProd(a,c),d) in OrdProd(a,b))))))'),
        ("lem_ordinal_product_least",
         '(forall (a:Class)forall (b:Class)forall (X:Class)(((a in ON) /\\ (b in ON)) --> ((forall (d in b)forall (r in a)(OrdSum(OrdProd(a,d),r) in X)) --> (OrdProd(a,b) c= X))))'),
        ("thm_ordinal_product_zero",
         '(forall (a in ON)(OrdProd(a,EmptySet)=EmptySet))'),
        ("thm_ordinal_zero_product",
         '(forall (a in ON)(OrdProd(EmptySet,a)=EmptySet))'),
        ("thm_ordinal_product_right_weakly_monotone",
         '(forall (a:Class)forall (b:Class)forall (c:Class)((((a in ON) /\\ (b in ON)) /\\ (c in ON)) --> ((b c= c) --> (OrdProd(a,b) c= OrdProd(a,c)))))'),
        ("thm_ordinal_product_successor",
         '(forall (a:Class)forall (b:Class)(((a in ON) /\\ (b in ON)) --> (OrdProd(a,(b u+ {b}))=OrdSum(OrdProd(a,b),a))))'),
        ("thm_ordinal_product_one",
         '(forall (a in ON)(OrdProd(a,(EmptySet u+ {EmptySet}))=a))'),
        ("lem_ordinal_product_start",
         '(forall (a:Class)forall (b:Class)forall (c:Class)(((a in ON) /\\ (b in ON)) --> ((EmptySet in a) --> ((c in b) --> (OrdProd(a,c) in OrdProd(a,b))))))'),
        ("thm_ordinal_product_right_monotone",
         '(forall (a:Class)forall (b:Class)forall (c:Class)((((a in ON) /\\ (b in ON)) /\\ (c in ON)) --> ((EmptySet in a) --> ((b in c) --> (OrdProd(a,b) in OrdProd(a,c))))))'),
        ("lem_one_ordinal",
         '((EmptySet u+ {EmptySet}) in ON)'),
        ("lem_zero_in_one",
         '(EmptySet in (EmptySet u+ {EmptySet}))'),
        ("lem_member_of_one",
         '(forall (x in (EmptySet u+ {EmptySet}))(x=EmptySet))'),
        ("thm_ordinal_one_product",
         '(forall (b in ON)(OrdProd((EmptySet u+ {EmptySet}),b)=b))'),
        ("thm_ordinal_product_left_cancellation",
         '(forall (a:Class)forall (b:Class)forall (c:Class)((((a in ON) /\\ (b in ON)) /\\ (c in ON)) --> ((EmptySet in a) --> ((OrdProd(a,b)=OrdProd(a,c)) --> (b=c)))))'),
        ("thm_ordinal_product_left_monotone",
         '(forall (a:Class)forall (b:Class)forall (c:Class)((((a in ON) /\\ (b in ON)) /\\ (c in ON)) --> ((a c= b) --> (OrdProd(a,c) c= OrdProd(b,c)))))'),
        ("thm_ordinal_product_contains_right",
         '(forall (a:Class)forall (b:Class)(((a in ON) /\\ (b in ON)) --> ((EmptySet in a) --> (b c= OrdProd(a,b)))))'),
        ("thm_ordinal_product_distributive",
         '(forall (a:Class)forall (b:Class)forall (c:Class)((((a in ON) /\\ (b in ON)) /\\ (c in ON)) --> (OrdProd(a,OrdSum(b,c))=OrdSum(OrdProd(a,b),OrdProd(a,c)))))'),
        ("lem_ordinal_product_split",
         '(forall (a:Class)forall (b:Class)forall (z:Class)(((a in ON) /\\ (b in ON)) --> ((z in OrdProd(a,b)) --> exists (u in b)exists (v in a)(z=OrdSum(OrdProd(a,u),v)))))'),
        ("thm_ordinal_product_associative",
         '(forall (a:Class)forall (b:Class)forall (c:Class)((((a in ON) /\\ (b in ON)) /\\ (c in ON)) --> (OrdProd(OrdProd(a,b),c)=OrdProd(a,OrdProd(b,c)))))'),
        ("thm_ordinal_division",
         '(forall (a:Class)forall (b:Class)(((a in ON) /\\ (b in ON)) --> ((EmptySet in a) --> exists (q in ON)exists (r in a)(b=OrdSum(OrdProd(a,q),r)))))'),
        ("lem_ordinal_quotients_equal_order",
         '(forall (a:Class)forall (b:Class)forall (c:Class)forall (r:Class)forall (s:Class)(((a in ON) /\\ (c in ON)) --> (((r in a) /\\ (s in a)) --> ((OrdSum(OrdProd(a,b),r)=OrdSum(OrdProd(a,c),s)) --> (b notin c)))))'),
        ("thm_ordinal_division_unique",
         '(forall (a:Class)forall (b:Class)forall (c:Class)((((a in ON) /\\ (b in ON)) /\\ (c in ON)) --> forall (r:Class)forall (s:Class)((((r in a) /\\ (s in a)) /\\ (OrdSum(OrdProd(a,b),r)=OrdSum(OrdProd(a,c),s))) --> ((b=c) /\\ (r=s)))))'),
        ("thm_ordinal_product_positive",
         '(forall (a:Class)forall (b:Class)(((a in ON) /\\ (b in ON)) --> ((EmptySet in a) --> ((EmptySet in b) --> (EmptySet in OrdProd(a,b))))))'),
        ("thm_ordinal_product_contains_left",
         '(forall (a:Class)forall (b:Class)(((a in ON) /\\ (b in ON)) --> ((EmptySet in b) --> (a c= OrdProd(a,b)))))'),
    ],
    "ordinal_sums.mktd1": [
        ("lem_ordinal_successor_map_value",
         '(forall (x in ON)(OrdSuccessorMap(x)=(x u+ {x})))'),
        ("lem_ordinal_successor_map_closed",
         '(forall (x in ON)(OrdSuccessorMap(x) in ON))'),
        ("thm_ordinal_sum_in_on",
         '(forall (a:Class)forall (b:Class)(((a in ON) /\\ (b in ON)) --> (OrdSum(a,b) in ON)))'),
        ("lem_ordinal_sum_one_step",
         '(forall (a:Class)forall (b:Class)(((a in ON) /\\ (b in ON)) --> forall (z:Class)((z in OrdSum(a,b)) <--> ((z in a) \\/ exists (c in b)(z in (OrdSum(a,c) u+ {OrdSum(a,c)}))))))'),
        ("thm_ordinal_sum_members",
         '(forall (a:Class)forall (b:Class)(((a in ON) /\\ (b in ON)) --> forall (z:Class)((z in OrdSum(a,b)) <--> ((z in a) \\/ exists (c in b)(z=OrdSum(a,c))))))'),
        ("thm_ordinal_sum_right_monotone",
         '(forall (a:Class)forall (b:Class)forall (d:Class)((((a in ON) /\\ (b in ON)) /\\ (d in ON)) --> ((b in d) --> (OrdSum(a,b) in OrdSum(a,d)))))'),
        ("lem_ordinal_sum_member_right",
         '(forall (a:Class)forall (b:Class)forall (c:Class)(((a in ON) /\\ (b in ON)) --> ((c in b) --> (OrdSum(a,c) in OrdSum(a,b)))))'),
        ("thm_ordinal_sum_contains_left",
         '(forall (a:Class)forall (b:Class)(((a in ON) /\\ (b in ON)) --> (a c= OrdSum(a,b))))'),
        ("lem_ordinal_sum_least",
         '(forall (a:Class)forall (b:Class)forall (X:Class)(((a in ON) /\\ (b in ON)) --> ((a c= X) --> ((forall (d in b)(OrdSum(a,d) in X)) --> (OrdSum(a,b) c= X)))))'),
        ("thm_ordinal_sum_zero",
         '(forall (a in ON)(OrdSum(a,EmptySet)=a))'),
        ("thm_ordinal_sum_successor",
         '(forall (a:Class)forall (b:Class)(((a in ON) /\\ (b in ON)) --> (OrdSum(a,(b u+ {b}))=(OrdSum(a,b) u+ {OrdSum(a,b)}))))'),
        ("thm_ordinal_sum_one",
         '(forall (a in ON)(OrdSum(a,(EmptySet u+ {EmptySet}))=(a u+ {a})))'),
        ("thm_ordinal_sum_reflects_order",
         '(forall (a:Class)forall (b:Class)forall (c:Class)((((a in ON) /\\ (b in ON)) /\\ (c in ON)) --> ((OrdSum(a,b) in OrdSum(a,c)) --> (b in c))))'),
        ("thm_ordinal_sum_left_cancellation",
         '(forall (a:Class)forall (b:Class)forall (c:Class)((((a in ON) /\\ (b in ON)) /\\ (c in ON)) --> ((OrdSum(a,b)=OrdSum(a,c)) --> (b=c))))'),
        ("thm_ordinal_zero_sum",
         '(forall (b in ON)(OrdSum(EmptySet,b)=b))'),
        ("thm_ordinal_sum_contains_right",
         '(forall (a:Class)forall (b:Class)(((a in ON) /\\ (b in ON)) --> (b c= OrdSum(a,b))))'),
        ("thm_ordinal_sum_left_monotone",
         '(forall (a:Class)forall (b:Class)forall (c:Class)((((a in ON) /\\ (b in ON)) /\\ (c in ON)) --> ((a c= b) --> (OrdSum(a,c) c= OrdSum(b,c)))))'),
        ("thm_ordinal_sum_associative",
         '(forall (a:Class)forall (b:Class)forall (c:Class)((((a in ON) /\\ (b in ON)) /\\ (c in ON)) --> (OrdSum(OrdSum(a,b),c)=OrdSum(a,OrdSum(b,c)))))'),
        ("thm_ordinal_subtraction",
         '(forall (a:Class)forall (b:Class)(((a in ON) /\\ (b in ON)) --> ((a c= b) --> exists (c in ON)(OrdSum(a,c)=b))))'),
    ],
    "binary_unions.mktd1": [
        ("thm_left_subclass_of_binary_union",
         '(forall (a:Class)forall (b:Class)(a c= (a u+ b)))'),
        ("thm_right_subclass_of_binary_union",
         '(forall (a:Class)forall (b:Class)(b c= (a u+ b)))'),
        ("thm_binary_union_member_cases",
         '(forall (a:Class)forall (b:Class)forall (x in (a u+ b))((x in a) \\/ (x in b)))'),
        ("lem_binary_union_least",
         '(forall (a:Class)forall (b:Class)forall (c:Class)((a c= c) --> ((b c= c) --> ((a u+ b) c= c))))'),
        ("lem_binary_union_set",
         '(forall (a:Class)forall (b:Class)(((a set) /\\ (b set)) --> ((a u+ b) set)))'),
        ("lem_ordinal_binary_union",
         '(forall (a:Class)forall (b:Class)(((a in ON) /\\ (b in ON)) --> ((a u+ b) in ON)))'),
    ],
    "class_function_values.mktd1": [
        ("thm_class_function_value_is_set",
         '(forall (F:Class)forall (x:Class)((F class-function) --> ((x in Dom(F)) --> (F(x) set))))'),
        ("lem_value_in_image",
         '(forall (F:Class)forall (A:Class)forall (x in A)((F(x) set) --> (F(x) in F[A])))'),
        ("lem_class_function_pure_graph",
         '(forall (F:Class)((F class-function) --> isPureGraph(F)))'),
        ("lem_first_component_in_domain",
         '(forall (F:Class)forall (x:Class)forall (y:Class)(((x,y) in F) --> (x in Dom(F))))'),
        ("thm_class_function_pair_value",
         '(forall (F:Class)forall (x:Class)forall (y:Class)((F class-function) --> (((x,y) in F) --> (y=F(x)))))'),
        ("thm_class_function_graph_pair",
         '(forall (F:Class)forall (x:Class)((F class-function) --> ((x in Dom(F)) --> ((x,F(x)) in F))))'),
        ("lem_class_function_member_pair",
         '(forall (F:Class)((F class-function) --> forall (p in F)(p=(pr1(p),F(pr1(p))))))'),
        ("lem_class_function_sub",
         '(forall (H:Class)forall (F:Class)forall (D:Class)((H class-function) --> ((F class-function) --> ((Dom(H)=D) --> ((forall (u in D)(H(u)=F(u))) --> (H c= F))))))'),
        ("lem_restriction_graph_pair",
         '(forall (F:Class)forall (a:Class)forall (x:Class)((F class-function) --> ((x in a) --> ((x in Dom(F)) --> ((x,F(x)) in Restrict(F,a))))))'),
        ("lem_restriction_domain",
         '(forall (F:Class)forall (a:Class)(((F class-function) /\\ (a c= Dom(F))) --> (Dom(Restrict(F,a))=a)))'),
        ("lem_restriction_value",
         '(forall (F:Class)forall (a:Class)forall (b:Class)(((F class-function) /\\ ((b in a) /\\ (b in Dom(F)))) --> (Restrict(F,a)(b)=F(b))))'),
    ],
    "dependent_products.mktd1": [
        ("lem_class_of_pairs_is_set",
         '(forall (A:Class)forall (B:Class)forall (X:Class)((A set) --> ((B set) --> ((forall (z in X)exists (a:Class)exists (b:Class)((a in A) /\\ ((b in B) /\\ (z=(a,b))))) --> (X set)))))'),
        ("thm_set_restriction",
         '(forall (F:Class)forall (D:Class)((F class-function) --> ((D set) --> (Restrict(F,D) set))))'),
        ("lem_restriction_is_function",
         '(forall (F:Class)forall (D:Class)((F class-function) --> ((D set) --> (Restrict(F,D) function))))'),
        ("thm_dependent_type_sizes",
         '(forall (F:Class)((Dom(F) set) --> ((F set-valued) --> ((Sigma(F) set) /\\ (Pi(F) set)))))'),
        ("lem_family_membership_on_domain",
         '(forall (F:Class)forall (G:Class)(FamIn(F,G) <--> ((Dom(F)=Dom(G)) /\\ forall (x in Dom(G))(F(x) in G(x)))))'),
        ("thm_dependent_product_characterization",
         '(forall (F:Class)forall (f:Class)((f in Pi(F)) <--> ((f function) /\\ FamIn(f,F))))'),
        ("thm_dependent_product_extensionality",
         '(forall (F:Class)forall (f:Class)forall (g:Class)((((f in Pi(F)) /\\ (g in Pi(F))) /\\ FamEq(f,g)) --> (f=g)))'),
        ("thm_dependent_product_abstraction",
         '(forall (G:Class)forall (F:Class)((((F class-function) /\\ (Dom(G) set)) /\\ ((Dom(G) c= Dom(F)) /\\ FamInOver(F,G,Dom(G)))) --> exists! (f:Class)((f in Pi(G)) /\\ FamEqOver(f,F,Dom(G)))))'),
    ],
    "omega_cardinal.mktd1": [
        ("lem_endless_class_without_value",
         '(forall (f:Class)forall (X:Class)forall (n:Class)((X c= ON) --> ((forall (u in X)exists (w in X)(u in w)) --> ((forall (u:Class)forall (v:Class)((u in X) --> ((v in X) --> ((f(u)=f(v)) --> (u=v))))) --> forall (u in X)exists (w in {x|(x in X) /\\ (f(x) != n)})(u in w)))))'),
        ("lem_no_endless_class_in_number",
         '(omega c= {n|forall (f:Class)forall (X:Class)((X c= ON) --> ((exists (u:Class)(u in X)) --> ((forall (u in X)exists (w in X)(u in w)) --> ((forall (u:Class)forall (v:Class)((u in X) --> ((v in X) --> ((f(u)=f(v)) --> (u=v))))) --> ~(forall (u in X)(f(u) in n))))))})'),
        ("lem_on_omega_compare",
         '(forall (a in ON)forall (n in omega)((n in a) \\/ (a c= n)))'),
        ("lem_omega_pigeonhole",
         '(forall (n in omega)~(omega <= n))'),
        ("lem_omega_card_eq",
         '(|omega|=omega)'),
        ("thm_omega_cardinal",
         'isCard(omega)'),
    ],
    "omega_ordinal.mktd1": [
        ("thm_omega_transitive",
         'isTransClass(omega)'),
        ("thm_omega_ordinal",
         'isOrdClass(omega)'),
        ("thm_omega_in_ordinals",
         '(omega in ON)'),
    ],
    "ordinal_iteration.mktd1": [
        ("lem_iteration_values_set",
         '(forall (S:Class)forall (F:Class)forall (b:Class)((b set) --> ({y|exists (c in b)(y=S(F(c)))} set)))'),
        ("lem_equal_iteration_values",
         '(forall (S:Class)forall (F:Class)forall (H:Class)forall (b:Class)((forall (c in b)(F(c)=H(c))) --> ({y|exists (c in b)(y=S(F(c)))}={y|exists (c in b)(y=S(H(c)))})))'),
        ("lem_ordinal_iteration_step_set",
         '(forall (S:Class)forall (a:Class)forall (f:Class)((a set) --> ((f set) --> (OrdIterationStep(S,a,f) set))))'),
        ("lem_ordinal_iteration_step_function",
         '(forall (S:Class)forall (a:Class)((a set) --> exists (G:Class)(((G class-function) /\\ (Dom(G)=V)) /\\ forall (f:Class)((f set) --> (G(f)=OrdIterationStep(S,a,f))))))'),
        ("lem_ordinal_iteration_solution_exists",
         '(forall (S:Class)forall (a:Class)((a set) --> exists (F:Class)OrdIterationSolution(S,a,F)))'),
        ("lem_ordinal_iteration_solution_unique",
         '(forall (S:Class)forall (a:Class)forall (H:Class)forall (F:Class)(OrdIterationSolution(S,a,H) --> (OrdIterationSolution(S,a,F) --> (H c= F))))'),
        ("thm_ordinal_iteration_solution",
         '(forall (S:Class)forall (a:Class)((a set) --> OrdIterationSolution(S,a,OrdIteration(S,a))))'),
        ("thm_ordinal_iteration_in_on",
         '(forall (S:Class)forall (a in ON)((forall (x in ON)(S(x) in ON)) --> forall (b in ON)(OrdIteration(S,a)(b) in ON)))'),
        ("thm_ordinal_iteration_members",
         '(forall (S:Class)forall (a in ON)((forall (x in ON)(S(x) in ON)) --> forall (b in ON)forall (z:Class)((z in OrdIteration(S,a)(b)) <--> ((z in a) \\/ exists (c in b)(z in S(OrdIteration(S,a)(c)))))))'),
    ],
    "ordinal_unions.mktd1": [
        ("thm_on_member_subclass",
         '(forall (B in ON)(B c= ON))'),
        ("thm_member_subclass_of_union",
         '(forall (K:Class)forall (x in K)(x c= UnionK))'),
        ("thm_ordinal_member_or_includes",
         '(forall (a:Class)forall (b:Class)((a in ON) --> ((b in ON) --> ((a in b) \\/ (b c= a)))))'),
        ("thm_subclass_of_successor",
         '(forall (a:Class)(a c= (a u+ {a})))'),
        ("thm_successor_member_cases",
         '(forall (a:Class)forall (x in (a u+ {a}))((x in a) \\/ (x=a)))'),
        ("thm_limit_ordinal_successor",
         '(forall (b:Class)forall (c:Class)(isLimitOrd(b) --> ((c in b) --> ((c u+ {c}) in b))))'),
        ("lem_ordinal_class_cases",
         '(forall (A:Class)(isOrdClass(A) --> ((A in ON) \\/ (A=ON))))'),
        ("lem_union_of_ordinal_set_in_on",
         '(forall (A:Class)(((A set) /\\ (A c= ON)) --> (UnionA in ON)))'),
    ],
    "recursion_approximations.mktd1": [
        ("lem_restriction_to_domain",
         '(forall (F:Class)((F class-function) --> (Restrict(F,Dom(F))=F)))'),
        ("lem_set_class_function",
         '(forall (F:Class)((F class-function) --> ((Dom(F) set) --> (F function))))'),
        ("lem_restriction_of_larger_function",
         '(forall (f:Class)forall (F:Class)forall (x:Class)(((f class-function) /\\ (F class-function)) --> ((f c= F) --> ((x c= Dom(f)) --> (Restrict(F,x)=Restrict(f,x))))))'),
        ("lem_restriction_of_larger_graph",
         '(forall (f:Class)forall (F:Class)forall (A:Class)((f class-function) --> ((F class-function) --> ((f c= F) --> ((Dom(f)=A) --> (Restrict(F,A)=f))))))'),
        ("lem_recursion_law_values",
         '(forall (F:Class)forall (G:Class)forall (A:Class)(RecursionLaw(F,G,A) <--> (forall (B in A)(F(B)=G(Restrict(F,B))))))'),
        ("lem_approximation_expanded",
         '(forall (G:Class)forall (f:Class)forall (A:Class)(ApproxOn(G,f,A) <--> (((f class-function) /\\ (Dom(f)=A)) /\\ ((A in ON) /\\ forall (B in A)(f(B)=G(Restrict(f,B)))))))'),
        ("lem_approximation_value",
         '(forall (G:Class)forall (f:Class)forall (h:Class)forall (a:Class)forall (b:Class)forall (x:Class)(ApproxOn(G,f,a) --> (ApproxOn(G,h,b) --> ((x in a) --> ((x in b) --> (f(x)=h(x)))))))'),
        ("lem_approximation_unique",
         '(forall (G:Class)forall (f:Class)forall (h:Class)forall (A:Class)(ApproxOn(G,f,A) --> (ApproxOn(G,h,A) --> (f=h))))'),
        ("lem_glued_function",
         '(forall (G:Class)forall (A:Class)((isTransClass(A) /\\ forall (x in A)exists (f:Class)ApproxOn(G,f,(x u+ {x}))) --> exists (F:Class)(((F class-function) /\\ (Dom(F)=A)) /\\ forall (b:Class)forall (f:Class)((b in A) --> (ApproxOn(G,f,(b u+ {b})) --> (f c= F))))))'),
        ("lem_law_of_larger_function",
         '(forall (G:Class)forall (f:Class)forall (F:Class)forall (b:Class)forall (B:Class)(ApproxOn(G,f,b) --> ((F class-function) --> ((f c= F) --> ((B in b) --> (F(B)=G(Restrict(F,B))))))))'),
        ("lem_glued_law",
         '(forall (G:Class)forall (A:Class)forall (F:Class)((isTransClass(A) /\\ forall (x in A)exists (f:Class)ApproxOn(G,f,(x u+ {x}))) --> ((F class-function) --> ((forall (b:Class)forall (f:Class)((b in A) --> (ApproxOn(G,f,(b u+ {b})) --> (f c= F)))) --> forall (B in A)(F(B)=G(Restrict(F,B)))))))'),
        ("lem_recursion_approximation_glue",
         '(forall (G:Class)forall (A in ON)((forall (x in A)exists (f:Class)ApproxOn(G,f,(x u+ {x}))) --> exists (h:Class)(ApproxOn(G,h,A) /\\ forall (x in A)forall (f:Class)(ApproxOn(G,f,x) --> (Restrict(h,x)=f)))))'),
        ("lem_successor_recursion_approximation",
         '(forall (G:Class)forall (g:Class)forall (A:Class)((G class-function) --> ((Dom(G)=V) --> (ApproxOn(G,g,A) --> exists (h:Class)(ApproxOn(G,h,(A u+ {A})) /\\ ((Restrict(h,A)=g) /\\ (h(A)=G(g))))))))'),
        ("thm_successor_recursion_approximation",
         '(forall (G:Class)forall (g:Class)forall (A:Class)((G class-function) --> ((Dom(G)=V) --> (ApproxOn(G,g,A) --> exists! (h:Class)(ApproxOn(G,h,Succ(A)) /\\ ((Restrict(h,A)=g) /\\ (h(A)=G(g))))))))'),
        ("lem_ordinal_recursion_approximation",
         '(forall (G:Class)((G class-function) --> ((Dom(G)=V) --> forall (A in ON)exists (f:Class)ApproxOn(G,f,A))))'),
        ("thm_ordinal_recursion_approximation",
         '(forall (G:Class)((G class-function) --> ((Dom(G)=V) --> forall (A in ON)exists! (f:Class)ApproxOn(G,f,A))))'),
        ("thm_limit_recursion_approximation",
         '(forall (G:Class)forall (A in ON)(isLimitOrd(A) --> ((forall (x in A)exists (f:Class)ApproxOn(G,f,x)) --> exists! (h:Class)(ApproxOn(G,h,A) /\\ forall (x in A)forall (f:Class)(ApproxOn(G,f,x) --> (Restrict(h,x)=f))))))'),
        ("thm_transfinite_recursion",
         '(forall (G:Class)(((G class-function) /\\ (Dom(G)=V)) --> exists! (F:Class)RecSolution(G,F)))'),
    ],
    "set_rank.mktd1": [
        ("lem_least_von_neumann_stage",
         '(forall (x:Class)((x set) --> (((Inter{a|(a in ON) /\\ (x c= VStageGraph(a))} in ON) /\\ (x c= VStageGraph(Inter{a|(a in ON) /\\ (x c= VStageGraph(a))}))) /\\ forall (b:Class)(((b in ON) /\\ (x c= VStageGraph(b))) --> (Inter{a|(a in ON) /\\ (x c= VStageGraph(a))} c= b)))))'),
        ("lem_set_rank_function_exists",
         '(exists (R:Class)(((R class-function) /\\ (Dom(R)=V)) /\\ forall (x:Class)((x set) --> (((R(x) in ON) /\\ (x c= VStageGraph(R(x)))) /\\ forall (b:Class)(((b in ON) /\\ (x c= VStageGraph(b))) --> (R(x) c= b))))))'),
        ("lem_successor_of_rank_in_family",
         '(forall (R:Class)forall (x:Class)forall (a in x)(((R(a) u+ {R(a)}) set) --> ((R(a) u+ {R(a)}) in {z|exists (y in x)(z=(R(y) u+ {R(y)}))})))'),
        ("lem_member_of_rank_family",
         '(forall (R:Class)forall (x:Class)forall (z in Union{z|exists (y in x)(z=(R(y) u+ {R(y)}))})exists (y in x)(z in (R(y) u+ {R(y)})))'),
        ("lem_successor_in_ordinals",
         '(forall (a in ON)((a u+ {a}) in ON))'),
        ("lem_union_of_ranks_in_ordinals",
         '(forall (R:Class)forall (x:Class)((forall (x:Class)((x set) --> (((R(x) in ON) /\\ (x c= VStageGraph(R(x)))) /\\ forall (b:Class)(((b in ON) /\\ (x c= VStageGraph(b))) --> (R(x) c= b))))) --> ((x set) --> (Union{z|exists (y in x)(z=(R(y) u+ {R(y)}))} in ON))))'),
        ("lem_rank_of_member",
         '(forall (R:Class)forall (x:Class)forall (y:Class)((forall (x:Class)((x set) --> (((R(x) in ON) /\\ (x c= VStageGraph(R(x)))) /\\ forall (b:Class)(((b in ON) /\\ (x c= VStageGraph(b))) --> (R(x) c= b))))) --> ((x set) --> ((y in x) --> (R(y) in R(x))))))'),
        ("lem_least_rank_satisfies_rank_laws",
         '(forall (R:Class)((forall (x:Class)((x set) --> (((R(x) in ON) /\\ (x c= VStageGraph(R(x)))) /\\ forall (b:Class)(((b in ON) /\\ (x c= VStageGraph(b))) --> (R(x) c= b))))) --> SetRankLaws(R,VStageGraph)))'),
        ("lem_rank_family_inclusion",
         '(forall (R:Class)forall (F:Class)forall (x:Class)((forall (y in x)(R(y)=F(y))) --> (Union{z|exists (y in x)(z=(R(y) u+ {R(y)}))} c= Union{z|exists (y in x)(z=(F(y) u+ {F(y)}))})))'),
        ("lem_set_rank_function_unique",
         '(forall (R:Class)((((R class-function) /\\ (Dom(R)=V)) /\\ SetRankLaws(R,VStageGraph)) --> forall (F:Class)(((F class-function) /\\ SetRankLaws(F,VStageGraph)) --> (R c= F))))'),
        ("lem_set_rank_graph_function",
         '(((SetRankGraph class-function) /\\ (Dom(SetRankGraph)=V)) /\\ forall (x:Class)((x set) --> (((SetRankGraph(x) in ON) /\\ (x c= VStageGraph(SetRankGraph(x)))) /\\ forall (b:Class)(((b in ON) /\\ (x c= VStageGraph(b))) --> (SetRankGraph(x) c= b)))))'),
        ("thm_set_rank_graph_is_class_function",
         '((SetRankGraph class-function) /\\ (Dom(SetRankGraph)=V))'),
        ("thm_set_rank_is_least_stage",
         '(forall (x:Class)((x set) --> (((SetRankGraph(x) in ON) /\\ (x c= VStageGraph(SetRankGraph(x)))) /\\ forall (b:Class)(((b in ON) /\\ (x c= VStageGraph(b))) --> (SetRankGraph(x) c= b)))))'),
        ("thm_set_rank_graph_laws",
         'SetRankLaws(SetRankGraph,VStageGraph)'),
        ("lem_set_rank_equation",
         '(forall (x:Class)((x set) --> (SetRankGraph(x)=Union{z|exists (y in x)(z=(SetRankGraph(y) u+ {SetRankGraph(y)}))})))'),
        ("thm_set_rank_singleton",
         '(forall (y:Class)((y set) --> (SetRankGraph({y})=(SetRankGraph(y) u+ {SetRankGraph(y)}))))'),
        ("lem_empty_set_is_set",
         '(EmptySet set)'),
        ("thm_set_rank_emptyset",
         '(SetRankGraph(EmptySet)=EmptySet)'),
        ("thm_set_rank_one",
         '(SetRankGraph({EmptySet})=(EmptySet u+ {EmptySet}))'),
        ("thm_set_rank_two",
         '(SetRankGraph({{EmptySet}})=((EmptySet u+ {EmptySet}) u+ {(EmptySet u+ {EmptySet})}))'),
    ],
    "stage_equations.mktd1": [
        ("lem_member_of_stage_family",
         '(forall (V:Class)forall (A:Class)forall (b:Class)forall (x:Class)((b in A) --> ((x in Power(V(b))) --> ((Power(V(b)) set) --> (x in Union{y|exists (b in A)(y=Power(V(b)))})))))'),
        ("lem_member_of_stage",
         '(forall (V:Class)forall (A:Class)forall (x:Class)(isVStageSequence(V) --> (isOrdClass(A) --> ((x in V(A)) --> exists (b in A)((x in Power(V(b))) /\\ (Power(V(b)) set))))))'),
        ("lem_member_of_later_stage",
         '(forall (V:Class)forall (A:Class)forall (b:Class)forall (x:Class)(isVStageSequence(V) --> (isOrdClass(A) --> ((b in A) --> ((x in Power(V(b))) --> ((Power(V(b)) set) --> (x in V(A))))))))'),
        ("lem_stage_monotone",
         '(forall (V:Class)forall (B:Class)forall (C:Class)(isVStageSequence(V) --> (isOrdClass(B) --> (isOrdClass(C) --> ((B c= C) --> (V(B) c= V(C)))))))'),
        ("thm_von_neumann_stage_zero",
         '(forall (V:Class)(isVStageSequence(V) --> (V(EmptySet)=EmptySet)))'),
        ("thm_von_neumann_stage_successor",
         '(forall (V:Class)(isVStageSequence(V) --> forall (A:Class)(((A in ON) /\\ (V(A) set)) --> (V((A u+ {A}))=Power(V(A))))))'),
        ("thm_von_neumann_stage_limit",
         '(forall (V:Class)(isVStageSequence(V) --> forall (A:Class)((isNonemptyLimitOrd(A) /\\ forall (B in A)(V(B) set)) --> (V(A)=Union{Y|exists (B in A)(Y=V(B))}))))'),
    ],
    "stage_functions.mktd1": [
        ("lem_power_function_value",
         '(forall (x:Class)((x set) --> ({p|exists (f:Class)((f set) /\\ (p=(f,Power(f))))}(x)=Power(x))))'),
        ("lem_von_neumann_stage_function_exists",
         '(exists (H:Class)(((H class-function) /\\ (Dom(H)=ON)) /\\ forall (A in ON)(H(A)=Union{y|exists (b in A)(y=Power(H(b)))})))'),
        ("lem_least_stage",
         '(forall (H:Class)forall (x:Class)((exists (a in ON)(x c= H(a))) --> (((Inter{a|(a in ON) /\\ (x c= H(a))} in ON) /\\ (x c= H(Inter{a|(a in ON) /\\ (x c= H(a))}))) /\\ forall (b:Class)(((b in ON) /\\ (x c= H(b))) --> (Inter{a|(a in ON) /\\ (x c= H(a))} c= b)))))'),
        ("lem_least_stage_function",
         '(forall (H:Class)exists (R:Class)((R class-function) /\\ forall (x:Class)((x set) --> ((exists (a in ON)(x c= H(a))) --> ((x in Dom(R)) /\\ (R(x)=Inter{a|(a in ON) /\\ (x c= H(a))}))))))'),
        ("lem_member_of_stage_function",
         '(forall (H:Class)forall (a:Class)forall (b:Class)forall (x:Class)((((H class-function) /\\ (Dom(H)=ON)) /\\ forall (A in ON)(H(A)=Union{y|exists (b in A)(y=Power(H(b)))})) --> ((a in ON) --> ((b in a) --> ((x set) --> ((x c= H(b)) --> (x in H(a))))))))'),
        ("lem_stage_function_monotone",
         '(forall (H:Class)forall (B:Class)forall (C:Class)((((H class-function) /\\ (Dom(H)=ON)) /\\ forall (A in ON)(H(A)=Union{y|exists (b in A)(y=Power(H(b)))})) --> ((B in ON) --> ((C in ON) --> ((B c= C) --> (H(B) c= H(C)))))))'),
        ("lem_stage_function_covers",
         '(forall (H:Class)((((H class-function) /\\ (Dom(H)=ON)) /\\ forall (A in ON)(H(A)=Union{y|exists (b in A)(y=Power(H(b)))})) --> forall (x:Class)((x set) --> exists (a in ON)(x c= H(a)))))'),
        ("lem_stage_function_laws",
         '(forall (H:Class)((((H class-function) /\\ (Dom(H)=ON)) /\\ forall (A in ON)(H(A)=Union{y|exists (b in A)(y=Power(H(b)))})) --> isVStageSequence(H)))'),
        ("lem_stage_function_unique",
         '(forall (H:Class)((((H class-function) /\\ (Dom(H)=ON)) /\\ forall (A in ON)(H(A)=Union{y|exists (b in A)(y=Power(H(b)))})) --> forall (F:Class)(((F class-function) /\\ isVStageSequence(F)) --> (H c= F))))'),
        ("lem_von_neumann_stage_graph_function",
         '(((VStageGraph class-function) /\\ (Dom(VStageGraph)=ON)) /\\ forall (A in ON)(VStageGraph(A)=Union{y|exists (b in A)(y=Power(VStageGraph(b)))}))'),
        ("thm_von_neumann_stage_graph_is_class_function",
         '((VStageGraph class-function) /\\ (Dom(VStageGraph)=ON))'),
        ("thm_von_neumann_stage_graph_laws",
         'isVStageSequence(VStageGraph)'),
        ("lem_von_neumann_stage_set",
         '(forall (a in ON)(VStageGraph(a) set))'),
        ("thm_every_set_in_von_neumann_stage",
         '(forall (x:Class)((x set) --> exists (a in ON)(x c= VStageGraph(a))))'),
    ],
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
        ("thm_in_own_successor",
         '(forall (a:Class)((a set) --> (a in (a u+ {a}))))'),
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
        ("lem_equal_stage_families",
         '(forall (H:Class)forall (F:Class)forall (A:Class)((forall (b in A)(H(b)=F(b))) --> (Union{y|exists (b in A)(y=Power(H(b)))}=Union{y|exists (b in A)(y=Power(F(b)))})))'),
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
        ("lem_union_into_product",
         '(forall (X:Class)forall (I:Class)((forall (x in I)(x <= X)) --> (UnionI <= ClassProduct(I,X))))'),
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
        ("lem_restriction_in_functions",
         '(forall (F:Class)forall (a:Class)forall (B:Class)((F class-function) --> ((a set) --> ((a c= Dom(F)) --> ((forall (x in a)(F(x) in B)) --> (Restrict(F,a) in Functions(a,B)))))))'),
    ],
    "cardinal_cofinality.mktd1": [
        ("lem_cofinal_ordinal",
         '(forall (a:Class)forall (b:Class)forall (f:Class)((b in ON) --> (((f class-function) /\\ (b c= Dom(f))) --> ((forall (y in b)(f(y) in a)) --> ((forall (x in a)exists (y in b)(x c= f(y))) --> (b in {b|(b in ON) /\\ exists (g in Functions(b,a))forall (x in a)exists (y in b)(x c= g(y))}))))))'),
        ("lem_cofinality_below",
         '(forall (a:Class)forall (b in {b|(b in ON) /\\ exists (g in Functions(b,a))forall (x in a)exists (y in b)(x c= g(y))})(Cofinality(a) c= b))'),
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
                self.assertTrue(within_budget(name, budget), f"longer than the {budget} bytes of its SML file")


if __name__ == "__main__":
    unittest.main()
