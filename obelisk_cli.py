#!/usr/bin/env python3
"""
obelisk_cli.py — Unified Command-Line Interface for the Obelisk Proof Assistant
& 3-Stage NBG Propositions-as-Types Compiler (Backed by Native Poly/ML 5.7.1)

Architected & Rewritten by Gemini 4 Argon (Ticket TKT-634).

Subcommands:
  obelisk compile <file.mktd3|file.obt|file.odl|file.ML> [--stage nbg|mk|tarski] [--normalize] [--json]
  obelisk obt  <file.mktd3> -o <file.obt>
  obelisk view <file.obt> [--html PAGE] [--ascii] [--no-numbers] [--color auto|always|never]
  obelisk interpret <file.odl> <entry> [NAT ...]
  obelisk inspect <file.odl> <entry>
  obelisk extract <file.odl> <entry> [-o <output.sml>]
  obelisk extract <file.obt> [<name>] [-o <output.sml>]
  obelisk run <file.obt>
  obelisk compile <file.obt> -o <executable>
  obelisk compile <file.odl> [<entry>] [--target sml|cakeml] [-o <out.sml|out.cml|executable>]
  obelisk check   <file_or_theorem>           [--stage nbg|mk|tarski] [--normalize]
  obelisk theorem <name>                      [--normalize] [--show-term] [--json]
  obelisk list                                [--category all|nbg|mk|ordinals|stage3] [--json]
  obelisk quote   <schema>                    [--ambient Fau|Qau|Wau|Tau]
  obelisk bundle                              [--verify]
  obelisk demo                                Run the 3-stage Poly/ML verification suite
  obelisk repl                                Interactive NBG shell (Poly/ML)
"""

import argparse
import difflib
import json
import os
import secrets
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Dict, List, Optional, Tuple

from tools import theory_files
from tools.sml_utils import sml_string


REPO_DIR = os.path.abspath(os.path.dirname(__file__))
PROGRAM_DIR = os.path.join(REPO_DIR, "program")
EXAMPLES_DIR = os.path.join(REPO_DIR, "examples")
TOOLS_DIR = os.path.join(REPO_DIR, "tools")
VERSION = "3.2.0"

def resolve_file_path(file_path: str) -> Optional[str]:
    """Dynamically resolves a file path across CWD, REPO_DIR, EXAMPLES_DIR, and PROGRAM_DIR."""
    if os.path.isfile(file_path):
        return os.path.abspath(file_path)
    for base in (REPO_DIR, EXAMPLES_DIR, PROGRAM_DIR):
        candidate = os.path.join(base, file_path)
        if os.path.isfile(candidate):
            return os.path.abspath(candidate)
    return None

def resolve_theorem_name(query: str) -> Tuple[Optional[str], List[str]]:
    """Resolves theorem name exactly, case-insensitively, by substring, or by fuzzy matching."""
    if query in NBG_THEOREM_INDEX:
        return query, []
    q = query.lower()
    for k in NBG_THEOREM_INDEX:
        if k.lower() == q:
            return k, []
    matches = [k for k in NBG_THEOREM_INDEX if q in k.lower()]
    if len(matches) == 1:
        return matches[0], []
    elif len(matches) > 1:
        return None, matches
    close = difflib.get_close_matches(query, list(NBG_THEOREM_INDEX.keys()), n=3, cutoff=0.30)
    if len(close) == 1:
        return close[0], []
    return None, close

STAGE_TO_SML = {
    "nbg": "NBG_Predicative",
    "nbg1": "NBG_Predicative",
    "nbg2": "NBG_Predicative",
    "nbg*": "NBG_Predicative",
    "stage1": "NBG_Predicative",
    "predicative": "NBG_Predicative",
    "nbgt": "MK_TarskiUniverses",
    "nbgt1": "MK_TarskiUniverses",
    "nbgt2": "MK_TarskiUniverses",
    "nbgt*": "MK_TarskiUniverses",
    "nbgtd": "StageIII_MetaQuotation",
    "nbgtd1": "StageIII_MetaQuotation",
    "nbgtd2": "StageIII_MetaQuotation",
    "nbgtd*": "StageIII_MetaQuotation",
    "mk": "MK_Impredicative",
    "mk1": "MK_Impredicative",
    "mk2": "MK_Impredicative",
    "mk*": "MK_Impredicative",
    "stage2": "MK_Impredicative",
    "impredicative": "MK_Impredicative",
    "tarski": "MK_TarskiUniverses",
    "mkt": "MK_TarskiUniverses",
    "mkt1": "MK_TarskiUniverses",
    "mkt2": "MK_TarskiUniverses",
    "mkt*": "MK_TarskiUniverses",
    "stage3": "MK_TarskiUniverses",
    "mktd": "StageIII_MetaQuotation",
    "mktd1": "StageIII_MetaQuotation",
    "mktd3": "StageIII_MetaQuotation",
    "mktd*": "StageIII_MetaQuotation",
}

NBG_THEOREM_INDEX: Dict[str, Tuple[str, str, str]] = {
    # name -> (sml_expr, default_stage, description)
    "proofEmptyClassNoElements": ("NBGCompiler.proofEmptyClassNoElements", "nbg", "Empty class has no elements: forall x. ~(x in 0)"),
    "proofEmptySetSubclass": ("NBGCompiler.proofEmptySetSubclass", "nbg", "Empty class is a subclass of every class: forall A z. z in 0 -> z in A"),
    "proofUniversalClassChar": ("NBGCompiler.proofUniversalClassChar", "nbg", "Universal class membership: forall x. x in V <-> Set(x)"),
    "proofRussellClassNotSet": ("NBGCompiler.proofRussellClassNotSet", "nbg", "Russell class R = {x | x notin x} is a proper class: ~Set(R)"),
    "proofCantorDiagonal": ("NBGCompiler.proofCantorDiagonal", "nbg", "Cantor's Diagonal Theorem (with Dunaev Tagged Pairs)"),
    "proofBinInterComm": ("NBGCompiler.proofBinInterComm", "nbg", "Commutativity of binary class intersection: z in (A n B) -> z in (B n A)"),
    "proofBinUnionComm": ("NBGCompiler.proofBinUnionComm", "nbg", "Commutativity of binary class union: z in (A u B) -> z in (B u A)"),
    "proofEqSym": ("NBGCompiler.proofEqSym", "nbg", "Symmetry of class equality: x = y -> y = x"),
    "proofEqTrans": ("NBGCompiler.proofEqTrans", "nbg", "Transitivity of class equality: (x = y /\\ y = z) -> x = z"),
    "proofQuantifierSwap": ("NBGCompiler.proofQuantifierSwap", "nbg", "Universal quantifier permutation: (forall x y. x in y) -> (forall y x. x in y)"),
    "proofDOPairProjections": ("NBGCompiler.proofDOPairProjections", "nbg", "Dunaev Tagged Pair projections: pr1([A,B]_D) = A /\\ pr2([A,B]_D) = B"),
    "proofDOPairInjectivity": ("NBGTactics.proofDOPairInjectivity", "nbg", "Dunaev Tagged Pair injectivity: [A,B]_D = [C,D]_D -> (A = C /\\ B = D)"),
    "proofSelfInSingleton": ("NBGCompiler.proofSelfInSingleton", "nbg", "Self-membership in singleton: Set(x) -> x in {x}"),
    "proofSelfInSucc": ("NBGCompiler.proofSelfInSucc", "nbg", "Self-membership in ordinal successor: Set(x) -> x in Succ(x)"),
    "proofSubSucc": ("NBGCompiler.proofSubSucc", "nbg", "Subclass in ordinal successor: Set(x) -> x c= Succ(x)"),
    "proofDiffExcludesRight": ("NBGTactics.proofDiffExcludesRight", "nbg", "Class difference exclusion: (z in (A \\ B) /\\ z in B) -> _|_"),
    "proofDiffSubclassLeft": ("NBGTactics.proofDiffSubclassLeft", "nbg", "Class difference left subclass: z in (A \\ B) -> z in A"),
    "proofDOPairCongruence": ("NBGTactics.proofDOPairCongruence", "nbg", "Dunaev pair congruence: (a1 = a2 /\\ b1 = b2) -> [a1,b1]_D = [a2,b2]_D"),
    "proofSharedRightEndpointEq": ("NBGFunctions.proofSharedRightEndpointEq", "nbg", "Right-endpoint equality combinator: (y1 = t /\\ y2 = t) -> y1 = y2"),
    "proofSharedLeftEndpointEq": ("NBGFunctions.proofSharedLeftEndpointEq", "nbg", "Left-endpoint equality combinator: (s = x1 /\\ s = x2) -> x1 = x2"),
    "proofSubclassTrans": ("NBGFunctions.proofSubclassTrans", "nbg", "Transitivity of class inclusion: (A c= B /\\ B c= C) -> A c= C"),
    "proofSubRefl": ("NBGPowerTheorems.proofSubRefl", "nbg", "Reflexivity of class inclusion: forall A. A c= A"),
    "proofSingletonElimEq": ("NBGPowerTheorems.proofSingletonElimEq", "nbg", "Singleton elimination: z in {x} -> z = x"),
    "proofSelfInPower": ("NBGPowerTheorems.proofSelfInPower", "mk", "Self-membership in Power Class: Set(A) -> A in P(A)"),
    "proofPowerElimSub": ("NBGPowerTheorems.proofPowerElimSub", "mk", "Power Class elimination: u in P(A) -> u c= A"),
    "proofNoSelfMembership": ("NBGRegularity.proofNoSelfMembership", "nbg", "Irreflexivity of membership from Foundation: Set(a) -> ~(a in a)"),
    "proofNoTwoCycle": ("NBGRegularity.proofNoTwoCycle", "nbg", "No membership 2-cycle from Foundation: (Set(a) /\\ Set(b)) -> ~(a in b /\\ b in a)"),
    "proofChoiceFromNonEmptyClass": ("NBGChoiceTheorems.proofChoiceFromNonEmptyClass", "nbg", "Global choice selects set from non-empty class: z in A -> (Set(eps x. x in A) /\\ (eps x. x in A) in A)"),
    "proofSingletonChoiceEq": ("NBGChoiceTheorems.proofSingletonChoiceEq", "nbg", "Global choice definite description on singletons: (eps x. x = a) = a"),
    "proofRussellInjectsUniv": ("NBGLimitationOfSize.proofRussellInjectsUniv", "nbg", "Russell class injects Universal Class V: exists F. Injective(F, V, R)"),
    "proofUnivInjectionImpliesNotSet": ("NBGLimitationOfSize.proofUnivInjectionImpliesNotSet", "nbg", "Any class into which V injects is not a set: (exists F. Injective(F, V, X)) -> ~Set(X)"),
    "proofEmptyIsTransitive": ("NBGOrdinalProperties.proofEmptyIsTransitive", "nbg", "Empty class is transitive: Tr(0)"),
    "proofOmegaIsSet": ("NBGOrdinalProperties.proofOmegaIsSet", "nbg", "Omega ordinal is a set: Set(omega)"),
    "proofZeroInOmega": ("NBGOrdinalProperties.proofZeroInOmega", "nbg", "Empty set in omega: 0 in omega"),
    "proofOmegaSuccClosed": ("NBGOrdinalProperties.proofOmegaSuccClosed", "nbg", "Omega successor closure: forall y:Set. y in omega -> Succ(y) in omega"),
    "proofInterIdemp": ("NBGSetAlgebra.proofInterIdemp", "nbg", "Idempotence of binary class intersection: x in (A n A) <-> x in A"),
    "proofUnionIdemp": ("NBGSetAlgebra.proofUnionIdemp", "nbg", "Idempotence of binary class union: x in (A u A) <-> x in A"),
    "proofInterSubLeft": ("NBGSetAlgebra.proofInterSubLeft", "nbg", "Binary intersection left inclusion: (A n B) c= A"),
    "proofInterSubRight": ("NBGSetAlgebra.proofInterSubRight", "nbg", "Binary intersection right inclusion: (A n B) c= B"),
    "proofUnionSubLeft": ("NBGSetAlgebra.proofUnionSubLeft", "nbg", "Binary union left inclusion: A c= (A u B)"),
    "proofUnionSubRight": ("NBGSetAlgebra.proofUnionSubRight", "nbg", "Binary union right inclusion: B c= (A u B)"),
    "proofInterEmptyRight": ("NBGSetAlgebra.proofInterEmptyRight", "nbg", "Empty class intersection absorption: x in (A n 0) -> _|_"),
    "proofUnionEmptyRight": ("NBGSetAlgebra.proofUnionEmptyRight", "nbg", "Empty class union identity: x in (A u 0) <-> x in A"),
    "proofInterComm": ("NBGSetAlgebra.proofInterComm", "nbg", "Binary intersection commutativity: x in (A n B) <-> x in (B n A)"),
    "proofUnionComm": ("NBGSetAlgebra.proofUnionComm", "nbg", "Binary union commutativity: x in (A u B) <-> x in (B u A)"),
    "proofInterEmptyLeft": ("NBGSetAlgebra.proofInterEmptyLeft", "nbg", "Empty class left intersection absorption: x in (0 n A) -> _|_"),
    "proofUnionEmptyLeft": ("NBGSetAlgebra.proofUnionEmptyLeft", "nbg", "Empty class left union identity: x in (0 u A) <-> x in A"),
    "proofSubRefl": ("NBGSetAlgebra.proofSubRefl", "nbg", "Subclass inclusion reflexivity: A c= A"),
    "proofSubTrans": ("NBGSetAlgebra.proofSubTrans", "nbg", "Subclass inclusion transitivity: (A c= B) -> (B c= C) -> (A c= C)"),
    "proofInterSubBoth": ("NBGSetAlgebra.proofInterSubBoth", "nbg", "Intersection greatest lower bound: (C c= A) -> (C c= B) -> (C c= (A n B))"),
    "proofUnionSubBoth": ("NBGSetAlgebra.proofUnionSubBoth", "nbg", "Union least upper bound: (A c= C) -> (B c= C) -> ((A u B) c= C)"),
    "proofInterUnionAbsorb": ("NBGSetAlgebra.proofInterUnionAbsorb", "nbg", "Intersection-over-union absorption: x in (A n (A u B)) <-> x in A"),
    "proofUnionInterAbsorb": ("NBGSetAlgebra.proofUnionInterAbsorb", "nbg", "Union-over-intersection absorption: x in (A u (A n B)) <-> x in A"),
    "proofRussellProper": ("NBGCompiler.proofRussellProper", "nbg", "Russell class R = {x | x notin x} is strictly a proper class"),
    "proofSubclassAntisym": ("NBGCompiler.proofSubclassAntisym", "nbg", "Subclass antisymmetry via Extensionality: (A c= B /\\ B c= A) -> A = B"),
    "proofEmptySetUnique": ("NBGCompiler.proofEmptySetUnique", "nbg", "Uniqueness of empty class via Extensionality: (forall z. ~(z in e1)) -> (forall z. ~(z in e2)) -> e1 = e2"),
    "proofBinInterSubLeft": ("NBGCompiler.proofBinInterSubLeft", "nbg", "Comprehension binary intersection left inclusion: z in {u | u in A /\\ u in B} -> z in A"),
    "proofBinInterSubRight": ("NBGCompiler.proofBinInterSubRight", "nbg", "Comprehension binary intersection right inclusion: z in {u | u in A /\\ u in B} -> z in B"),
    "proofBinUnionSubLeft": ("NBGCompiler.proofBinUnionSubLeft", "nbg", "Comprehension binary union left inclusion: z in A -> z in {u | u in A \\/ u in B}"),
    "proofConverseIntro": ("NBGRelationalAlgebra.proofConverseIntro", "mk", "Relational converse introduction: Set([u, v]_D) -> [v, u]_D in R -> [u, v]_D in R^-1"),
    "proofConversePairElim": ("NBGRelationalAlgebra.proofConversePairElim", "mk", "Relational converse pair elimination: [u, v]_D in R^-1 -> [v, u]_D in R"),
    "proofRestrictPairIntro": ("NBGRelationalAlgebra.proofRestrictPairIntro", "mk", "Relational restriction pair introduction: Set([u, v]_D) -> [u, v]_D in R -> u in A -> [u, v]_D in mkRelRestrict(R, A)"),
    "proofRestrictPairElim": ("NBGRelationalAlgebra.proofRestrictPairElim", "mk", "Relational restriction pair elimination: [u, v]_D in mkRelRestrict(R, A) -> [u, v]_D in R /\\ u in A"),
    "proofRestrictDomain": ("NBGRelationalAlgebra.proofRestrictDomain", "mk", "Relational restriction domain element: [u, v]_D in mkRelRestrict(R, A) -> u in A"),
    "proofRestrictSubclass": ("NBGRelationalAlgebra.proofRestrictSubclass", "mk", "Relational restriction is subclass of relation: z in mkRelRestrict(R, A) -> z in R"),
    "proofImageIntro": ("NBGRelationalAlgebra.proofImageIntro", "mk", "Relational image introduction: Set(y) -> x in A -> [x, y]_D in R -> y in R[A]"),
    "proofImageElim": ("NBGRelationalAlgebra.proofImageElim", "mk", "Relational image elimination: y in R[A] -> exists x. [x, y]_D in R /\\ x in A"),
    "proofImageMonotone": ("NBGRelationalAlgebra.proofImageMonotone", "mk", "Relational image monotonicity under class inclusion: (A c= B) -> y in R[A] -> y in R[B]"),
    "proofCompPairIntro": ("NBGRelationalAlgebra.proofCompPairIntro", "mk", "Relational composition pair introduction: Set([u, w]_D) -> [u, v]_D in R -> [v, w]_D in S -> [u, w]_D in (S o R)"),
    "proofCompPairElim": ("NBGRelationalAlgebra.proofCompPairElim", "mk", "Relational composition pair elimination: [u, w]_D in (S o R) -> exists v. [u, v]_D in R /\\ [v, w]_D in S"),
    "proofConverseInvolutiveElim": ("NBGRelationalAlgebra.proofConverseInvolutiveElim", "mk", "Relational inversion involutive elimination: [u, v]_D in (R^-1)^-1 -> [u, v]_D in R"),
    "proofConverseInvolutiveIntro": ("NBGRelationalAlgebra.proofConverseInvolutiveIntro", "mk", "Relational inversion involutive introduction: Set([u, v]_D) -> Set([v, u]_D) -> [u, v]_D in R -> [u, v]_D in (R^-1)^-1"),
    "proofConverseInvolutiveIff": ("NBGRelationalAlgebra.proofConverseInvolutiveIff", "mk", "Relational inversion pair equivalence: Set([u, v]_D) -> Set([v, u]_D) -> ([u, v]_D in (R^-1)^-1 <-> [u, v]_D in R)"),
    "proofInjectiveToSingleValuedInv": ("NBGRelationalAlgebra.proofInjectiveToSingleValuedInv", "mk", "Injective relation implies single-valued converse: isInjectiveRel(R) -> isSingleValued(R^-1)"),
    "proofSingleValuedInvRelToInjective": ("NBGRelationalAlgebra.proofSingleValuedInvRelToInjective", "mk", "Single-valued converse implies injective relation: isSingleValued(R^-1) -> isInjectiveRel(R)"),
    "proofSingleValuedInvIffInjective": ("NBGRelationalAlgebra.proofSingleValuedInvIffInjective", "mk", "Injective relation iff single-valued converse: isSingleValued(R^-1) <-> isInjectiveRel(R)"),
    "proofCompConversePairElim": ("NBGRelationalAlgebra.proofCompConversePairElim", "mk", "Composition converse pair elimination: [u, w]_D in (S o R)^-1 -> exists v. [w, v]_D in R /\\ [v, u]_D in S"),
    "proofCompConverseIntro": ("NBGRelationalAlgebra.proofCompConverseIntro", "mk", "Composition converse introduction: Set([w, u]_D) -> [u, v]_D in R^-1 -> [v, w]_D in S^-1 -> [w, u]_D in (S o R)^-1"),
    "proofCompConverseFromInverses": ("NBGRelationalAlgebra.proofCompConverseFromInverses", "mk", "Composition of inverses into converse of composition: [w, u]_D in (R^-1 o S^-1) -> [w, u]_D in (S o R)^-1"),
    # NBGFunctionSpaces (TKT-035, TKT-036)
    "proofIdMapPairIntro": ("NBGFunctionSpaces.proofIdMapPairIntro", "mk", "Identity map pair introduction: Set([x, x]_D) -> x in A -> [x, x]_D in mkIdMap(A)"),
    "proofIdMapPairElim": ("NBGFunctionSpaces.proofIdMapPairElim", "mk", "Identity map pair elimination: [u, v]_D in mkIdMap(A) -> u in A /\\ u = v"),
    "proofIdMapRelBetween": ("NBGFunctionSpaces.proofIdMapRelBetween", "mk", "Identity map relation endpoints: [u, v]_D in mkIdMap(A) -> u in A /\\ v in A"),
    "proofIdMapSingleValued": ("NBGFunctionSpaces.proofIdMapSingleValued", "mk", "Identity map single-valuedness: isSingleValued(mkIdMap(A))"),
    "proofIdMapInjective": ("NBGFunctionSpaces.proofIdMapInjective", "mk", "Identity map injectivity: isInjectiveRel(mkIdMap(A))"),
    "proofCompRelBetween": ("NBGFunctionSpaces.proofCompRelBetween", "mk", "Composition preserves endpoints: [u, w]_D in (G o F) -> u in A /\\ w in C"),
    "proofCompSingleValued": ("NBGFunctionSpaces.proofCompSingleValued", "mk", "Composition preserves single-valuedness: isSingleValued(F) -> isSingleValued(G) -> isSingleValued(G o F)"),
    "proofCompPreservesInj": ("NBGFunctionSpaces.proofCompPreservesInj", "mk", "Composition preserves injectivity: isInjectiveRel(F) -> isInjectiveRel(G) -> isInjectiveRel(G o F)"),
    "proofSingleValuedToInjectiveInv": ("NBGFunctionSpaces.proofSingleValuedToInjectiveInv", "mk", "Single-valued relation implies injective converse: isSingleValued(R) -> isInjectiveRel(R^-1)"),
    "proofCompLeftInverseElim": ("NBGFunctionSpaces.proofCompLeftInverseElim", "mk", "Left inverse identity elimination: [u, v]_D in (F^-1 o F) -> isInjectiveRel(F) -> u = v"),
    "proofCompRightInverseElim": ("NBGFunctionSpaces.proofCompRightInverseElim", "mk", "Right inverse identity elimination: [u, v]_D in (F o F^-1) -> isSingleValued(F) -> u = v"),
    "proofCompLeftInverseIntro": ("NBGFunctionSpaces.proofCompLeftInverseIntro", "mk", "Left inverse identity introduction: Set([x, x]_D) -> Set([y, x]_D) -> [x, y]_D in F -> [x, x]_D in (F^-1 o F)"),
    "proofCompRightInverseIntro": ("NBGFunctionSpaces.proofCompRightInverseIntro", "mk", "Right inverse identity introduction: Set([y, y]_D) -> Set([y, x]_D) -> [x, y]_D in F -> [y, y]_D in (F o F^-1)"),
    # NBGQuotients (TKT-038, TKT-039, TKT-040)
    "proofEquivRelEndpoints": ("NBGQuotients.proofEquivRelEndpoints", "mk", "Equivalence relation endpoints: isEquivRelOn(A, R) -> [u, v]_D in R -> (u in A /\\ v in A)"),
    "proofEquivRefl": ("NBGQuotients.proofEquivRefl", "mk", "Equivalence relation reflexivity: isEquivRelOn(A, R) -> x in A -> [x, x]_D in R"),
    "proofEquivSym": ("NBGQuotients.proofEquivSym", "mk", "Equivalence relation symmetry: isEquivRelOn(A, R) -> [x, y]_D in R -> [y, x]_D in R"),
    "proofEquivTrans": ("NBGQuotients.proofEquivTrans", "mk", "Equivalence relation transitivity: isEquivRelOn(A, R) -> [x, y]_D in R -> [y, z]_D in R -> [x, z]_D in R"),
    "proofEquivClassMemberIntro": ("NBGQuotients.proofEquivClassMemberIntro", "mk", "Equivalence class membership introduction: Set(y) -> y in A -> [x, y]_D in R -> y in [x]_R"),
    "proofEquivClassMemberElim": ("NBGQuotients.proofEquivClassMemberElim", "mk", "Equivalence class membership elimination: y in [x]_R -> (y in A /\\ [x, y]_D in R)"),
    "proofEquivClassSelfMember": ("NBGQuotients.proofEquivClassSelfMember", "mk", "Equivalence class self-membership: isEquivRelOn(A, R) -> Set(x) -> x in A -> x in [x]_R"),
    "proofEquivClassSubset": ("NBGQuotients.proofEquivClassSubset", "mk", "Equivalence class is a subclass: y in [x]_R -> y in A"),
    "proofEquivToClassSub": ("NBGQuotients.proofEquivToClassSub", "mk", "Equivalence implies subclass: isEquivRelOn(A, R) -> [x, y]_D in R -> [y]_R c= [x]_R"),
    "proofEquivToClassEq": ("NBGQuotients.proofEquivToClassEq", "mk", "Equivalence implies class equality: isEquivRelOn(A, R) -> [x, y]_D in R -> [x]_R = [y]_R"),
    "proofClassEqToEquiv": ("NBGQuotients.proofClassEqToEquiv", "mk", "Class equality implies equivalence: isEquivRelOn(A, R) -> Set(x) -> x in A -> y in A -> [x]_R = [y]_R -> [x, y]_D in R"),
    "proofDisjointOrEqualWitness": ("NBGQuotients.proofDisjointOrEqualWitness", "mk", "Equivalence classes disjoint or equal: isEquivRelOn(A, R) -> w in [x]_R -> w in [y]_R -> [x]_R = [y]_R"),
    "proofEquivClassInPower": ("NBGQuotients.proofEquivClassInPower", "mk", "Equivalence class in power class: Set([x]_R) -> [x]_R in P(A)"),
    "proofCanonProjPairIntro": ("NBGQuotients.proofCanonProjPairIntro", "mk", "Canonical projection pair intro: Set([x, [x]_R]_D) -> x in A -> [x, [x]_R]_D in pi_R"),
    "proofCanonProjPairElim": ("NBGQuotients.proofCanonProjPairElim", "mk", "Canonical projection pair elim: [u, v]_D in pi_R -> (u in A /\\ v = [u]_R)"),
    "proofCanonProjSingleValued": ("NBGQuotients.proofCanonProjSingleValued", "mk", "Canonical projection is single-valued: isSingleValued(pi_R)"),
    "proofCanonProjTotal": ("NBGQuotients.proofCanonProjTotal", "mk", "Canonical projection is total: isTotalRel(A, pi_R)"),
    "proofCanonProjRelBetween": ("NBGQuotients.proofCanonProjRelBetween", "mk", "Canonical projection is relation between A and A/R: isRelBetween(A, A/R, pi_R)"),
    "proofCanonProjIsClassMap": ("NBGQuotients.proofCanonProjIsClassMap", "mk", "Canonical projection is a class map: isClassMap(A, A/R, pi_R)"),
    "proofCanonProjIsClassSurj": ("NBGQuotients.proofCanonProjIsClassSurj", "mk", "Canonical projection is surjective: isClassSurj(A, A/R, pi_R)"),
    "proofInducedMapPairIntro": ("NBGQuotients.proofInducedMapPairIntro", "mk", "Induced quotient map pair intro: Set([[x]_R, y]_D) -> x in A -> y in B -> [x, y]_D in F -> [[x]_R, y]_D in F_bar"),
    "proofInducedMapPairElim": ("NBGQuotients.proofInducedMapPairElim", "mk", "Induced quotient map pair elim: [c, y]_D in F_bar -> exists x. x in A /\\ y in B /\\ [x, y]_D in F /\\ c = [x]_R"),
    "proofInducedMapRelBetween": ("NBGQuotients.proofInducedMapRelBetween", "mk", "Induced quotient map relation between A/R and B: isRelBetween(A/R, B, F_bar)"),
    "proofInducedMapSingleValued": ("NBGQuotients.proofInducedMapSingleValued", "mk", "Induced quotient map single-valued: isEquivRelOn(A, R) -> respects(F, R) -> isSingleValued(F_bar)"),
    "proofInducedMapTotal": ("NBGQuotients.proofInducedMapTotal", "mk", "Induced quotient map total: isTotalRel(A, F) -> isTotalRel(A/R, F_bar)"),
    "proofInducedMapIsClassMap": ("NBGQuotients.proofInducedMapIsClassMap", "mk", "Induced quotient map is class map: isClassMap(A/R, B, F_bar)"),
    "proofInducedMapFactorizationIntro": ("NBGQuotients.proofInducedMapFactorizationIntro", "mk", "Fundamental homomorphism factorization intro: [x, y]_D in F -> [x, y]_D in (F_bar o pi_R)"),
    "proofInducedMapFactorizationElim": ("NBGQuotients.proofInducedMapFactorizationElim", "mk", "Fundamental homomorphism factorization elim: [x, y]_D in (F_bar o pi_R) implies [x, y]_D in F"),
    # NBGOrders (TKT-041, TKT-042, TKT-043)
    "proofPartialOrderRelBetween": ("NBGOrders.proofPartialOrderRelBetween", "mk", "Partial order is relation between A and A"),
    "proofPartialOrderRefl": ("NBGOrders.proofPartialOrderRefl", "mk", "Partial order reflexivity on domain class A"),
    "proofPartialOrderAntisym": ("NBGOrders.proofPartialOrderAntisym", "mk", "Partial order antisymmetry"),
    "proofPartialOrderTrans": ("NBGOrders.proofPartialOrderTrans", "mk", "Partial order transitivity"),
    "proofStrictPartialOrderIrrefl": ("NBGOrders.proofStrictPartialOrderIrrefl", "mk", "Strict partial order irreflexivity on domain class A"),
    "proofStrictPartialOrderTrans": ("NBGOrders.proofStrictPartialOrderTrans", "mk", "Strict partial order transitivity"),
    "proofStrictPartialOrderAsym": ("NBGOrders.proofStrictPartialOrderAsym", "mk", "Strict partial order asymmetry"),
    "proofLinearOrderIsPartialOrder": ("NBGOrders.proofLinearOrderIsPartialOrder", "mk", "Linear order is a partial order"),
    "proofLinearOrderTrichotomy": ("NBGOrders.proofLinearOrderTrichotomy", "mk", "Linear order totality and connectedness"),
    "proofChainTotality": ("NBGOrders.proofChainTotality", "mk", "Chain totality on subclass elements"),
    "proofLinearOrderSubclassIsChain": ("NBGOrders.proofLinearOrderSubclassIsChain", "mk", "Subclass of linear order is a chain"),
    "proofLeastIsMinimal": ("NBGOrders.proofLeastIsMinimal", "mk", "Least element is a minimal element"),
    "proofGreatestIsMaximal": ("NBGOrders.proofGreatestIsMaximal", "mk", "Greatest element is a maximal element"),
    "proofLeastUnique": ("NBGOrders.proofLeastUnique", "mk", "Least element uniqueness in antisymmetric order"),
    "proofGreatestUnique": ("NBGOrders.proofGreatestUnique", "mk", "Greatest element uniqueness in antisymmetric order"),
    "proofSupremumUnique": ("NBGOrders.proofSupremumUnique", "mk", "Supremum uniqueness in antisymmetric order"),
    "proofInfimumUnique": ("NBGOrders.proofInfimumUnique", "mk", "Infimum uniqueness in antisymmetric order"),
    "proofGreatestIsSupremum": ("NBGOrders.proofGreatestIsSupremum", "mk", "Greatest element of subclass is its supremum"),
    "proofLeastIsInfimum": ("NBGOrders.proofLeastIsInfimum", "mk", "Least element of subclass is its infimum"),
    "proofStrictMinInSubclass": ("NBGOrders.proofStrictMinInSubclass", "mk", "Strict minimal element belongs to subclass"),
    "proofStrictMinNotRel": ("NBGOrders.proofStrictMinNotRel", "mk", "Strict minimal element non-precedence"),
    "proofWellOrderIsStrictLinear": ("NBGOrders.proofWellOrderIsStrictLinear", "mk", "Well-ordering is a strict linear order"),
    "proofWellOrderIsWellFounded": ("NBGOrders.proofWellOrderIsWellFounded", "mk", "Well-ordering is well-founded"),
    "proofWellOrderNonEmptyHasMin": ("NBGOrders.proofWellOrderNonEmptyHasMin", "mk", "Non-empty subclass under well-ordering has minimal element"),
    "proofInitialSegmentMemberIntro": ("NBGOrders.proofInitialSegmentMemberIntro", "mk", "Initial segment membership introduction"),
    "proofInitialSegmentMemberElim": ("NBGOrders.proofInitialSegmentMemberElim", "mk", "Initial segment membership elimination"),
    "proofInitialSegmentIsSubclass": ("NBGOrders.proofInitialSegmentIsSubclass", "mk", "Initial segment is a subclass of domain class"),
    "proofInitialSegmentDownwardClosed": ("NBGOrders.proofInitialSegmentDownwardClosed", "mk", "Initial segment is downward closed under transitive relation"),
    "proofInitialSegmentIrreflSelf": ("NBGOrders.proofInitialSegmentIrreflSelf", "mk", "Element is not in its own initial segment under irreflexive relation"),
    "proofInitialSegmentMonotone": ("NBGOrders.proofInitialSegmentMonotone", "mk", "Initial segment monotonicity under transitive relation"),
    # NBGOrdinals (TKT-044, TKT-045, TKT-046)
    "proofEmptyIsOrdinal": ("NBGOrdinals.proofEmptyIsOrdinal", "mk", "Empty class is a von Neumann ordinal: isOrdinal(0)"),
    "proofSuccPreservesOrdinal": ("NBGOrdinals.proofSuccPreservesOrdinal", "mk", "Successor preserves ordinal: isOrdinal(alpha) -> isOrdinal(Succ(alpha))"),
    "proofOrdinalElementIsOrdinal": ("NBGOrdinals.proofOrdinalElementIsOrdinal", "mk", "Heredity of ordinals: isOrdinal(alpha) -> beta in alpha -> isOrdinal(beta)"),
    "proofOrdinalInterIsOrdinal": ("NBGOrdinals.proofOrdinalInterIsOrdinal", "mk", "Binary intersection of ordinals is an ordinal: isOrdinal(alpha) -> isOrdinal(beta) -> isOrdinal(alpha n beta)"),
    "proofOrdinalUnionSetIsOrdinal": ("NBGOrdinals.proofOrdinalUnionSetIsOrdinal", "mk", "Union of set of ordinals is an ordinal: Set(S) -> (forall x in S. isOrdinal(x)) -> isOrdinal(U S)"),
    "proofOrdinalTrichotomy": ("NBGOrdinals.proofOrdinalTrichotomy", "mk", "Ordinal strict trichotomy: isOrdinal(alpha) -> isOrdinal(beta) -> (alpha in beta \\/ (alpha = beta \\/ beta in alpha))"),
    "proofOrdClassTransitive": ("NBGOrdinals.proofOrdClassTransitive", "mk", "Morse-Kelley class of all ordinals Ord is transitive: isTransitive(mkOrdClass)"),
    "proofOrdClassElementsAreOrdinals": ("NBGOrdinals.proofOrdClassElementsAreOrdinals", "mk", "Elements of Ord are ordinals: alpha in mkOrdClass -> isOrdinal(alpha)"),
    "proofOrdClassInWellOrdered": ("NBGOrdinals.proofOrdClassInWellOrdered", "mk", "Ord is well-ordered by membership: inWellOrdered(mkOrdClass)"),
    "proofBuraliFortiNotSet": ("NBGOrdinals.proofBuraliFortiNotSet", "mk", "Burali-Forti non-sethood: Set(mkOrdClass) -> False"),
    "proofBuraliFortiProperClass": ("NBGOrdinals.proofBuraliFortiProperClass", "mk", "Burali-Forti proper class: ProperClass(mkOrdClass)"),
    "proofOrdinalCases": ("NBGOrdinals.proofOrdinalCases", "mk", "Ordinal classification cases: isOrdinal(alpha) -> isZeroOrd(alpha) \\/ (isSuccOrd(alpha) \\/ isLimitOrd(alpha))"),
    "proofTransfiniteInductionSchema": ("NBGOrdinals.proofTransfiniteInductionSchema", "mk", "Transfinite induction schema on Ord"),
    "proofTransfiniteRecUniqueness": ("NBGOrdinals.proofTransfiniteRecUniqueness", "mk", "Transfinite recursion solution uniqueness"),
    # NBGOrdinals Ordinal Addition (TKT-047)
    "proofOrdAddZeroRight": ("NBGOrdinals.proofOrdAddZeroRight", "mk", "Ordinal addition right zero clause: isOrdinal(alpha) implies mkOrdAdd(alpha, 0) = alpha"),
    "proofOrdAddZeroLeft": ("NBGOrdinals.proofOrdAddZeroLeft", "mk", "Ordinal addition left zero clause: isOrdinal(alpha) implies mkOrdAdd(0, alpha) = alpha"),
    "proofOrdAddSuccRight": ("NBGOrdinals.proofOrdAddSuccRight", "mk", "Ordinal addition right successor clause: isOrdinal(alpha) implies isOrdinal(beta) implies mkOrdAdd(alpha, Succ(beta)) = Succ(mkOrdAdd(alpha, beta))"),
    "proofOrdAddLimitRight": ("NBGOrdinals.proofOrdAddLimitRight", "mk", "Ordinal addition right limit clause: isOrdinal(alpha) implies isLimitOrd(lambda) implies mkOrdAdd(alpha, lambda) = U (mkImage(mkOrdAddCurried(alpha), lambda))"),
    "proofOrdAddIsOrdinal": ("NBGOrdinals.proofOrdAddIsOrdinal", "mk", "Ordinal addition preserves ordinality: isOrdinal(alpha) implies isOrdinal(beta) implies isOrdinal(mkOrdAdd(alpha, beta))"),
    "proofOrdAddAssociative": ("NBGOrdinals.proofOrdAddAssociative", "mk", "Ordinal addition is associative: isOrdinal(alpha) implies isOrdinal(beta) implies isOrdinal(gamma) implies mkOrdAdd(alpha, mkOrdAdd(beta, gamma)) = mkOrdAdd(mkOrdAdd(alpha, beta), gamma)"),
    "proofOrdAddStrictMonotoneRight": ("NBGOrdinals.proofOrdAddStrictMonotoneRight", "mk", "Ordinal addition strict right monotonicity: beta in gamma implies mkOrdAdd(alpha, beta) in mkOrdAdd(alpha, gamma)"),
    "proofOrdAddWeakMonotoneLeft": ("NBGOrdinals.proofOrdAddWeakMonotoneLeft", "mk", "Ordinal addition weak left monotonicity: alpha <= beta implies mkOrdAdd(alpha, gamma) <= mkOrdAdd(beta, gamma)"),
    "proofOrdAddNonCommutative": ("NBGOrdinals.proofOrdAddNonCommutative", "mk", "Ordinal addition non-commutativity: 1 + omega = omega and omega + 1 != omega"),
    # NBGOrdinals Ordinal Multiplication (TKT-048)
    "proofOrdMulZeroRight": ("NBGOrdinals.proofOrdMulZeroRight", "mk", "Ordinal multiplication right zero clause: isOrdinal(alpha) implies mkOrdMul(alpha, 0) = 0"),
    "proofOrdMulZeroLeft": ("NBGOrdinals.proofOrdMulZeroLeft", "mk", "Ordinal multiplication left zero clause: isOrdinal(alpha) implies mkOrdMul(0, alpha) = 0"),
    "proofOrdMulOneRight": ("NBGOrdinals.proofOrdMulOneRight", "mk", "Ordinal multiplication right one clause: isOrdinal(alpha) implies mkOrdMul(alpha, 1) = alpha"),
    "proofOrdMulOneLeft": ("NBGOrdinals.proofOrdMulOneLeft", "mk", "Ordinal multiplication left one clause: isOrdinal(alpha) implies mkOrdMul(1, alpha) = alpha"),
    "proofOrdMulSuccRight": ("NBGOrdinals.proofOrdMulSuccRight", "mk", "Ordinal multiplication right successor clause: mkOrdMul(alpha, Succ(beta)) = mkOrdAdd(mkOrdMul(alpha, beta), alpha)"),
    "proofOrdMulLimitRight": ("NBGOrdinals.proofOrdMulLimitRight", "mk", "Ordinal multiplication right limit clause: mkOrdMul(alpha, lambda) = U (mkImage(mkOrdMulCurried(alpha), lambda))"),
    "proofOrdMulIsOrdinal": ("NBGOrdinals.proofOrdMulIsOrdinal", "mk", "Ordinal multiplication preserves ordinality: isOrdinal(alpha) implies isOrdinal(beta) implies isOrdinal(mkOrdMul(alpha, beta))"),
    "proofOrdMulAssociative": ("NBGOrdinals.proofOrdMulAssociative", "mk", "Ordinal multiplication is associative: mkOrdMul(alpha, mkOrdMul(beta, gamma)) = mkOrdMul(mkOrdMul(alpha, beta), gamma)"),
    "proofOrdMulLeftDistributive": ("NBGOrdinals.proofOrdMulLeftDistributive", "mk", "Ordinal multiplication left distributivity over addition: alpha * (beta + gamma) = (alpha * beta) + (alpha * gamma)"),
    "proofOrdMulDistributiveLeft": ("NBGOrdinals.proofOrdMulDistributiveLeft", "mk", "Ordinal multiplication left distributivity alias: alpha * (beta + gamma) = (alpha * beta) + (alpha * gamma)"),
    "proofOrdMulRightNonDistributive": ("NBGOrdinals.proofOrdMulRightNonDistributive", "mk", "Failure of right distributivity: (1 + 1) * omega != (1 * omega) + (1 * omega)"),
    "proofOrdMulStrictMonotoneRight": ("NBGOrdinals.proofOrdMulStrictMonotoneRight", "mk", "Ordinal multiplication strict right monotonicity: 0 in alpha implies beta in gamma implies alpha * beta in alpha * gamma"),
    # NBGOrdinals Ordinal Exponentiation and Normal Functions (TKT-049)
    "proofOrdExpZeroRight": ("NBGOrdinals.proofOrdExpZeroRight", "mk", "Ordinal exponentiation right zero clause: isOrdinal(alpha) implies mkOrdExp(alpha, 0) = 1"),
    "proofOrdExpSuccRight": ("NBGOrdinals.proofOrdExpSuccRight", "mk", "Ordinal exponentiation right successor clause: mkOrdExp(alpha, Succ(beta)) = mkOrdMul(mkOrdExp(alpha, beta), alpha)"),
    "proofOrdExpLimitRight": ("NBGOrdinals.proofOrdExpLimitRight", "mk", "Ordinal exponentiation right limit clause: mkOrdExp(alpha, lambda) = U (mkImage(mkOrdExpCurried(alpha), lambda))"),
    "proofOrdExpIsOrdinal": ("NBGOrdinals.proofOrdExpIsOrdinal", "mk", "Ordinal exponentiation preserves ordinality: isOrdinal(alpha) implies isOrdinal(beta) implies isOrdinal(mkOrdExp(alpha, beta))"),
    "proofOrdExpAddExponent": ("NBGOrdinals.proofOrdExpAddExponent", "mk", "Ordinal exponentiation addition law: alpha^(beta + gamma) = (alpha^beta) * (alpha^gamma)"),
    "proofOrdExpMulExponent": ("NBGOrdinals.proofOrdExpMulExponent", "mk", "Ordinal exponentiation multiplication law: alpha^(beta * gamma) = (alpha^beta)^gamma"),
    "proofOrdExpNormal": ("NBGOrdinals.proofOrdExpNormal", "mk", "Ordinal exponentiation with base >= 2 is a normal function: isNormalFunction(mkOrdExpCurried(alpha))"),
    "proofNormalFunctionMonotone": ("NBGOrdinals.proofNormalFunctionMonotone", "mk", "Normal function weak inflation monotonicity: alpha <= F(alpha)"),
    "proofNormalFunctionFixedPoint": ("NBGOrdinals.proofNormalFunctionFixedPoint", "mk", "Veblen fixed point lemma: every normal function on Ord has arbitrarily large fixed points"),
    "proofOrdExpStrictMonotoneRight": ("NBGOrdinals.proofOrdExpStrictMonotoneRight", "mk", "Ordinal exponentiation strict right monotonicity: 1 in alpha implies beta in gamma implies alpha^beta in alpha^gamma"),
}

STAGE3_SCHEMAS: Dict[str, Tuple[str, str]] = {
    "separation_russell": (
        'NBGQuatStage3.instantiateSeparationRussellProof {ambient} (NBGCompiler.FVar "A")',
        "Separation-Russell schema: ~(Set(R_A) /\\ R_A in A) where R_A = {x in A | x notin x}",
    ),
    "lem": (
        'NBGQuatStage3.instantiateLEMSchema {ambient} (NBGCompiler.TSet (NBGCompiler.FVar "A"))',
        "Quoted Law of Excluded Middle schema: << [[P]] \\/ ([[P]] -> _|_) >>",
    ),
    "contraposition": (
        'NBGQuatStage3.instantiateContrapositionSchema {ambient} (NBGCompiler.TSet (NBGCompiler.FVar "A")) (NBGCompiler.TSet (NBGCompiler.FVar "B"))',
        "Quoted Contraposition schema: << ([[A]] -> [[B]]) -> ((~[[B]]) -> (~[[A]])) >>",
    ),
    "binary_inter": (
        'NBGQuatStage3.instantiateBinaryInterSchema {ambient} (NBGCompiler.FVar "A") (NBGCompiler.FVar "B") (NBGCompiler.FVar "z")',
        "Quoted Binary Intersection Commutativity schema: << [[z]] in ([[A]] n [[B]]) -> [[z]] in ([[B]] n [[A]]) >>",
    ),
    "eq_refl": (
        'NBGQuatExt.instantiateEqReflSchema {ambient} (NBGCompiler.FVar "x")',
        "Quoted Equality Reflexivity schema: << [[t]] = [[t]] >>",
    ),
    "eq_sym": (
        'NBGQuatExt.instantiateEqSymSchema {ambient} (NBGCompiler.FVar "x") (NBGCompiler.FVar "y")',
        "Quoted Equality Symmetry schema: << [[t1]] = [[t2]] -> [[t2]] = [[t1]] >>",
    ),
    "syllogism": (
        'NBGQuatExt.instantiateSyllogismSchema {ambient} (NBGCompiler.TSet (NBGCompiler.FVar "A")) (NBGCompiler.TSet (NBGCompiler.FVar "B")) (NBGCompiler.TSet (NBGCompiler.FVar "C"))',
        "Quoted Hypothetical Syllogism schema: << ([[A]] -> [[B]]) -> (([[B]] -> [[C]]) -> ([[A]] -> [[C]])) >>",
    ),
}


def find_poly_binary() -> str:
    from tools.run_ml_safe import get_poly_bin
    binary = get_poly_bin()
    if binary:
        return binary
    raise RuntimeError("Poly/ML binary ('poly') not found on PATH or /botworkspace/installed/poly")


def build_nbg_load_preamble() -> str:
    modules = [
        "shared/libs/unicodedefs.ML",
        "shared/libs/system_names.ML",
        "mktd3/kernel/dependent_syntax.ML",
        "mktd3/kernel/dependent_eval.ML",
        "mktd3/kernel/dependent_typechecker.ML",
        "mktd3/library/verified_theorems.ML",
        "mktd2/mktd2_classification.ML",
        "mktd3/nbg/nbg_compiler.ML",
        "mktd3/nbg/nbg_tactics.ML",
        "mktd3/nbg/nbg_set_algebra.ML",
        "mktd3/nbg/nbg_quat_stage3.ML",
        "mktd3/nbg/nbg_surface_compiler.ML",
        "mktd3/nbg/nbg_functions.ML",
        "mktd3/nbg/nbg_relational_algebra.ML",
        "mktd3/nbg/nbg_function_spaces.ML",
        "mktd3/nbg/nbg_power_theorems.ML",
        "mktd3/nbg/nbg_quotients.ML",
        "mktd3/nbg/nbg_orders.ML",
        "mktd3/nbg/nbg_regularity.ML",
        "mktd3/nbg/nbg_choice_theorems.ML",
        "mktd3/nbg/nbg_limitation_of_size.ML",
        "mktd3/nbg/nbg_ordinal_properties.ML",
        "mktd3/nbg/nbg_ordinals.ML",
        "mktd3/nbg/nbg_quat_ext.ML",
        "mktd3/nbg/nbg_kernel_bridge.ML",
    ]
    lines = []
    for m in modules:
        full_path = os.path.join(PROGRAM_DIR, m)
        lines.append(f"PolyML.use {sml_string(full_path)};")
    return "\n".join(lines)


def run_polyml(sml_code: str, timeout: int = 100, heap: int = 1500) -> Tuple[int, str, str]:
    marker = "OBELISK_RUN_COMPLETE_" + secrets.token_hex(16)
    full_script = sml_code + f'\nval _ = print "\\n{marker}\\n";\nval _ = OS.Process.exit OS.Process.success;\n'
    try:
        poly_bin = find_poly_binary()
        proc = subprocess.run(
            [poly_bin, "-q", "--error-exit", "--maxheap", str(heap)],
            input=full_script,
            text=True,
            capture_output=True,
            timeout=timeout,
            cwd=REPO_DIR,
        )
    except subprocess.TimeoutExpired:
        return 124, "", f"Poly/ML exceeded the {timeout}-second time limit."
    except (OSError, RuntimeError) as exc:
        return 1, "", str(exc)
    # [WHY] A loaded file can exit successfully before the requested checks run.
    # Exit status alone is not evidence that verification reached its end.
    if proc.returncode == 0 and marker not in proc.stdout.splitlines():
        return 1, proc.stdout, "Poly/ML exited before verification completed."
    out = "\n".join(line for line in proc.stdout.splitlines() if line != marker)
    return proc.returncode, out, proc.stderr


def cmd_list(category: str = "all", as_json: bool = False) -> int:
    data = {
        "nbg_propositions_as_types": [
            {"name": k, "stage": v[1], "description": v[2]}
            for k, v in NBG_THEOREM_INDEX.items()
        ],
        "stage3_quotation_schemas": [
            {"name": k, "description": v[1]}
            for k, v in STAGE3_SCHEMAS.items()
        ],
        "surface_files": [
            f for f in sorted(os.listdir(EXAMPLES_DIR)) if f.endswith((".mktd3", ".odl"))
        ] if os.path.isdir(EXAMPLES_DIR) else [],
    }
    if as_json:
        print(json.dumps(data, indent=2))
        return 0

    print("=" * 76)
    print("  OBELISK PROOF ASSISTANT & 3-STAGE NBG COMPILER — THEOREM INDEX")
    print("=" * 76)
    if category in ("all", "nbg"):
        print(f"\n[Stage I & II: NBG / MK Propositions-as-Types Theorems ({len(NBG_THEOREM_INDEX)})]")
        for idx, (name, (_, stage, desc)) in enumerate(NBG_THEOREM_INDEX.items(), start=1):
            print(f"  {idx:2d}. {name:<28} [{stage.upper():<3}]  {desc}")
    if category in ("all", "stage3"):
        print(f"\n[Stage III: Staged Quotation & Antiquotation Schemas ({len(STAGE3_SCHEMAS)})]")
        for idx, (name, (_, desc)) in enumerate(STAGE3_SCHEMAS.items(), start=1):
            print(f"  {idx:2d}. {name:<28} [TARSKI] {desc}")
    if category in ("all", "mk", "ordinals"):
        print("\n[Dependent MK & Ordinal Arithmetic Suites]")
        # [WHY] no hand-written counts (AGENTS.md section 1): they went stale; the generated
        # report obeliskproofassistant.github.io/generated/theory_db.json has the numbers.
        print("  - program/mktd3/library/verified_theorems.ML : MKTD3 records (Morse-Kelley, Dunaev pairs)")
        print("  - program/mktd3/theories/ordinal_arithmetic.mktd3 : sum, product and power of ordinals")
        print("  - examples/nbg_verified_programs.mktd3 : surface .mktd3 theorem programs")
        print("  Counts: obeliskproofassistant.github.io/generated/theory_db.json")
    return 0


def check_mktd3_record(name, stage, normalize, show_term, as_json) -> Optional[int]:
    """Return None only when the checked record index has no such name."""
    sml_code = f"""
    PolyML.use {sml_string(os.path.join(PROGRAM_DIR, 'shared', 'libs', 'unicodedefs.ML'))};
    PolyML.use {sml_string(os.path.join(PROGRAM_DIR, 'shared', 'libs', 'system_names.ML'))};
    PolyML.use {sml_string(os.path.join(PROGRAM_DIR, 'mktd3/kernel/dependent_syntax.ML'))};
    PolyML.use {sml_string(os.path.join(PROGRAM_DIR, 'mktd3/kernel/dependent_eval.ML'))};
    PolyML.use {sml_string(os.path.join(PROGRAM_DIR, 'mktd3/kernel/dependent_typechecker.ML'))};
    PolyML.use {sml_string(os.path.join(PROGRAM_DIR, 'mktd3/library/verified_theorems.ML'))};
    open DependentSyntax;
    open DependentTypeChecker;
    open VerifiedTheorems;
    val entry = List.find (fn (th: TheoremRecord) => #name th = {sml_string(name)}) allTheorems;
    val _ =
      case entry of
        SOME th =>
          (case verifyTheorem th of
             Verified {{name, statement, program, ...}} =>
               (print ("OBELISK_MK_VERIFIED=" ^ name ^ "\\n");
                print ("FORMULA=" ^ termToString statement ^ "\\n");
                print ("KIND=" ^ proofKindName (proofKind th) ^ "\\n");
                print ("PROOF=" ^ termToString program ^ "\\n");
                if {"true" if normalize else "false"} then
                  let val normal = DependentEval.normalizeFuel 20000 [] program
                      val _ = check globalTheoremContext normal statement
                  in print ("NORMAL=" ^ termToString normal ^ "\\n") end
                else ())
           | VerificationFailed {{error, ...}} => raise Fail error)
      | NONE => print "OBELISK_MK_UNKNOWN\\n";
    """
    rc, out, err = run_polyml(sml_code)
    if rc:
        print(f"Verification failed for '{name}':\n{out}\n{err}", file=sys.stderr)
        return rc
    fields = dict(line.split("=", 1) for line in out.splitlines() if "=" in line)
    if fields.get("OBELISK_MK_VERIFIED") == name:
        required = {"FORMULA", "KIND", "PROOF"}
        if normalize:
            required.add("NORMAL")
        if not required.issubset(fields):
            print(f"Incomplete verification report for '{name}'", file=sys.stderr)
            return 1
        if stage:
            print("--stage applies to NBG surface theorems", file=sys.stderr)
            return 2
        record = {"theorem": name, "status": "PASS", "checker": "DependentTypeChecker",
                  "formula": fields["FORMULA"], "proof_kind": fields["KIND"]}
        if show_term or as_json:
            record["proof_term"] = fields["PROOF"]
        if normalize:
            record.update(normalized_term=fields["NORMAL"], subject_reduction=True)
        if as_json:
            print(json.dumps(record, indent=2))
        else:
            print(f"[VERIFIED] {name} ({record['proof_kind']}) : {record['formula']}")
            if show_term:
                print(f"Proof term: {record['proof_term']}")
            if normalize:
                print(f"Checked normal form: {record['normalized_term']}")
        return 0

    if "OBELISK_MK_UNKNOWN" not in out.splitlines():
        print(f"Incomplete verification report for '{name}'", file=sys.stderr)
        return 1
    return None


def cmd_theorem(
    name: str,
    stage: Optional[str] = None,
    normalize: bool = False,
    show_term: bool = False,
    as_json: bool = False,
    exact: bool = False,
) -> int:
    if name not in NBG_THEOREM_INDEX:
        status = check_mktd3_record(name, stage, normalize, show_term, as_json)
        if status is not None:
            return status
        resolved, suggestions = resolve_theorem_name(name)
        if resolved and not exact:
            if not as_json:
                print(f"Notice: Resolved theorem query '{name}' -> '{resolved}'.")
            name = resolved
        else:
            if resolved:
                suggestions = [resolved]
            print(f"Unknown theorem '{name}'.", file=sys.stderr)
            if suggestions:
                print("Did you mean: " + ", ".join(suggestions) + "?", file=sys.stderr)
            return 1

    sml_expr, default_stage, desc = NBG_THEOREM_INDEX[name]
    eff_stage = stage or default_stage
    sml_theory = STAGE_TO_SML.get(eff_stage.lower(), "NBG_Predicative")
    preamble = build_nbg_load_preamble()
    sml_code = f"""
    {preamble}
    open NBGCompiler;
    val prf = {sml_expr};
    val ty = typeCheckWithTheory {sml_theory} [] prf;
    val normPrf = normalizeExpr prf;
    val normTy = typeCheckWithTheory {sml_theory} [] normPrf;
    val _ = case NBGKernelBridge.elaborateAndCheck ({sml_string(name)}, {sml_theory}, prf) of
              NONE => ()
            | SOME msg => raise Fail ("MKTD3 kernel rejected proof: " ^ msg);
    val _ = case NBGKernelBridge.elaborateExpectedWith [] ({sml_string(name)}, {sml_theory}, ty, normPrf) of
              (_, NONE) => ()
            | (_, SOME msg) => raise Fail ("MKTD3 kernel rejected normalized proof: " ^ msg);
    val srOk = convType (ty, normTy);
    val _ = if srOk then () else raise Fail "Subject reduction failed";
    val _ = print ("OBELISK_THM_NAME=" ^ "{name}\\n");
    val _ = print ("OBELISK_STAGE=" ^ "{sml_theory}\\n");
    val _ = print ("OBELISK_FORMULA=" ^ typeToString ty ^ "\\n");
    val _ = print ("OBELISK_RAW_SIZE=" ^ Int.toString (proofSize prf) ^ "\\n");
    val _ = print ("OBELISK_NORM_SIZE=" ^ Int.toString (proofSize normPrf) ^ "\\n");
    val _ = print ("OBELISK_PROOF_TERM=" ^ exprToString prf ^ "\\n");
    val _ = print ("OBELISK_NORM_TERM=" ^ exprToString normPrf ^ "\\n");
    """
    rc, out, err = run_polyml(sml_code)
    if rc != 0:
        sys.stderr.write(f"[ERROR] Verification failed for theorem '{name}':\n{out}\n{err}\n")
        return 1
    kv: Dict[str, str] = {}
    for line in out.splitlines():
        if line.startswith("OBELISK_") and "=" in line:
            k, v = line.split("=", 1)
            kv[k] = v
    required = ("OBELISK_THM_NAME", "OBELISK_STAGE", "OBELISK_FORMULA", "OBELISK_RAW_SIZE",
                "OBELISK_NORM_SIZE", "OBELISK_PROOF_TERM", "OBELISK_NORM_TERM")
    if any(not kv.get(key) for key in required) or kv["OBELISK_THM_NAME"] != name:
        print(f"Incomplete verification report for '{name}'", file=sys.stderr)
        return 1
    if as_json:
        print(json.dumps({
            "theorem": kv["OBELISK_THM_NAME"],
            "description": desc,
            "stage": kv["OBELISK_STAGE"],
            "formula": kv["OBELISK_FORMULA"],
            "raw_size": int(kv["OBELISK_RAW_SIZE"]),
            "normalized_size": int(kv["OBELISK_NORM_SIZE"]),
            "proof_term": kv["OBELISK_PROOF_TERM"],
            "normalized_term": kv["OBELISK_NORM_TERM"],
            "subject_reduction": True,
            "checker": "DependentTypeChecker",
        }, indent=2))
        return 0

    print(f"[VERIFIED] Theorem : {name}")
    print(f"  Description      : {desc}")
    print(f"  Theory Stage     : {kv['OBELISK_STAGE']}")
    print(f"  Formula (Type)   : {kv['OBELISK_FORMULA']}")
    print(f"  Proof AST Size   : {kv['OBELISK_RAW_SIZE']} nodes (normalized: {kv['OBELISK_NORM_SIZE']} nodes, subject reduction: PASS)")
    if show_term or not normalize:
        print(f"  Proof Program    : {kv['OBELISK_PROOF_TERM']}")
    if normalize:
        print(f"  Normalized Term  : {kv['OBELISK_NORM_TERM']}")
    return 0


def run_odl(source, mode, arguments, **options):
    runner = ["bash", os.path.join(TOOLS_DIR, "run_odl.sh"), "--" + mode, source, *arguments]
    return subprocess.run(runner, env=dict(os.environ, POLY_BIN=os.path.abspath(find_poly_binary())), **options)


def check_odl(source, as_json):
    try:
        result = run_odl(source, "check", [], capture_output=True, text=True, timeout=100)
    except subprocess.TimeoutExpired:
        print("ODL checking exceeded the 20-second time limit", file=sys.stderr)
        return 124
    except (OSError, RuntimeError) as error:
        print(f"ODL check: {error}", file=sys.stderr)
        return 1
    lines = result.stdout.splitlines()
    if result.returncode or not lines or lines[-1] != "ODL_COMPILE_PASS":
        print(f"ODL check failed for {source}: {result.stderr or result.stdout}", file=sys.stderr)
        return 1
    declarations = []
    for line in lines[:-1]:
        if not line.startswith("ODL_DECL=") or "|" not in line:
            print("Incomplete ODL declaration report", file=sys.stderr)
            return 1
        name, ty = line[len("ODL_DECL="):].split("|", 1)
        declarations.append({"name": name, "type": ty})
    if as_json:
        print(json.dumps({"file": source, "status": "PASS", "checker": "DependentTypeChecker",
                          "count": len(declarations), "declarations": declarations}, indent=2))
    else:
        print(f"[PASS] Checked '{source}' ({len(declarations)} declarations).")
    return 0


def native_program(work: str, source: str) -> str:
    """Compile the SML file `source` of the directory `work`, which defines main, to an executable there."""
    compiler = shutil.which(os.environ.get("POLYC_BIN") or "polyc")
    if compiler is None:
        raise FileNotFoundError("native compilation requires polyc (or POLYC_BIN)")
    linker = os.environ.get("CXX") or "gcc"
    if shutil.which(linker) is None:
        raise FileNotFoundError(f"native compilation requires a C compiler: polyc links with {linker}")
    subprocess.run([os.path.abspath(compiler), "-o", "program", source], cwd=work, check=True)
    return os.path.join(work, "program")


def cmd_odl_entry(target, entry, operation, arguments=(), output=None):
    source = resolve_file_path(target)
    if not source or not source.endswith(".odl"):
        print(f"Expected an existing .odl source file: {target}", file=sys.stderr)
        return 2
    mode = "extract-sml" if operation == "extract" else operation
    names = [] if entry is None else [entry]
    try:
        if output is None:
            return run_odl(source, mode, names + list(arguments)).returncode
        destination = os.path.abspath(output)
        if os.path.exists(destination) and os.path.samefile(source, destination):
            print("Output would overwrite the ODL source", file=sys.stderr)
            return 2
        # The artifact is installed only after its last writer succeeds.
        with tempfile.TemporaryDirectory(dir=os.path.dirname(destination)) as work:
            artifact = os.path.join(work, "entry.sml")
            with open(artifact, "wb") as stream:
                status = run_odl(source, mode, names, stdout=stream).returncode
            if status:
                return status
            if mode == "compile-program":
                artifact = native_program(work, "entry.sml")
            os.replace(artifact, destination)
        return 0
    except (OSError, RuntimeError, subprocess.CalledProcessError) as error:
        print(f"ODL {operation}: {error}", file=sys.stderr)
        return 1


def cmd_odl_compile(target, entry=None, language="sml", output=None):
    """Compile an ODL module, or what one entry needs, with program/mktd3/compiler/compiler_driver.ML."""
    extension = os.path.splitext(output)[1] if output else ".sml"
    if extension == ".cml":
        language = "cakeml"
    elif extension not in (".sml", ".ML"):
        if entry is None or language != "sml":
            print("An executable needs an entry name and the target sml", file=sys.stderr)
            return 2
        return cmd_odl_entry(target, entry, "compile-program", output=output)
    return cmd_odl_entry(target, entry, "compile-" + language, output=output)


def cmd_strict(names) -> int:
    """#8231: the MKTD2 membership of library records (program/mktd2/mktd2_classification.ML)."""
    modules = ["shared/libs/unicodedefs.ML", "shared/libs/system_names.ML", "mktd3/kernel/dependent_syntax.ML", "mktd3/kernel/dependent_eval.ML",
               "mktd3/kernel/dependent_typechecker.ML", "mktd3/library/verified_theorems.ML", "mktd2/mktd2_classification.ML"]
    uses = "\n".join(f"PolyML.use {sml_string(os.path.join(PROGRAM_DIR, m))};" for m in modules)
    queries = "\n".join(f"val _ = show {sml_string(n)};" for n in names)
    sml_code = f"""
    {uses}
    fun show n =
      print ("STRICT_RECORD=" ^ n ^ "|" ^
        (case MKTD2Classification.membershipOf n of
           NONE => "unknown record"
         | SOME MKTD2Classification.Strict => nameMKTD2
         | SOME MKTD2Classification.Schema => nameMKTD2 ^ " schema"
         | SOME (MKTD2Classification.MKTD3Only why) => nameMKTD3 ^ " only: " ^ why) ^ "\\n");
    {queries}
    """
    rc, out, err = run_polyml(sml_code, timeout=90)
    if rc != 0:
        sys.stderr.write(f"[ERROR] strict check failed:\n{out}\n{err}\n")
        return 1
    worst = 0
    for line in out.splitlines():
        if line.startswith("STRICT_RECORD="):
            name, verdict = line.split("=", 1)[1].split("|", 1)
            print(f"{name:<36} {verdict}")
            if not verdict.startswith("MKTD2"):
                worst = 1
    return worst


def obt_check(texts: List[str], timeout: int, heap: int = 1500) -> Optional[List[dict]]:
    """The verdicts of program/obt/obt_files.ML on the last of the texts, after those it uses; None if the check did not end."""
    with tempfile.TemporaryDirectory() as tmp:
        paths = []
        for i, text in enumerate(texts):
            paths.append(os.path.join(tmp, f"{i}.obt"))
            with open(paths[-1], "w", encoding="utf-8") as f:
                f.write(text)
        rc, out, err = run_polyml(f"""
        PolyML.use {sml_string(os.path.join(PROGRAM_DIR, "obt/obt_checker.ML"))};
        PolyML.use {sml_string(os.path.join(PROGRAM_DIR, "obt/obt_files.ML"))};
        val verdicts =
          let fun text path = let val file = TextIO.openIn path in TextIO.inputAll file before TextIO.closeIn file end
          in ObtFiles.check (List.map text [{", ".join(sml_string(p) for p in paths[:-1])}], text {sml_string(paths[-1])}) end
          handle ObtChecker.ObtError m => [{{ block = "file", part = "syntax", kind = "file", problem = SOME m }}];
        val _ = List.app (fn {{ block, part, kind, problem }} =>
          print ("OBT_VERDICT=" ^ String.toString (kind ^ "|" ^ block ^ "|" ^ part ^ "|" ^ getOpt (problem, "")) ^ "\\n")) verdicts;
        print "OBT_DONE\\n";
        """, timeout=timeout, heap=heap)
    lines = out.splitlines()
    if rc != 0 or "OBT_DONE" not in lines:
        sys.stderr.write(f"[COMPILE ERROR] the check did not end:\n{out[-3000:]}\n{err}\n")
        return None
    blocks = []
    for line in lines:
        if line.startswith("OBT_VERDICT="):
            kind, block, part, problem = line.split("=", 1)[1].split("|", 3)
            blocks.append({"block": block, "part": part, "kind": kind, "problem": problem or None})
    return blocks


def obt_verdicts(abs_path: str, timeout: int = 110, heap: int = 1500, fresh: bool = False,
                 files: Optional[theory_files.Files] = None, recheck: bool = True) -> Optional[List[dict]]:
    """The verdict on each block of a theory file; None if a check did not end. The files it uses are
    checked first, unless their verdicts are remembered; `recheck`: the file itself is checked in any case;
    `fresh`: only the verdicts that `files` has seen checked count."""
    files = files or theory_files.Files()

    def refused(message):
        return [{"block": "file", "part": "use", "kind": "file", "problem": message}]
    try:
        order = files.closure(abs_path)
        for path in order:
            key = files.key(path)
            again = key not in files.checked if fresh else recheck and path == order[-1]
            blocks = None if again else theory_files.remembered(key)
            if blocks is None:
                blocks = obt_check([files.texts[p] for p in files.closure(path)], timeout, heap)
                if blocks is None:
                    sys.stderr.write(f"'{path}' was not checked\n")
                    return None
                theory_files.remember(key, blocks)
                files.checked.add(key)
            failed = [b for b in blocks if b["problem"]]
            if failed and path != order[-1]:
                return refused(f"it uses {os.path.relpath(path, os.path.dirname(order[-1]))}, where {failed[0]['block']} is rejected: {failed[0]['problem']}")
        return blocks
    except theory_files.UseError as e:
        return refused(str(e))


def check_obt(abs_path: str, as_json: bool = False) -> int:
    """Check a theory file by its own rules."""
    blocks = obt_verdicts(abs_path)
    if blocks is None:
        return 1
    failed = [b for b in blocks if b["problem"]]
    status = "FAIL" if failed else "PASS"
    if as_json:
        print(json.dumps({"file": abs_path, "status": status, "checker": "ObtChecker", "blocks": blocks}, indent=2))
    else:
        def accepted(kind):
            return sum(b["kind"] == kind and not b["problem"] for b in blocks)
        defined = f"{accepted('definition')} abbreviations defined, " if accepted('definition') else ""
        print(f"[{status}] '{abs_path}': {accepted('rule')} rules assumed, {defined}"
              f"{accepted('theorem')} theorems proved from them, {len(failed)} rejected")
        marks = {"theorem": "proved", "definition": "defined", "rule": "assumed"}
        for b in blocks:
            mark = "rejected" if b["problem"] else marks[b["kind"]]
            print(f"  {mark:<9} {b['block']}" + (f" {b['part']}" if b["kind"] == "rule" else "")
                  + (f": {b['problem']}" if b["problem"] else ""))
    return 1 if failed else 0


def cmd_extract_obt(target: str, name: Optional[str], output: Optional[str], quiet: bool = False) -> int:
    """Write a theory file that the checker accepts as an SML program (program/obt/obt_extract.ML);
    with NAME, compute the closed term NAME with it and print the value."""
    abs_path = resolve_file_path(target)
    if not abs_path:
        print(f"obelisk extract: no such file: {target}", file=sys.stderr)
        return 2
    blocks = obt_verdicts(abs_path)
    if blocks is None:
        return 1
    failed = [b for b in blocks if b["problem"]]
    if failed:
        print(f"obelisk extract: the checker rejects {len(failed)} blocks of '{abs_path}'; nothing is extracted", file=sys.stderr)
        return 1
    out_path = os.path.abspath(output) if output else os.path.join(tempfile.mkdtemp(), "extracted.sml")
    files = theory_files.Files()
    texts = ", ".join(sml_string(files.texts[p]) for p in files.closure(abs_path))
    terms = f'[({sml_string(name)}, ObtChecker.Sym ({sml_string(name)}, []))]' if name else "[]"
    rc, out, err = run_polyml(f"""
    PolyML.use {sml_string(os.path.join(PROGRAM_DIR, "obt/obt_checker.ML"))};
    PolyML.use {sml_string(os.path.join(PROGRAM_DIR, "obt/obt_files.ML"))};
    PolyML.use {sml_string(os.path.join(PROGRAM_DIR, "obt/obt_runtime.ML"))};
    PolyML.use {sml_string(os.path.join(PROGRAM_DIR, "obt/obt_extract.ML"))};
    val _ =
      let val code = ObtExtract.program "Extracted" (List.concat (ObtFiles.readAll [{texts}])) {terms}
          val out = TextIO.openOut {sml_string(out_path)}
      in TextIO.output (out, code); TextIO.closeOut out; print "OBT_EXTRACTED\\n" end
      handle ObtExtract.ExtractError m => print ("OBT_EXTRACT_ERROR=" ^ m ^ "\\n");
    PolyML.use {sml_string(out_path)};
    val _ = List.app (fn (l, v) => print ("OBT_VALUE=" ^ l ^ " = " ^ ObtRuntime.show (v ()) ^ "\\n")) Extracted.values
      handle ObtRuntime.Stuck m => print ("OBT_STUCK=" ^ m ^ "\\n");
    """, timeout=110)
    lines = out.splitlines()
    for line in lines:
        if line.startswith("OBT_EXTRACT_ERROR="):
            print(f"obelisk extract: {line.split('=', 1)[1]}", file=sys.stderr)
            return 1
        if line.startswith("OBT_STUCK="):
            print(f"obelisk extract: the computation is stuck: {line.split('=', 1)[1]}", file=sys.stderr)
            return 1
    if rc != 0 or "OBT_EXTRACTED" not in lines:
        sys.stderr.write(f"obelisk extract: failed on '{abs_path}':\n{out}\n{err}\n")
        return 1
    if output and not quiet:
        print(f"[PASS] wrote {out_path}")
    for line in lines:
        if line.startswith("OBT_VALUE="):
            print(line.split("=", 1)[1])
    return 0


def extract_main(command: str, target: str, program: str) -> int:
    """Write the theory file as the SML program `program`; an error if it has no function main."""
    rc = cmd_extract_obt(target, None, program, quiet=True)
    if rc != 0:
        return rc
    with open(program, encoding="utf-8") as f:
        if " s_main (args" not in f.read():
            print(f"obelisk {command}: '{target}' has no function main with computation rules", file=sys.stderr)
            return 1
    return 0


def cmd_compile_obt(target: str, output: str) -> int:
    """Compile a theory file that the checker accepts to an executable: what `obelisk run` does, without Poly/ML at run time."""
    destination = os.path.abspath(output)
    if output.endswith((".obt", ".sml", ".ML")) or os.path.isdir(destination):
        print("obelisk compile: -o names an executable; `obelisk extract FILE.obt -o FILE.sml` writes the SML program", file=sys.stderr)
        return 2
    try:
        with tempfile.TemporaryDirectory(dir=os.path.dirname(destination)) as work:
            program = os.path.join(work, "extracted.sml")
            rc = extract_main("compile", target, program)
            if rc != 0:
                return rc
            with open(os.path.join(work, "program.sml"), "w", encoding="utf-8") as out:
                for part in (os.path.join(PROGRAM_DIR, "obt/obt_runtime.ML"), os.path.join(PROGRAM_DIR, "obt/obt_console.ML"), program):
                    with open(part, encoding="utf-8") as f:
                        out.write(f.read() + ";\n")
                out.write("""
fun main () = ObtConsole.run Extracted.s_main
  handle ObtRuntime.Stuck m =>
    (TextIO.output (TextIO.stdErr, "the computation is stuck: " ^ m ^ "\\n"); OS.Process.exit OS.Process.failure);
""")
            os.replace(native_program(work, "program.sml"), destination)
    except (OSError, subprocess.CalledProcessError) as error:
        print(f"obelisk compile: {error}", file=sys.stderr)
        return 1
    print(f"[PASS] wrote {destination}")
    return 0


def cmd_run_obt(target: str) -> int:
    """Run `main` of a theory file that the checker accepts, with the terminal as its input and output
    (program/obt/obt_console.ML)."""
    with tempfile.TemporaryDirectory() as tmp:
        program = os.path.join(tmp, "program.sml")
        rc = extract_main("run", target, program)
        if rc != 0:
            return rc
        script = os.path.join(tmp, "run.ML")
        with open(script, "w", encoding="utf-8") as f:
            f.write(f"""
PolyML.print_depth 0;
PolyML.use {sml_string(os.path.join(PROGRAM_DIR, "obt/obt_runtime.ML"))};
PolyML.use {sml_string(os.path.join(PROGRAM_DIR, "obt/obt_console.ML"))};
PolyML.use {sml_string(program)};
val _ = ObtConsole.run Extracted.s_main
  handle ObtRuntime.Stuck m =>
    (TextIO.output (TextIO.stdErr, "obelisk run: the computation is stuck: " ^ m ^ "\\n"); OS.Process.exit OS.Process.failure);
val _ = OS.Process.exit OS.Process.success;
""")
        try:
            return subprocess.run([find_poly_binary(), "-q", "--error-exit", "--maxheap", "1500", "--script", script]).returncode
        except KeyboardInterrupt:
            print()
            return 130


def cmd_obt(source: str, target: str) -> int:
    """Write a .mktd3 file as a theory file (program/mktd3/theories/nbg_to_obt.ML), and check the result by its own rules."""
    if not source.endswith(".mktd3") or not target.endswith(".obt"):
        print("obelisk obt: expected FILE.mktd3 -o FILE.obt", file=sys.stderr)
        return 2
    path = os.path.abspath(source)
    shown = os.path.relpath(path, REPO_DIR)
    shown = os.path.basename(path) if shown.startswith("..") else shown
    rc, out, err = run_polyml(f"""
    {build_nbg_load_preamble()}
    PolyML.use {sml_string(os.path.join(PROGRAM_DIR, "mktd3/theories/term_to_obt.ML"))};
    PolyML.use {sml_string(os.path.join(PROGRAM_DIR, "mktd3/theories/nbg_to_obt.ML"))};
    val (written, problems) = NBGToObt.translate
      {{ source = {sml_string(path)}, shown = {sml_string(shown)},
        typesFile = {sml_string(os.path.join(PROGRAM_DIR, "mktd3/theories/mktd3_types.obt"))},
        target = {sml_string(os.path.abspath(target))} }};
    val _ = print ("OBT_WRITTEN=" ^ Int.toString written ^ "\\n");
    val _ = List.app (fn (n, m) => print ("OBT_LEFT_OUT=" ^ String.toString (n ^ ": " ^ m) ^ "\\n")) problems;
    """, timeout=110)
    lines = out.splitlines()
    written = [line.split("=", 1)[1] for line in lines if line.startswith("OBT_WRITTEN=")]
    if rc != 0 or not written:
        sys.stderr.write(f"[ERROR] '{source}' was not translated:\n{out[-3000:]}\n{err}\n")
        return 1
    left_out = [line.split("=", 1)[1] for line in lines if line.startswith("OBT_LEFT_OUT=")]
    print(f"wrote {target}: {written[0]} theorems, {len(left_out)} left out")
    for line in left_out:
        print(f"  left out {line[:200]}")
    blocks = obt_verdicts(os.path.abspath(target))
    failed = [b for b in blocks or [] if b["problem"]]
    if blocks is None or failed:
        for b in failed:
            print(f"  rejected {b['block']}: {b['problem']}")
        print(f"[FAIL] {target} does not pass its own rules")
        return 1
    print("[PASS] every theorem is proved from the rules in the file")
    return 0


def cmd_compile(
    file_path: str,
    stage: Optional[str] = None,
    normalize: bool = False,
    as_json: bool = False,
    strict: bool = False,
) -> int:
    resolved = resolve_file_path(file_path)
    if not resolved:
        sys.stderr.write(f"[ERROR] File not found: {file_path}\n")
        res_thm, suggestions = resolve_theorem_name(file_path)
        if res_thm:
            sys.stderr.write(f"Notice: '{file_path}' matches theorem '{res_thm}'. Run 'obelisk theorem {res_thm}' or 'obelisk check {res_thm}'.\n")
        return 1
    abs_path = resolved
    if not abs_path.endswith(".mktd3") and (stage is not None or normalize):
        print("File-level --stage and --normalize apply to .mktd3 sources. "
              "Use inspect SOURCE ENTRY to normalize an ODL declaration.", file=sys.stderr)
        return 2

    if strict and not abs_path.endswith(".mktd3"):
        print("--strict applies to .mktd3 sources", file=sys.stderr)
        return 2

    if abs_path.endswith(".mktd3"):
        preamble = build_nbg_load_preamble()
        stage_check = ""
        if stage is not None:
            required_stage = STAGE_TO_SML[stage]
            stage_check = f"""
            val _ = List.app (fn (th: CheckedTheorem) =>
              if #theory th = {required_stage} then ()
              else raise Fail (#name th ^ " declares " ^ theoryLevelToString (#theory th) ^
                               ", requested {required_stage}")) declarations;
            """
        # [WHY] #8231: --strict also asks the MKTD2 question for each theorem the MKTD3 kernel
        # accepted (NBGKernelBridge.strictDeclarations).
        strict_snippet = """
        val _ = List.app (fn (name, verdict) => print ("STRICT_ENTRY=" ^ name ^ "|" ^ verdict ^ "\\n"))
                         (NBGKernelBridge.strictDeclarations declarations);
        """ if strict else ""
        sml_code = f"""
        {preamble}
        open NBGCompiler;
        open NBGSurfaceCompiler;
        val declarations = extractCheckedTheorems {sml_string(abs_path)};
        {stage_check}
        val _ = List.app (fn (th: CheckedTheorem) =>
          if List.null (freeVarsType (#formula th)) then ()
          else raise Fail ("Theorem statement contains free class variables: " ^ #name th)
        ) declarations;
        val _ = List.app (fn (name, result) =>
          case result of NONE => ()
            | SOME msg => raise Fail ("MKTD3 kernel rejected " ^ name ^ ": " ^ msg)
        ) (NBGKernelBridge.elaborateDeclarations declarations);
        val _ = print ("SURFACE_COMPILE_SUCCESS=" ^ Int.toString (List.length declarations) ^ "\\n");
        val _ = List.app (fn ({{ name, theory, formula, proofSize, normalizedSize, ... }}: CheckedTheorem) =>
          print ("VERIFIED_ENTRY=" ^ name ^ "|" ^ theoryLevelToString theory ^ "|" ^ Int.toString proofSize ^ "|" ^
                 Int.toString normalizedSize ^ "|" ^ typeToString formula ^ "\\n")
        ) declarations;
        {strict_snippet}
        """
        rc, out, err = run_polyml(sml_code)
        if rc != 0:
            for line in out.splitlines():
                if line.startswith("SURFACE_CLOSEDNESS_FAILURE="):
                    sys.stderr.write(f"[COMPILE ERROR] {line.split('=', 1)[1]}\n")
                    return 1
                if line.startswith("SURFACE_COMPILE_FAILURE="):
                    sys.stderr.write(f"[COMPILE ERROR] {line.split('=', 1)[1]}\n")
                    return 1
            sys.stderr.write(f"[COMPILE ERROR] Failed to compile '{file_path}':\n{out}\n{err}\n")
            return 1

        entries = []
        for line in out.splitlines():
            if line.startswith("VERIFIED_ENTRY="):
                payload = line.split("=", 1)[1]
                name, declared_stage, rsize, nsize, fm = payload.split("|", 4)
                entries.append({
                    "name": name,
                    "declared_stage": declared_stage,
                    "proof_size": int(rsize),
                    "normalized_size": int(nsize),
                    "formula": fm,
                })
        verdicts = dict(line.split("=", 1)[1].split("|", 1) for line in out.splitlines()
                        if line.startswith("STRICT_ENTRY="))
        if strict:
            for e in entries:
                e["mktd2"] = verdicts.get(e["name"], "unchecked")
        not_strict = [e for e in entries if strict and not e["mktd2"].startswith("MKTD2")]
        if as_json:
            print(json.dumps({
                "file": abs_path,
                "status": "FAIL" if not_strict else "PASS",
                "checker": "DependentTypeChecker" + (" + strict pass (MKTD2)" if strict else ""),
                "count": len(entries),
                "theorems": entries,
            }, indent=2))
            return 1 if not_strict else 0
        if strict:
            print(f"[{'FAIL' if not_strict else 'PASS'}] MKTD2 check of '{file_path}' "
                  f"({len(entries) - len(not_strict)} of {len(entries)} theorems are MKTD2 theorems):")
            for e in entries:
                print(f"  {'ok' if e['mktd2'].startswith('MKTD2') else 'x '} {e['name']:<28} : {e['mktd2']}")
            return 1 if not_strict else 0
        print(f"[PASS] Compiled '{file_path}' via NBGSurfaceCompiler in Poly/ML 5.7.1 ({len(entries)} theorems verified):")
        for e in entries:
            print(f"  ✓ {e['name']:<28} : {e['formula']}  (AST: {e['proof_size']} -> norm: {e['normalized_size']})")
        return 0

    if abs_path.endswith(".obt"):
        return check_obt(abs_path, as_json)

    if abs_path.endswith(".odl"):
        return check_odl(abs_path, as_json)

    if abs_path.endswith(".ML"):
        rc, out, err = run_polyml(f'PolyML.use {sml_string(abs_path)};')
        if rc != 0:
            sys.stderr.write(f"[SML ERROR] Failed to verify '{file_path}' in Poly/ML:\n{out}\n{err}\n")
            return 1
        if as_json:
            print(json.dumps({"file": abs_path, "status": "PASS", "kind": "sml_execution"}, indent=2))
        else:
            print(f"[PASS] Executed Standard ML file '{file_path}' in Poly/ML.")
        return 0

    sys.stderr.write(f"[ERROR] Unsupported file extension for '{file_path}' (expected .mktd3, .obt, .odl, or .ML)\n")
    return 1


def cmd_quote(schema: str, ambient: str = "Fau") -> int:
    if schema not in STAGE3_SCHEMAS:
        sys.stderr.write(f"[ERROR] Unknown Stage III schema '{schema}'. Available: {', '.join(STAGE3_SCHEMAS.keys())}\n")
        return 1
    if ambient not in ("Tau", "Fau", "Qau", "Wau"):
        sys.stderr.write(f"[ERROR] Invalid Tarski theory level '{ambient}'. Expected one of: Tau, Fau, Qau, Wau\n")
        return 1

    expr_tmpl, desc = STAGE3_SCHEMAS[schema]
    call_code = expr_tmpl.format(ambient=f"NBGQuatStage3.{ambient}")
    preamble = build_nbg_load_preamble()
    sml_code = f"""
    {preamble}
    open NBGCompiler;
    open NBGQuatStage3;
    val _ = NBGQuatExt.ensureMetaTheory NBGQuatStage3.{ambient};
    val (prf, ty) = {call_code};
    val parameters = freeVarsType ty;
    val closedProof = List.foldr (fn (v, body) => ETLam (v, ClassSort, body)) prf parameters;
    val closedType = List.foldr (fn (v, body) => TPi (v, ClassSort, body)) ty parameters;
    val _ = case NBGKernelBridge.elaborateExpectedWith []
                   ({sml_string(schema)}, StageIII_MetaQuotation, closedType, closedProof) of
              (_, NONE) => ()
            | (_, SOME msg) => raise Fail ("MKTD3 kernel rejected schema: " ^ msg);
    val _ = print ("QUOTE_SCHEMA_PASS=" ^ "{schema}\\n");
    val _ = print ("QUOTE_AMBIENT=" ^ "{ambient}\\n");
    val _ = print ("QUOTE_SPLICED_TYPE=" ^ typeToString ty ^ "\\n");
    val _ = print ("QUOTE_PROOF_TERM=" ^ exprToString prf ^ "\\n");
    """
    rc, out, err = run_polyml(sml_code)
    if rc != 0:
        sys.stderr.write(
            f"[STRATIFICATION / QUOTATION ERROR] Schema '{schema}' rejected in ambient theory '{ambient}':\n{out}\n{err}\n"
        )
        return 1

    kv = {}
    for line in out.splitlines():
        if line.startswith("QUOTE_") and "=" in line:
            k, v = line.split("=", 1)
            kv[k] = v
    print(f"[STAGE III VERIFIED] Schema : {schema} (Ambient Theory: {ambient})")
    print(f"  Description      : {desc}")
    print(f"  Spliced Formula  : {kv.get('QUOTE_SPLICED_TYPE', '')}")
    print(f"  Generated Proof  : {kv.get('QUOTE_PROOF_TERM', '')}")
    return 0


def cmd_bundle() -> int:
    # [WHY] The bundle has one producer, the SML exporter; it writes generated/export/obelisk_unfolded.ML.
    proc = subprocess.run([find_poly_binary(), "-q", "--maxheap", "3300", "--use",
                           "site/export_certificates_and_bundles.ML"],
                          cwd=os.path.join(REPO_DIR, "program"), stdin=subprocess.DEVNULL, text=True)
    return proc.returncode


def cmd_status(as_json: bool = False) -> int:
    poly_bin = None
    poly_ver = "Unavailable"
    poly_error = None
    poly_ready = False
    try:
        poly_bin = find_poly_binary()
        proc = subprocess.run([poly_bin, "-v"], capture_output=True, text=True, timeout=2)
        poly_ver = proc.stdout.strip() or proc.stderr.strip()
        poly_ready = proc.returncode == 0
        if not poly_ready:
            poly_error = f"Poly/ML version probe exited with status {proc.returncode}"
    except (OSError, RuntimeError, subprocess.TimeoutExpired) as exc:
        poly_error = str(exc)

    monolith_path = os.path.join(REPO_DIR, "dist", "obelisk_unfolded.ML")
    monolith_exists = os.path.isfile(monolith_path)
    monolith_size = os.path.getsize(monolith_path) if monolith_exists else 0
    monolith_lines = 0
    if monolith_exists:
        try:
            with open(monolith_path, "r", encoding="utf-8", errors="ignore") as f:
                monolith_lines = sum(1 for _ in f)
        except Exception:
            pass

    status_data = {
        "version": VERSION,
        "polyml": {
            "binary": poly_bin,
            "version": poly_ver,
            "status": "ready" if poly_ready else "unavailable",
            "error": poly_error,
        },
        "theorems_indexed": len(NBG_THEOREM_INDEX),
        "stage3_schemas": len(STAGE3_SCHEMAS),
        "monolith": {
            "path": monolith_path,
            "built": monolith_exists,
            "bytes": monolith_size,
            "lines": monolith_lines
        },
        "repo_dir": REPO_DIR
    }

    if as_json:
        print(json.dumps(status_data, indent=2))
        return 0 if poly_ready else 1

    print("============================================================================")
    print("  OBELISK PROOF ASSISTANT — ENVIRONMENT & KERNEL STATUS")
    print("============================================================================")
    print(f"  Version               : v{status_data['version']} (3-Stage NBG/MK/Tarski Architecture)")
    print(f"  Poly/ML Engine        : {poly_ver} ({poly_bin})")
    if poly_error:
        print(f"  Poly/ML Error         : {poly_error}")
    print(f"  Indexed Theorems   : {len(NBG_THEOREM_INDEX)} (checked when requested)")
    print(f"  Stage III Schemas     : {len(STAGE3_SCHEMAS)} Tarski quotation meta-schemas")
    print(f"  Monolithic Kernel     : {'✔ Ready' if monolith_exists else '❌ Not Built'} ({monolith_lines:,} lines, {monolith_size:,} bytes)")
    print(f"  Theory Stages         :")
    print(f"    • STAGE 1 (NBG)     : Predicative NBG (First-Order Comprehension, Dunaev Pairs, LCF Kernel)")
    print(f"    • STAGE 2 (MK)      : Impredicative Morse-Kelley (Full Second-Order Comprehension, Power Class)")
    print(f"    • STAGE 3 (TARSKI)  : Tarski Stratified Quotation (Russell, LEM, Contraposition, Syllogism)")
    print("============================================================================")
    return 0 if poly_ready else 1


def cmd_test(filter_str: Optional[str] = None) -> int:
    print("============================================================================")
    print("  OBELISK PROOF ASSISTANT — AUTOMATED VERIFICATION SUITE")
    print("============================================================================")
    tests_dir = os.path.join(REPO_DIR, "tests")
    cmd = [sys.executable, "-m", "unittest", "discover", tests_dir]
    if filter_str:
        cmd += ["-k", filter_str]
    res = subprocess.run(cmd, cwd=REPO_DIR)
    return res.returncode


def run_verification_suite() -> bool:
    print("=" * 76)
    print("  OBELISK PROOF ASSISTANT & 3-STAGE NBG COMPILER — VERIFICATION SUITE")
    print("=" * 76)
    rc1 = cmd_theorem("proofRussellClassNotSet", normalize=True)
    rc2 = cmd_theorem("proofCantorDiagonal", normalize=False)
    rc3 = cmd_theorem("proofDOPairProjections", normalize=False)
    rc4 = cmd_quote("separation_russell", ambient="Fau")
    nbg_example = os.path.join(REPO_DIR, "program", "mktd3", "examples", "verified_proofs_of.mktd3")
    rc5 = cmd_compile(nbg_example)

    print("=" * 76)
    all_ok = (rc1 == 0 and rc2 == 0 and rc3 == 0 and rc4 == 0 and rc5 == 0)
    if all_ok:
        print("  SELECTED THEOREM, SURFACE PROGRAM AND QUOTATION CHECKS PASSED")
    print("=" * 76)
    return all_ok


def run_interactive_repl(input_stream=None):
    print("=" * 76)
    print("  OBELISK INTERACTIVE SHELL (POLY/ML NBG COMPILER)")
    print("=" * 76)
    print("Poly/ML NBG Commands : :list | :thm <name> | :norm <name> | :compile <file.mktd3> | :quote <schema> [Fau|Qau|Wau]")
    print("Type 'help' for full command reference or 'exit' to quit.\n")

    while True:
        try:
            prompt = "obelisk [nbg]> "
            if input_stream:
                line = input_stream.readline()
                if not line:
                    break
                print(f"{prompt}{line.strip()}")
            else:
                line = input(prompt)
            cmd = line.strip()
        except EOFError:
            break
        except KeyboardInterrupt:
            print("\nInterrupted. Type 'exit' to quit.")
            continue

        if not cmd:
            continue
        if cmd in ("exit", "quit", ":q", ":quit"):
            print("Exiting Obelisk REPL.")
            break
        if cmd in ("help", ":help"):
            print("""Poly/ML 5.7.1 Kernel Commands:
  :list                    List NBG/MK theorem candidates and Stage III schemas
  :thm <name>              Type-check and display an NBG or MK theorem in Poly/ML
  :norm <name>             Normalize (cut-eliminate) an NBG theorem in Poly/ML
  :compile <file.mktd3>      Compile and verify a .mktd3 or .odl source file in Poly/ML
  :quote <schema> [Theory] Instantiate a Stage III quoted schema under Tarski stratification
  :status                  Show environment, Poly/ML engine, and kernel diagnostic status
  :test                    Run automated kernel verification test suite
  :build                   Export certificates and the unfolded bundle generated/export/obelisk_unfolded.ML""")
            continue

        if cmd == ":list":
            cmd_list("all")
            continue
        if cmd == ":status":
            cmd_status()
            continue
        if cmd == ":test":
            cmd_test()
            continue
        if cmd in (":build", ":bundle"):
            cmd_bundle()
            continue
        if cmd.startswith(":thm "):
            cmd_theorem(cmd.split(maxsplit=1)[1].strip(), normalize=False, show_term=True)
            continue
        if cmd.startswith(":norm "):
            cmd_theorem(cmd.split(maxsplit=1)[1].strip(), normalize=True, show_term=True)
            continue
        if cmd.startswith(":check "):
            main(["check", cmd.split(maxsplit=1)[1].strip()])
            continue
        if cmd.startswith(":compile "):
            cmd_compile(cmd.split(maxsplit=1)[1].strip())
            continue
        if cmd.startswith(":quote "):
            parts = cmd.split()
            schema_name = parts[1]
            amb = parts[2] if len(parts) > 2 else "Fau"
            cmd_quote(schema_name, amb)
            continue

        cmd_theorem(cmd, show_term=True)


def build_arg_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="obelisk",
        description=f"Obelisk Proof Assistant & 3-Stage NBG Propositions-as-Types Compiler CLI (v{VERSION}, Poly/ML 5.7.1)",
    )
    parser.add_argument("-v", "--version", action="store_true", help="Show Obelisk version and system info")
    sub = parser.add_subparsers(dest="subcommand")

    p_check = sub.add_parser("check", help="Check a source file (.mktd3/.odl/.ML) or a named theorem in Poly/ML")
    p_check.add_argument("target", help="File path or theorem name")
    p_check.add_argument("--stage", default=None, choices=["nbg", "mk", "tarski"], help="NBG theory stage")
    p_check.add_argument("--normalize", action="store_true", help="Normalize proof term and verify subject reduction")
    p_check.add_argument("--json", action="store_true", help="Output machine-readable JSON")

    p_verify = sub.add_parser("verify", help="Alias for 'check': verify a proof script or theorem in Poly/ML")
    p_verify.add_argument("target", help="File path or theorem name")
    p_verify.add_argument("--stage", default=None, choices=["nbg", "mk", "tarski"], help="NBG theory stage")
    p_verify.add_argument("--normalize", action="store_true", help="Normalize proof term and verify subject reduction")
    p_verify.add_argument("--json", action="store_true", help="Output machine-readable JSON")

    for command, help_text in (("inspect", "Show the type and checked normal form of an ODL declaration"),
                               ("interpret", "Interpret a checked numeric ODL entry"),
                               ("extract", "Write Standard ML for a checked numeric ODL entry, or for a checked theory file (.obt)")):
        entry_parser = sub.add_parser(command, help=help_text)
        entry_parser.add_argument("target", help="ODL source file, or for extract a theory file (.obt)")
        entry_parser.add_argument("entry", nargs="?" if command == "extract" else None,
                                  help="Declaration to execute or extract; for a theory file, a closed term to compute")
        if command == "extract":
            entry_parser.add_argument("-o", "--output", help="Write SML to this file (default: standard output)")
        if command == "interpret":
            entry_parser.add_argument("arguments", nargs="*", help="Decimal natural-number arguments")

    p_run = sub.add_parser("run", help="Run main of a theory file (.obt) in the terminal")
    p_run.add_argument("target", help="Path to the .obt file")

    p_compile = sub.add_parser("compile", help="Compile a .mktd3, .obt, .odl, or .ML source file in Poly/ML")
    p_compile.add_argument("target", help="Path to .mktd3, .obt, .odl, or .ML file")
    p_compile.add_argument("entry", nargs="?", help="ODL definition to compile; without it the whole module is compiled")
    p_compile.add_argument("--entry", dest="named_entry", help="Alternative spelling of the positional ODL entry")
    p_compile.add_argument("-o", "--output", help="Output for ODL: a source file (.sml, .ML, .cml) or, with an entry, an executable; for .obt: the executable that runs main")
    p_compile.add_argument("--target", dest="language", choices=["sml", "cakeml"], default="sml",
                           help="Language generated from ODL")
    p_compile.add_argument("--stage", default=None, choices=["nbg", "mk", "tarski"], help="NBG theory stage")
    p_compile.add_argument("--normalize", action="store_true", help="Normalize proof terms and check subject reduction")
    p_compile.add_argument("--json", action="store_true", help="Output machine-readable JSON")
    p_compile.add_argument("--strict", action="store_true",
                           help="Also check each theorem against the strict rules of MKTD2")

    sub.add_parser("view", help="Show a theory file (.obt) with colours, in the terminal or as an HTML page")

    p_obt = sub.add_parser("obt", help="Write a .mktd3 file as a theory file (.obt) that declares the rules it uses")
    p_obt.add_argument("source", help="FILE.mktd3")
    p_obt.add_argument("-o", "--output", required=True, help="FILE.obt to write")

    p_strict = sub.add_parser("strict", help="Show whether library records are MKTD2 records (and why not)")
    p_strict.add_argument("names", nargs="+", help="Record names, e.g. thm_d01 thm_small_identity_by_large")

    p_thm = sub.add_parser("theorem", help="Inspect and kernel-check an NBG or MK theorem in Poly/ML")
    p_thm.add_argument("name", help="Theorem identifier (e.g. proofRussellClassNotSet, proofCantorDiagonal, russell, cantor)")
    p_thm.add_argument("--stage", default=None, choices=["nbg", "mk", "tarski"], help="Override theory stage")
    p_thm.add_argument("--normalize", action="store_true", help="Print normalized proof term")
    p_thm.add_argument("--show-term", action="store_true", help="Print full proof program AST")
    p_thm.add_argument("--json", action="store_true", help="Output machine-readable JSON")

    p_list = sub.add_parser("list", help="List theorem candidates and Stage III quotation schemas")
    p_list.add_argument("--category", default="all", choices=["all", "nbg", "mk", "ordinals", "stage3"])
    p_list.add_argument("--json", action="store_true", help="Output machine-readable JSON")

    p_quote = sub.add_parser("quote", help="Evaluate & type-check a Stage III quoted meta-schema under Tarski stratification")
    p_quote.add_argument("schema", help="Schema name (separation_russell, lem, contraposition, binary_inter, eq_refl, eq_sym, syllogism)")
    p_quote.add_argument("--ambient", default="Fau", choices=["Tau", "Fau", "Qau", "Wau"], help="Ambient Tarski theory level")

    sub.add_parser("bundle", help="Export certificates and the unfolded bundle generated/export/obelisk_unfolded.ML")
    sub.add_parser("build", help="Alias for 'bundle'")

    p_status = sub.add_parser("status", help="Show proof assistant environment, Poly/ML engine, and kernel status")
    p_status.add_argument("--json", action="store_true", help="Output machine-readable JSON")

    p_test = sub.add_parser("test", help="Run automated kernel & CLI test suite")
    p_test.add_argument("filter", nargs="?", default=None, help="Optional test name substring filter")

    sub.add_parser("demo", help="Run full 3-stage verification suite in Poly/ML 5.7.1")
    sub.add_parser("repl", help="Launch the interactive Obelisk NBG shell (Poly/ML)")
    sub.add_parser("version", help="Show Obelisk version and system info")
    return parser


def print_welcome_guide():
    print("============================================================================")
    print(f"  OBELISK PROOF ASSISTANT & 3-STAGE NBG COMPILER (v{VERSION})")
    print("  Zero Implicit Computation · Ultra-Small LCF Kernel · Poly/ML 5.7.1")
    print("============================================================================")
    print("Usage: obelisk <command> [options]\n")
    print("Core Commands:")
    print("  repl                 Launch interactive Obelisk tactic & proof REPL")
    print("  check <file|thm>     Verify a proof file (.mktd3/.odl/.ML) or named theorem")
    print("  status               Show proof assistant environment & kernel diagnostics")
    print("  test [filter]        Run the automated test suite in tests/")
    print("  list [--category]    List theorem candidates & Stage III quotation schemas")
    print("  demo                 Run full 3-stage Poly/ML verification suite")
    print("  bundle / build       Export the unfolded bundle generated/export/obelisk_unfolded.ML\n")
    print("Run 'obelisk --help' for all commands and options.")


def main(argv: Optional[List[str]] = None) -> int:
    # [WHY] The viewer reads its own options, so they are written once, in tools/view_obt.py.
    if sys.argv[1:2] == ["view"]:
        return subprocess.call([sys.executable, os.path.join(REPO_DIR, "tools", "view_obt.py")] + sys.argv[2:])

    args_list = argv if argv is not None else sys.argv[1:]

    if not args_list:
        print_welcome_guide()
        if sys.stdin.isatty():
            print("\nInteractive Quick Start:")
            print("  1) Launch Interactive REPL (obelisk repl)")
            print("  2) Run Verification Demo (obelisk demo)")
            print("  3) Run Test Suite (obelisk test)")
            print("  4) Show Status (obelisk status)")
            print("  5) List Theorem Candidates (obelisk list)")
            print("  6) Exit")
            try:
                choice = input("\nChoose [1-6] (default: 4): ").strip() or "4"
                if choice == "1":
                    run_interactive_repl()
                    return 0
                elif choice == "2":
                    return 0 if run_verification_suite() else 1
                elif choice == "3":
                    return cmd_test()
                elif choice == "4":
                    return cmd_status()
                elif choice == "5":
                    return cmd_list()
                elif choice == "6":
                    return 0
                else:
                    print("Invalid choice.")
                    return 1
            except (EOFError, KeyboardInterrupt):
                print()
                return 0
        return 0

    parser = build_arg_parser()
    args = parser.parse_args(args_list)

    if args.version or args.subcommand == "version":
        print(f"Obelisk Proof Assistant v{VERSION} (Poly/ML 5.7.1, 3-Stage NBG/MK/Tarski Compiler)")
        return 0
    if args.subcommand == "status":
        return cmd_status(as_json=args.json)
    if args.subcommand == "test":
        return cmd_test(filter_str=args.filter)
    if args.subcommand == "demo":
        return 0 if run_verification_suite() else 1
    if args.subcommand == "repl":
        run_interactive_repl()
        return 0
    if args.subcommand == "list":
        return cmd_list(category=args.category, as_json=args.json)
    if args.subcommand == "theorem":
        return cmd_theorem(
            args.name,
            stage=args.stage,
            normalize=args.normalize,
            show_term=args.show_term,
            as_json=args.json,
        )
    if args.subcommand == "run":
        return cmd_run_obt(args.target)
    if args.subcommand == "extract" and args.target.endswith(".obt"):
        return cmd_extract_obt(args.target, args.entry, args.output)
    if args.subcommand in ("inspect", "interpret", "extract"):
        if args.entry is None:
            parser.error("an ODL entry name is required")
        return cmd_odl_entry(args.target, args.entry, args.subcommand,
                             getattr(args, "arguments", ()), getattr(args, "output", None))
    if args.subcommand == "compile":
        if args.entry is not None and args.named_entry is not None:
            parser.error("supply the entry name only once, either as ENTRY or with --entry")
        entry = args.entry if args.entry is not None else args.named_entry
        # `check FILE.odl` and --json report the declarations; `compile` generates code.
        if args.target.endswith(".odl") and not args.json:
            if args.stage or args.normalize or args.strict:
                parser.error("--stage, --normalize and --strict do not apply to ODL")
            return cmd_odl_compile(args.target, entry, args.language, args.output)
        if args.target.endswith(".obt") and args.output is not None:
            if entry is not None or args.stage or args.normalize or args.strict or args.json:
                parser.error("a theory file is compiled with -o only; its entry is main")
            return cmd_compile_obt(args.target, args.output)
        if entry is not None or args.output is not None:
            parser.error("an entry name applies only to ODL sources, and -o to ODL and .obt sources")
        return cmd_compile(
            args.target,
            stage=args.stage,
            normalize=args.normalize,
            as_json=args.json,
            strict=args.strict,
        )
    if args.subcommand == "obt":
        return cmd_obt(args.source, args.output)

    if args.subcommand == "strict":
        return cmd_strict(args.names)
    if args.subcommand in ("check", "verify"):
        t0 = time.monotonic()
        resolved_file = resolve_file_path(args.target)
        logged_stage = args.stage
        if resolved_file:
            if logged_stage is None:
                # A .mktd3 file can change stage between declarations.
                logged_stage = {".odl": "odl", ".ML": "sml", ".mktd3": "source"}.get(os.path.splitext(resolved_file)[1])
            rc = cmd_compile(resolved_file, stage=args.stage, normalize=args.normalize, as_json=args.json)
        else:
            if logged_stage is None and args.target in NBG_THEOREM_INDEX:
                logged_stage = NBG_THEOREM_INDEX[args.target][1]
            rc = cmd_theorem(args.target, stage=args.stage, normalize=args.normalize, show_term=True,
                             as_json=args.json, exact=True)
            if logged_stage is None and rc == 0:
                logged_stage = "mktd3"
        elapsed = round(max(0.0, time.monotonic() - t0), 6)
        telemetry_record = {
            "timestamp": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
            "theorem_name": args.target,
            "target": resolved_file or args.target,
            "stage": logged_stage,
            "seconds": elapsed,
            "duration_sec": elapsed,
            "success": (rc == 0),
            "status": "PASS" if rc == 0 else "FAIL",
        }
        telemetry_dirs = [os.path.join(REPO_DIR, "devsessions")]
        ws_dev = "/botworkspace/devsessions"
        if os.path.isdir("/botworkspace") and os.path.abspath(ws_dev) != os.path.abspath(telemetry_dirs[0]):
            telemetry_dirs.append(ws_dev)
        for tdir in telemetry_dirs:
            try:
                os.makedirs(tdir, exist_ok=True)
                tpath = os.path.join(tdir, "proof_telemetry.jsonl")
                with open(tpath, "a", encoding="utf-8") as tf:
                    tf.write(json.dumps(telemetry_record) + "\n")
            except OSError:
                pass
        return rc
    if args.subcommand == "quote":
        return cmd_quote(args.schema, ambient=args.ambient)
    if args.subcommand in ("bundle", "build"):
        return cmd_bundle()

    parser.print_help()
    return 1


if __name__ == "__main__":
    sys.exit(main())
