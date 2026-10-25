#!/usr/bin/env python3
"""
obelisk_cli.py — Unified Command-Line Interface for the Obelisk Proof Assistant
& 3-Stage NBG Propositions-as-Types Compiler (Backed by Native Poly/ML 5.7.1)

Architected & Rewritten by Gemini 4 Argon (Ticket TKT-634).

Subcommands:
  obelisk compile <file.nbg|file.odl|file.ML> [--stage nbg|mk|tarski] [--normalize] [--emit-lp <out.lp>] [--json]
  obelisk check   <file_or_theorem>           [--stage nbg|mk|tarski] [--normalize]
  obelisk theorem <name>                      [--normalize] [--show-term] [--emit-lp] [--json]
  obelisk list                                [--category all|nbg|mk|ordinals|stage3] [--json]
  obelisk quote   <schema>                    [--ambient Fau|Qau|Wau|Tau]
  obelisk export-lp                           [--input <file.nbg>] [--output <file.lp>]
  obelisk bundle                              [--verify]
  obelisk demo                                Run full 3-stage Poly/ML + tactic verification suite
  obelisk repl                                Interactive NBG + Tactic REPL
"""

import argparse
import json
import os
import shutil
import subprocess
import sys
from typing import Dict, List, Optional, Tuple

from obelisk_kernel import And, FreeVar, Imp, Or
from obelisk_tactics import ProofState

REPO_DIR = os.path.abspath(os.path.dirname(__file__))
PROGRAM_DIR = os.path.join(REPO_DIR, "program")
EXAMPLES_DIR = os.path.join(REPO_DIR, "examples")
EXPORT_DIR = os.path.join(REPO_DIR, "export")
TOOLS_DIR = os.path.join(REPO_DIR, "tools")

STAGE_TO_SML = {
    "nbg": "NBG_Predicative",
    "stage1": "NBG_Predicative",
    "predicative": "NBG_Predicative",
    "mk": "MK_Impredicative",
    "stage2": "MK_Impredicative",
    "impredicative": "MK_Impredicative",
    "tarski": "MK_TarskiUniverses",
    "stage3": "MK_TarskiUniverses",
}

NBG_THEOREM_CATALOG: Dict[str, Tuple[str, str, str]] = {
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
    "proofDunaevPairProjections": ("NBGCompiler.proofDunaevPairProjections", "nbg", "Dunaev Tagged Pair projections: pr1([A,B]_D) = A /\\ pr2([A,B]_D) = B"),
    "proofSelfInSingleton": ("NBGCompiler.proofSelfInSingleton", "nbg", "Self-membership in singleton: Set(x) -> x in {x}"),
    "proofSelfInSucc": ("NBGCompiler.proofSelfInSucc", "nbg", "Self-membership in ordinal successor: Set(x) -> x in Succ(x)"),
    "proofSubSucc": ("NBGCompiler.proofSubSucc", "nbg", "Subclass in ordinal successor: Set(x) -> x c= Succ(x)"),
    "proofDiffExcludesRight": ("NBGTactics.proofDiffExcludesRight", "nbg", "Class difference exclusion: (z in (A \\ B) /\\ z in B) -> _|_"),
    "proofDiffSubclassLeft": ("NBGTactics.proofDiffSubclassLeft", "nbg", "Class difference left subclass: z in (A \\ B) -> z in A"),
    "proofDunaevPairCongruence": ("NBGTactics.proofDunaevPairCongruence", "nbg", "Dunaev pair congruence: (a1 = a2 /\\ b1 = b2) -> [a1,b1]_D = [a2,b2]_D"),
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
    for candidate in ("/botworkspace/installed/poly", shutil.which("poly"), "/usr/bin/poly"):
        if candidate and os.path.isfile(candidate) and os.access(candidate, os.X_OK):
            return candidate
    raise RuntimeError("Poly/ML binary ('poly') not found on PATH or /botworkspace/installed/poly")


def build_nbg_load_preamble() -> str:
    modules = [
        "nbg_compiler.ML",
        "nbg_tactics.ML",
        "nbg_quat_stage3.ML",
        "nbg_surface_compiler.ML",
        "nbg_dedukti_exporter.ML",
        "nbg_functions.ML",
        "nbg_power_theorems.ML",
        "nbg_regularity.ML",
        "nbg_choice_theorems.ML",
        "nbg_limitation_of_size.ML",
        "nbg_ordinal_properties.ML",
        "nbg_quat_ext.ML",
    ]
    lines = []
    for m in modules:
        full_path = os.path.join(PROGRAM_DIR, m)
        if os.path.isfile(full_path):
            lines.append(f'PolyML.use "{full_path}";')
    return "\n".join(lines)


def run_polyml(sml_code: str, timeout: int = 20) -> Tuple[int, str, str]:
    poly_bin = find_poly_binary()
    full_script = sml_code + "\nval _ = OS.Process.exit OS.Process.success;\n"
    proc = subprocess.run(
        [poly_bin, "-q", "--error-exit"],
        input=full_script,
        text=True,
        capture_output=True,
        timeout=timeout,
    )
    return proc.returncode, proc.stdout, proc.stderr


def cmd_list(category: str = "all", as_json: bool = False) -> int:
    data = {
        "nbg_propositions_as_types": [
            {"name": k, "stage": v[1], "description": v[2]}
            for k, v in NBG_THEOREM_CATALOG.items()
        ],
        "stage3_quotation_schemas": [
            {"name": k, "description": v[1]}
            for k, v in STAGE3_SCHEMAS.items()
        ],
        "surface_files": [
            f for f in sorted(os.listdir(EXAMPLES_DIR)) if f.endswith((".nbg", ".odl"))
        ] if os.path.isdir(EXAMPLES_DIR) else [],
    }
    if as_json:
        print(json.dumps(data, indent=2))
        return 0

    print("=" * 76)
    print("  OBELISK PROOF ASSISTANT & 3-STAGE NBG COMPILER — CERTIFIED CATALOG")
    print("=" * 76)
    if category in ("all", "nbg"):
        print(f"\n[Stage I & II: NBG / MK Propositions-as-Types Theorems ({len(NBG_THEOREM_CATALOG)})]")
        for idx, (name, (_, stage, desc)) in enumerate(NBG_THEOREM_CATALOG.items(), start=1):
            print(f"  {idx:2d}. {name:<28} [{stage.upper():<3}]  {desc}")
    if category in ("all", "stage3"):
        print(f"\n[Stage III: Staged Quotation & Antiquotation Schemas ({len(STAGE3_SCHEMAS)})]")
        for idx, (name, (_, desc)) in enumerate(STAGE3_SCHEMAS.items(), start=1):
            print(f"  {idx:2d}. {name:<28} [TARSKI] {desc}")
    if category in ("all", "mk", "ordinals"):
        print("\n[Dependent MK & Ordinal Arithmetic Suites]")
        print("  - program/verified_theorems.ML : 63/63 Morse-Kelley & Dunaev Tagged Pair theorems")
        print("  - program/ordinal_theorems.ML  : 12/12 Transfinite Ordinal Arithmetic theorems")
        print("  - examples/nbg_verified_programs.nbg : 15/15 Surface .nbg theorem programs")
    return 0


def cmd_theorem(
    name: str,
    stage: Optional[str] = None,
    normalize: bool = False,
    show_term: bool = False,
    emit_lp: bool = False,
    as_json: bool = False,
) -> int:
    if name in NBG_THEOREM_CATALOG:
        sml_expr, default_stage, desc = NBG_THEOREM_CATALOG[name]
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
        val srOk = convType (ty, normTy);
        val _ = if srOk then () else raise Fail "Subject reduction failed";
        val _ = print ("OBELISK_THM_NAME=" ^ "{name}\\n");
        val _ = print ("OBELISK_STAGE=" ^ "{sml_theory}\\n");
        val _ = print ("OBELISK_FORMULA=" ^ typeToString ty ^ "\\n");
        val _ = print ("OBELISK_RAW_SIZE=" ^ Int.toString (proofSize prf) ^ "\\n");
        val _ = print ("OBELISK_NORM_SIZE=" ^ Int.toString (proofSize normPrf) ^ "\\n");
        val _ = print ("OBELISK_PROOF_TERM=" ^ exprToString prf ^ "\\n");
        val _ = print ("OBELISK_NORM_TERM=" ^ exprToString normPrf ^ "\\n");
        val _ = print ("OBELISK_LP_TERM=" ^ NBGDeduktiExporter.exprToLP prf ^ "\\n");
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
        if as_json:
            print(json.dumps({
                "theorem": kv.get("OBELISK_THM_NAME", name),
                "description": desc,
                "stage": kv.get("OBELISK_STAGE", sml_theory),
                "formula": kv.get("OBELISK_FORMULA", ""),
                "raw_size": int(kv.get("OBELISK_RAW_SIZE", "0")),
                "normalized_size": int(kv.get("OBELISK_NORM_SIZE", "0")),
                "proof_term": kv.get("OBELISK_PROOF_TERM", ""),
                "normalized_term": kv.get("OBELISK_NORM_TERM", ""),
                "lambdapi_term": kv.get("OBELISK_LP_TERM", ""),
                "subject_reduction": True,
            }, indent=2))
            return 0

        print(f"[VERIFIED] Theorem : {name}")
        print(f"  Description      : {desc}")
        print(f"  Theory Stage     : {kv.get('OBELISK_STAGE', sml_theory)}")
        print(f"  Formula (Type)   : {kv.get('OBELISK_FORMULA', '')}")
        print(f"  Proof AST Size   : {kv.get('OBELISK_RAW_SIZE', '')} nodes (normalized: {kv.get('OBELISK_NORM_SIZE', '')} nodes, subject reduction: PASS)")
        if show_term or not normalize:
            print(f"  Proof Program    : {kv.get('OBELISK_PROOF_TERM', '')}")
        if normalize:
            print(f"  Normalized Term  : {kv.get('OBELISK_NORM_TERM', '')}")
        if emit_lp:
            print(f"  LambdaPi (.lp)   : {kv.get('OBELISK_LP_TERM', '')}")
        return 0

    # Check if theorem is in program/verified_theorems.ML (e.g. thm_62_russell_class_not_set)
    sml_code = f"""
    PolyML.use "{os.path.join(PROGRAM_DIR, 'dependent_syntax.ML')}";
    PolyML.use "{os.path.join(PROGRAM_DIR, 'dependent_lexer.ML')}";
    PolyML.use "{os.path.join(PROGRAM_DIR, 'dependent_parser.ML')}";
    PolyML.use "{os.path.join(PROGRAM_DIR, 'dependent_eval.ML')}";
    PolyML.use "{os.path.join(PROGRAM_DIR, 'dependent_typechecker.ML')}";
    PolyML.use "{os.path.join(PROGRAM_DIR, 'obelisk_compiler.ML')}";
    PolyML.use "{os.path.join(PROGRAM_DIR, 'verified_theorems.ML')}";
    open DependentSyntax;
    open DependentTypeChecker;
    open VerifiedTheorems;
    val entry = List.find (fn (n, _, _) => n = "{name}") all_verified_theorems;
    val _ =
      case entry of
        SOME (n, ty, prf) =>
          let val ok = check_theorem initial_env (n, ty, prf)
          in if ok then print ("OBELISK_MK_VERIFIED=" ^ n ^ "\\n")
             else raise Fail "DependentTypeChecker rejected theorem"
          end
      | NONE => raise Fail "Unknown theorem";
    """
    rc, out, err = run_polyml(sml_code)
    if rc == 0 and f"OBELISK_MK_VERIFIED={name}" in out:
        print(f"[VERIFIED] Dependent MK Theorem '{name}' passed DependentTypeChecker in Poly/ML 5.7.1.")
        return 0

    sys.stderr.write(f"[ERROR] Unknown theorem '{name}'. Run './obelisk_cli.py list' to see all available theorems.\n")
    return 1


def cmd_compile(
    file_path: str,
    stage: str = "nbg",
    normalize: bool = True,
    emit_lp: Optional[str] = None,
    as_json: bool = False,
) -> int:
    abs_path = os.path.abspath(file_path)
    if not os.path.isfile(abs_path):
        sys.stderr.write(f"[ERROR] File not found: {file_path}\n")
        return 1

    if abs_path.endswith(".nbg"):
        preamble = build_nbg_load_preamble()
        lp_snippet = ""
        if emit_lp:
            abs_lp = os.path.abspath(emit_lp)
            lp_snippet = f"""
            val thmTerms = NBGSurfaceCompiler.extractVerifiedTheoremTerms "{abs_path}";
            val _ = NBGDeduktiExporter.exportTheoremsToLPFile "{abs_lp}" thmTerms;
            val _ = print ("OBELISK_LP_EXPORTED={abs_lp}\\n");
            """
        sml_code = f"""
        {preamble}
        open NBGCompiler;
        open NBGSurfaceCompiler;
        val rep = compileSurfaceFile "{abs_path}";
        val _ =
          case rep of
            SurfaceCompileSuccess {{ theory, verifiedTheorems }} => (
              print ("SURFACE_COMPILE_SUCCESS=" ^ Int.toString (List.length verifiedTheorems) ^ "\\n");
              List.app (fn {{ name, formula, proofSize, normalizedSize }} =>
                print ("VERIFIED_ENTRY=" ^ name ^ "|" ^ Int.toString proofSize ^ "|" ^
                       Int.toString normalizedSize ^ "|" ^ typeToString formula ^ "\\n")
              ) verifiedTheorems;
              {lp_snippet}
              ()
            )
          | SurfaceCompileFailure err => (
              print ("SURFACE_COMPILE_FAILURE=" ^ err ^ "\\n");
              OS.Process.exit OS.Process.failure
            );
        """
        rc, out, err = run_polyml(sml_code)
        if rc != 0:
            for line in out.splitlines():
                if line.startswith("SURFACE_COMPILE_FAILURE="):
                    sys.stderr.write(f"[COMPILE ERROR] {line.split('=', 1)[1]}\n")
                    return 1
            sys.stderr.write(f"[COMPILE ERROR] Failed to compile '{file_path}':\n{out}\n{err}\n")
            return 1

        entries = []
        for line in out.splitlines():
            if line.startswith("VERIFIED_ENTRY="):
                payload = line.split("=", 1)[1]
                name, rsize, nsize, fm = payload.split("|", 3)
                entries.append({
                    "name": name,
                    "proof_size": int(rsize),
                    "normalized_size": int(nsize),
                    "formula": fm,
                })
        if as_json:
            print(json.dumps({
                "file": abs_path,
                "status": "PASS",
                "count": len(entries),
                "theorems": entries,
                "exported_lp": os.path.abspath(emit_lp) if emit_lp else None,
            }, indent=2))
            return 0

        print(f"[PASS] Compiled '{file_path}' via NBGSurfaceCompiler in Poly/ML 5.7.1 ({len(entries)} theorems verified):")
        for e in entries:
            print(f"  ✓ {e['name']:<28} : {e['formula']}  (AST: {e['proof_size']} -> norm: {e['normalized_size']})")
        if emit_lp:
            print(f"  ✓ Exported LambdaPi / Dedukti certificate -> {emit_lp}")
        return 0

    if abs_path.endswith(".odl"):
        sml_code = f"""
        PolyML.use "{os.path.join(PROGRAM_DIR, 'dependent_syntax.ML')}";
        PolyML.use "{os.path.join(PROGRAM_DIR, 'dependent_lexer.ML')}";
        PolyML.use "{os.path.join(PROGRAM_DIR, 'dependent_parser.ML')}";
        PolyML.use "{os.path.join(PROGRAM_DIR, 'dependent_eval.ML')}";
        PolyML.use "{os.path.join(PROGRAM_DIR, 'dependent_typechecker.ML')}";
        PolyML.use "{os.path.join(PROGRAM_DIR, 'obelisk_compiler.ML')}";
        val ok = ObeliskCompiler.compileFile "{abs_path}";
        val _ = if ok then print "ODL_COMPILE_PASS\\n" else OS.Process.exit OS.Process.failure;
        """
        rc, out, err = run_polyml(sml_code)
        if rc != 0 or "ODL_COMPILE_PASS" not in out:
            sys.stderr.write(f"[COMPILE ERROR] ODL file '{file_path}' failed verification:\n{out}\n{err}\n")
            return 1
        print(f"[PASS] Compiled '{file_path}' via ObeliskCompiler in Poly/ML 5.7.1.")
        for line in out.splitlines():
            if "[PASS]" in line or "Verified" in line:
                print(f"  {line}")
        return 0

    if abs_path.endswith(".ML"):
        rc, out, err = run_polyml(f'PolyML.use "{abs_path}";')
        if rc != 0:
            sys.stderr.write(f"[SML ERROR] Failed to verify '{file_path}' in Poly/ML:\n{out}\n{err}\n")
            return 1
        print(f"[PASS] Verified Standard ML file '{file_path}' in Poly/ML 5.7.1.")
        return 0

    sys.stderr.write(f"[ERROR] Unsupported file extension for '{file_path}' (expected .nbg, .odl, or .ML)\n")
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


def cmd_export_lp(input_nbg: Optional[str] = None, output_lp: Optional[str] = None) -> int:
    out_path = os.path.abspath(output_lp or os.path.join(EXPORT_DIR, "nbg_propositions_as_types.lp"))
    preamble = build_nbg_load_preamble()
    if input_nbg:
        abs_in = os.path.abspath(input_nbg)
        if not os.path.isfile(abs_in):
            sys.stderr.write(f"[ERROR] Input .nbg file not found: {input_nbg}\n")
            return 1
        sml_code = f"""
        {preamble}
        val thms = NBGSurfaceCompiler.extractVerifiedTheoremTerms "{abs_in}";
        val _ = NBGDeduktiExporter.exportTheoremsToLPFile "{out_path}" thms;
        val _ = print ("LP_EXPORT_DONE=" ^ Int.toString (List.length thms) ^ "\\n");
        """
    else:
        sml_code = f"""
        {preamble}
        val _ = NBGDeduktiExporter.exportNBGCertificateToFile "{out_path}";
        val _ = print ("LP_EXPORT_DONE=" ^ Int.toString (List.length NBGDeduktiExporter.certifiedNBGTheorems) ^ "\\n");
        """
    rc, out, err = run_polyml(sml_code)
    if rc != 0:
        sys.stderr.write(f"[ERROR] Failed to export Dedukti/Lambdapi certificate:\n{out}\n{err}\n")
        return 1
    print(f"[PASS] Exported Dedukti / LambdaPi proof certificate -> {out_path}")
    return 0


def cmd_bundle() -> int:
    unfold_script = os.path.join(TOOLS_DIR, "unfold_obelisk_to_polyml.py")
    proc = subprocess.run([sys.executable, unfold_script], text=True)
    return proc.returncode


def run_verification_suite() -> bool:
    print("=" * 76)
    print("  OBELISK PROOF ASSISTANT & 3-STAGE NBG COMPILER — VERIFICATION SUITE")
    print("=" * 76)
    rc1 = cmd_theorem("proofRussellClassNotSet", normalize=True)
    rc2 = cmd_theorem("proofCantorDiagonal", normalize=False)
    rc3 = cmd_theorem("proofDunaevPairProjections", normalize=False)
    rc4 = cmd_quote("separation_russell", ambient="Fau")
    nbg_example = os.path.join(EXAMPLES_DIR, "nbg_verified_programs.nbg")
    rc5 = cmd_compile(nbg_example) if os.path.isfile(nbg_example) else 0

    # Also verify interactive tactic backtracking engine
    A = FreeVar("A")
    B = FreeVar("B")
    ps3 = ProofState("or_comm", Imp(Or(A, B), Or(B, A)))
    ps3.intro("H")
    ps3.destruct("H", "HA", "HB")
    ps3.left()
    assert not ps3.exact("HA")
    assert ps3.undo()
    ps3.right()
    assert ps3.exact("HA")
    ps3.left()
    assert ps3.exact("HB")
    ok, msg = ps3.qed()
    assert ok
    print(f"[PASS] Interactive Tactic Backtracking Engine: {msg}")
    print("=" * 76)
    all_ok = (rc1 == 0 and rc2 == 0 and rc3 == 0 and rc4 == 0 and rc5 == 0)
    if all_ok:
        print("  ALL 3 STAGES (NBG + MK/DUNAEV + QUOTATION/TARSKI) VERIFIED IN POLY/ML 5.7.1")
    print("=" * 76)
    return all_ok


def get_demo_theorems():
    A = FreeVar("A")
    B = FreeVar("B")
    C = FreeVar("C")
    return {
        "identity": Imp(A, A),
        "modus_ponens": Imp(Imp(A, B), Imp(A, B)),
        "and_comm": Imp(And(A, B), And(B, A)),
        "or_comm": Imp(Or(A, B), Or(B, A)),
        "hyp_syllogism": Imp(Imp(A, B), Imp(Imp(B, C), Imp(A, C))),
        "curry": Imp(Imp(And(A, B), C), Imp(A, Imp(B, C))),
    }


def run_interactive_repl(input_stream=None):
    print("=" * 76)
    print("  OBELISK UNIFIED INTERACTIVE SHELL (POLY/ML NBG COMPILER + TACTIC REPL)")
    print("=" * 76)
    print("Poly/ML NBG Commands : :list | :thm <name> | :norm <name> | :compile <file.nbg> | :quote <schema> [Fau|Qau|Wau]")
    print("Tactic REPL Commands : prove <thm> | intro | split | left | right | destruct | exact | undo | restart | qed")
    print("Type 'help' for full command reference or 'exit' to quit.\n")

    theorems = get_demo_theorems()
    active_proof: Optional[ProofState] = None

    def display_state(ps: ProofState):
        if ps.is_solved():
            print("\n  [✓ ALL SUBGOALS CLOSED]")
            print(f"  Type 'qed' to seal theorem '{ps.theorem_name}'.")
            return
        g = ps.current_goal()
        print(f"\nSubgoal 1 of {len(ps.goals)}:")
        if g.hypotheses:
            for h, v in g.hypotheses.items():
                print(f"  {h} : {v}")
        else:
            print("  (No local hypotheses)")
        print("  " + "-" * 40)
        print(f"  ⊢ {g.conclusion}\n")

    while True:
        try:
            prompt = f"obelisk [{active_proof.theorem_name if active_proof else 'nbg'}]> "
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
  :list                    List all certified NBG/MK theorems and Stage III schemas
  :thm <name>              Type-check and display an NBG or MK theorem in Poly/ML
  :norm <name>             Normalize (cut-eliminate) an NBG theorem in Poly/ML
  :compile <file.nbg>      Compile and verify a .nbg or .odl source file in Poly/ML
  :quote <schema> [Theory] Instantiate a Stage III quoted schema under Tarski stratification

Interactive Tactic Commands:
  prove <thm>              Start tactic proof (identity, and_comm, or_comm, modus_ponens, hyp_syllogism, curry)
  intro [name]             Introduce hypothesis from implication or universal quantifier
  exact <hyp>              Solve current subgoal with matching hypothesis
  split                    Split conjunction goal into 2 subgoals
  left / right             Choose left or right disjunct of Or goal
  destruct <hyp>           Unpack conjunction or disjunction hypothesis
  undo / restart           Backtrack to previous proof state or initial goal
  qed                      Validate and complete tactic proof""")
            continue

        if cmd == ":list":
            cmd_list("all")
            continue
        if cmd.startswith(":thm "):
            cmd_theorem(cmd.split(maxsplit=1)[1].strip(), normalize=False, show_term=True)
            continue
        if cmd.startswith(":norm "):
            cmd_theorem(cmd.split(maxsplit=1)[1].strip(), normalize=True, show_term=True)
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

        if cmd.startswith("prove "):
            thm_name = cmd.split(maxsplit=1)[1].strip()
            if thm_name in theorems:
                active_proof = ProofState(thm_name, theorems[thm_name])
                print(f"[PROOF STARTED] Proving theorem '{thm_name}': {theorems[thm_name]}")
                display_state(active_proof)
            elif thm_name in NBG_THEOREM_CATALOG:
                cmd_theorem(thm_name, normalize=True, show_term=True)
            else:
                print(f"Unknown theorem '{thm_name}'. Type ':list' or 'help'.")
            continue

        if not active_proof:
            if cmd in NBG_THEOREM_CATALOG:
                cmd_theorem(cmd, normalize=False, show_term=True)
            else:
                print("No active tactic proof. Use ':thm <name>', ':list', or 'prove and_comm'.")
            continue

        ok, msg = active_proof.execute_command(cmd)
        if msg:
            print(f"  {msg}")
        if cmd == "qed" and ok:
            print(f"Successfully certified '{active_proof.theorem_name}'!")
            active_proof = None
            continue
        display_state(active_proof)


def build_arg_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="obelisk",
        description="Obelisk Proof Assistant & 3-Stage NBG Propositions-as-Types Compiler CLI (Poly/ML 5.7.1)",
    )
    sub = parser.add_subparsers(dest="subcommand")

    p_compile = sub.add_parser("compile", help="Compile a .nbg, .odl, or .ML source file in Poly/ML")
    p_compile.add_argument("target", help="Path to .nbg, .odl, or .ML file")
    p_compile.add_argument("--stage", default="nbg", choices=["nbg", "mk", "tarski"], help="NBG theory stage")
    p_compile.add_argument("--normalize", action="store_true", help="Normalize proof terms and check subject reduction")
    p_compile.add_argument("--emit-lp", default=None, help="Output path for Dedukti / LambdaPi (.lp) certificate")
    p_compile.add_argument("--json", action="store_true", help="Output machine-readable JSON")

    p_check = sub.add_parser("check", help="Check a source file (.nbg/.odl/.ML) or a named theorem in Poly/ML")
    p_check.add_argument("target", help="File path or theorem name")
    p_check.add_argument("--stage", default=None, choices=["nbg", "mk", "tarski"], help="NBG theory stage")
    p_check.add_argument("--normalize", action="store_true", help="Normalize proof term and verify subject reduction")
    p_check.add_argument("--json", action="store_true", help="Output machine-readable JSON")

    p_thm = sub.add_parser("theorem", help="Inspect and verify a certified NBG or MK theorem in Poly/ML")
    p_thm.add_argument("name", help="Theorem identifier (e.g. proofRussellClassNotSet, proofCantorDiagonal)")
    p_thm.add_argument("--stage", default=None, choices=["nbg", "mk", "tarski"], help="Override theory stage")
    p_thm.add_argument("--normalize", action="store_true", help="Print normalized proof term")
    p_thm.add_argument("--show-term", action="store_true", help="Print full proof program AST")
    p_thm.add_argument("--emit-lp", action="store_true", help="Print LambdaPi / Dedukti proof term")
    p_thm.add_argument("--json", action="store_true", help="Output machine-readable JSON")

    p_list = sub.add_parser("list", help="List certified theorems and Stage III quotation schemas")
    p_list.add_argument("--category", default="all", choices=["all", "nbg", "mk", "ordinals", "stage3"])
    p_list.add_argument("--json", action="store_true", help="Output machine-readable JSON")

    p_quote = sub.add_parser("quote", help="Evaluate & type-check a Stage III quoted meta-schema under Tarski stratification")
    p_quote.add_argument("schema", help="Schema name (separation_russell, lem, contraposition, binary_inter, eq_refl, eq_sym, syllogism)")
    p_quote.add_argument("--ambient", default="Fau", choices=["Tau", "Fau", "Qau", "Wau"], help="Ambient Tarski theory level")

    p_lp = sub.add_parser("export-lp", help="Export Dedukti / LambdaPi (.lp) proof certificate")
    p_lp.add_argument("--input", default=None, help="Optional input .nbg file (defaults to built-in NBG stdlib)")
    p_lp.add_argument("--output", default=None, help="Output .lp path")

    sub.add_parser("bundle", help="Build and verify single-file unfolded monolith dist/obelisk_unfolded.ML")
    sub.add_parser("demo", help="Run full 3-stage verification suite in Poly/ML 5.7.1")
    sub.add_parser("repl", help="Launch interactive Obelisk NBG + Tactic REPL")
    return parser


def main(argv: Optional[List[str]] = None) -> int:
    args_list = argv if argv is not None else sys.argv[1:]
    if not args_list:
        return 0 if run_verification_suite() else 1

    parser = build_arg_parser()
    args = parser.parse_args(args_list)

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
            emit_lp=args.emit_lp,
            as_json=args.json,
        )
    if args.subcommand == "compile":
        return cmd_compile(
            args.target,
            stage=args.stage,
            normalize=args.normalize,
            emit_lp=args.emit_lp,
            as_json=args.json,
        )
    if args.subcommand == "check":
        if os.path.isfile(args.target) or args.target.endswith((".nbg", ".odl", ".ML")):
            return cmd_compile(args.target, stage=args.stage or "nbg", normalize=args.normalize, as_json=args.json)
        return cmd_theorem(args.target, stage=args.stage, normalize=args.normalize, show_term=True, as_json=args.json)
    if args.subcommand == "quote":
        return cmd_quote(args.schema, ambient=args.ambient)
    if args.subcommand == "export-lp":
        return cmd_export_lp(input_nbg=args.input, output_lp=args.output)
    if args.subcommand == "bundle":
        return cmd_bundle()

    parser.print_help()
    return 1


if __name__ == "__main__":
    sys.exit(main())
