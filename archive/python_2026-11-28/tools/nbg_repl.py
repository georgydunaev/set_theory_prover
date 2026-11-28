#!/usr/bin/env python3
"""
set_theory_prover/tools/nbg_repl.py
Interactive & Batch CLI Inspector for the Obelisk NBG Propositions-as-Types Compiler.
Architected & Implemented by Gemini 4 Argon (Tickets TKT-618 / TKT-625).

Supports:
  --list-theorems          List all certified NBG theorems in NBGCompiler
  --check <theorem_name>   Type-check and print statement & proof term in Poly/ML
  --normalize <thm_name>   Normalize (cut-eliminate) proof term and verify subject reduction
  --compile-file <path>    Compile a surface-language .nbg file via NBGSurfaceCompiler
"""

import argparse
import os
import subprocess
import sys

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
PROGRAM_DIR = os.path.join(REPO_DIR, "program")
NBG_COMPILER_ML = os.path.join(PROGRAM_DIR, "nbg_compiler.ML")
NBG_TACTICS_ML = os.path.join(PROGRAM_DIR, "nbg_tactics.ML")
NBG_FUNCTIONS_ML = os.path.join(PROGRAM_DIR, "nbg_functions.ML")
NBG_POWER_ML = os.path.join(PROGRAM_DIR, "nbg_power_theorems.ML")
NBG_REGULARITY_ML = os.path.join(PROGRAM_DIR, "nbg_regularity.ML")
NBG_CHOICE_ML = os.path.join(PROGRAM_DIR, "nbg_choice_theorems.ML")
NBG_LIMITATION_ML = os.path.join(PROGRAM_DIR, "nbg_limitation_of_size.ML")
NBG_ORDINAL_ML = os.path.join(PROGRAM_DIR, "nbg_ordinal_properties.ML")
NBG_SURFACE_ML = os.path.join(PROGRAM_DIR, "nbg_surface_compiler.ML")

THEOREM_REGISTRY = {
    "proofRussellClassNotSet": "proofRussellClassNotSet",
    "proofCantorDiagonal": "proofCantorDiagonal",
    "proofEmptyClassNoElements": "proofEmptyClassNoElements",
    "proofEmptySetSubclass": "proofEmptySetSubclass",
    "proofUniversalClassChar": "proofUniversalClassChar",
    "proofBinInterComm": "proofBinInterComm",
    "proofBinUnionComm": "proofBinUnionComm",
    "proofEqSym": "proofEqSym",
    "proofEqTrans": "proofEqTrans",
    "proofQuantifierSwap": "proofQuantifierSwap",
    "proofDunaevPairProjections": "proofDunaevPairProjections",
    "proofSelfInSingleton": "proofSelfInSingleton",
    "proofSelfInSucc": "proofSelfInSucc",
    "proofSubSucc": "proofSubSucc",
    "proofDiffExcludesRight": "NBGTactics.proofDiffExcludesRight",
    "proofDiffSubclassLeft": "NBGTactics.proofDiffSubclassLeft",
    "proofDunaevPairCongruence": "NBGTactics.proofDunaevPairCongruence",
    "proofSharedRightEndpointEq": "NBGFunctions.proofSharedRightEndpointEq",
    "proofSharedLeftEndpointEq": "NBGFunctions.proofSharedLeftEndpointEq",
    "proofSubclassTrans": "NBGFunctions.proofSubclassTrans",
    "proofSubRefl": "NBGPowerTheorems.proofSubRefl",
    "proofSingletonElimEq": "NBGPowerTheorems.proofSingletonElimEq",
    "proofSelfInPower": "NBGPowerTheorems.proofSelfInPower",
    "proofPowerElimSub": "NBGPowerTheorems.proofPowerElimSub",
    "proofNoSelfMembership": "NBGRegularity.proofNoSelfMembership",
    "proofNoTwoCycle": "NBGRegularity.proofNoTwoCycle",
    "proofChoiceFromNonEmptyClass": "NBGChoiceTheorems.proofChoiceFromNonEmptyClass",
    "proofSingletonChoiceEq": "NBGChoiceTheorems.proofSingletonChoiceEq",
    "proofRussellInjectsUniv": "NBGLimitationOfSize.proofRussellInjectsUniv",
    "proofUnivInjectionImpliesNotSet": "NBGLimitationOfSize.proofUnivInjectionImpliesNotSet",
    "proofEmptyIsTransitive": "NBGOrdinalProperties.proofEmptyIsTransitive",
    "proofOmegaIsSet": "NBGOrdinalProperties.proofOmegaIsSet",
    "proofZeroInOmega": "NBGOrdinalProperties.proofZeroInOmega",
    "proofOmegaSuccClosed": "NBGOrdinalProperties.proofOmegaSuccClosed",
}


def run_poly(sml_code: str) -> str:
    res = subprocess.run(
        ["poly", "-q"],
        input=sml_code,
        text=True,
        capture_output=True,
        timeout=15,
    )
    if res.returncode != 0:
        raise RuntimeError(f"Poly/ML error:\n{res.stdout}\n{res.stderr}")
    return res.stdout


def list_theorems() -> None:
    print("======================================================================")
    print("OBELISK NBG PROPOSITIONS-AS-TYPES CERTIFIED THEOREMS")
    print("======================================================================")
    for idx, name in enumerate(THEOREM_REGISTRY.keys(), start=1):
        print(f"  {idx:2d}. {name}")


def check_theorem(name: str, normalize: bool = False) -> None:
    if name not in THEOREM_REGISTRY:
        raise ValueError(f"Unknown theorem '{name}'. Use --list-theorems.")
    sml_expr = THEOREM_REGISTRY[name]
    sml_script = f"""
    use "{NBG_COMPILER_ML}";
    use "{NBG_TACTICS_ML}";
    use "{NBG_FUNCTIONS_ML}";
    use "{NBG_POWER_ML}";
    use "{NBG_REGULARITY_ML}";
    use "{NBG_CHOICE_ML}";
    use "{NBG_LIMITATION_ML}";
    use "{NBG_ORDINAL_ML}";
    open NBGCompiler;
    open NBGTactics;
    open NBGFunctions;
    open NBGPowerTheorems;
    open NBGRegularity;
    open NBGChoiceTheorems;
    open NBGLimitationOfSize;
    open NBGOrdinalProperties;
    val prf = {sml_expr};
    val ty = typeCheckWithTheory MK_Impredicative [] prf;
    val normPrf = normalizeExpr prf;
    val normTy = typeCheckWithTheory MK_Impredicative [] normPrf;
    val _ = print ("THEOREM:    {name}\\n");
    val _ = print ("FORMULA:    " ^ typeToString ty ^ "\\n");
    val _ = print ("PROOF_SIZE: " ^ Int.toString (proofSize prf) ^ "\\n");
    val _ = print ("PROOF_TERM: " ^ exprToString prf ^ "\\n");
    val _ = if {"true" if normalize else "false"} then (
      print ("NORM_SIZE:  " ^ Int.toString (proofSize normPrf) ^ "\\n");
      print ("NORM_TYPE:  " ^ typeToString normTy ^ "\\n");
      print ("NORM_TERM:  " ^ exprToString normPrf ^ "\\n")
    ) else ();
    val _ = OS.Process.exit OS.Process.success;
    """
    out = run_poly(sml_script)
    for line in out.splitlines():
        if any(line.startswith(k) for k in ("THEOREM:", "FORMULA:", "PROOF_SIZE:", "PROOF_TERM:", "NORM_")):
            print(line)


def compile_surface_file(path: str) -> None:
    abs_path = os.path.abspath(path)
    sml_script = f"""
    use "{NBG_COMPILER_ML}";
    use "{NBG_SURFACE_ML}";
    open NBGCompiler;
    open NBGSurfaceCompiler;
    val rep = compileSurfaceFile "{abs_path}";
    val _ =
      case rep of
        SurfaceCompileSuccess {{ verifiedTheorems, ... }} => (
          print ("SURFACE_COMPILE_SUCCESS: " ^ Int.toString (List.length verifiedTheorems) ^ " theorems verified\\n");
          List.app (fn {{ name, formula, proofSize, normalizedSize }} =>
            print ("  [VERIFIED] " ^ name ^ " : " ^ typeToString formula ^
                   " (size=" ^ Int.toString proofSize ^ ", norm=" ^ Int.toString normalizedSize ^ ")\\n")
          ) verifiedTheorems;
          OS.Process.exit OS.Process.success
        )
      | SurfaceCompileFailure err => (
          print ("SURFACE_COMPILE_FAILURE: " ^ err ^ "\\n");
          OS.Process.exit OS.Process.failure
        );
    """
    out = run_poly(sml_script)
    for line in out.splitlines():
        if line.startswith("SURFACE_COMPILE_") or line.lstrip().startswith("[VERIFIED]"):
            print(line)


def main() -> int:
    parser = argparse.ArgumentParser(description="Obelisk NBG Propositions-as-Types CLI Inspector")
    parser.add_argument("--list-theorems", action="store_true", help="List certified NBG theorems")
    parser.add_argument("--check", metavar="THM", help="Type-check and display a theorem")
    parser.add_argument("--normalize", metavar="THM", help="Normalize a theorem proof term and check subject reduction")
    parser.add_argument("--compile-file", metavar="PATH", help="Compile an .nbg surface-language source file")
    args = parser.parse_args()

    if args.list_theorems:
        list_theorems()
        return 0
    if args.check:
        check_theorem(args.check, normalize=False)
        return 0
    if args.normalize:
        check_theorem(args.normalize, normalize=True)
        return 0
    if args.compile_file:
        compile_surface_file(args.compile_file)
        return 0

    list_theorems()
    return 0


if __name__ == "__main__":
    sys.exit(main())
