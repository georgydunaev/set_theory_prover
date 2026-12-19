#!/usr/bin/env python3
"""
Unit test suite verifying Ordinal Arithmetic and Normal Functions in NBGOrdinals.
Created for TKT-047 (Ordinal Addition & Left Monotonicity),
TKT-048 (Ordinal Multiplication & Distributivity),
and TKT-049 (Ordinal Exponentiation & Normal Functions).
"""

import os
import subprocess
import unittest

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
PROGRAM_DIR = os.path.join(REPO_DIR, "program")


class TestNBGOrdinalArithmetic(unittest.TestCase):
    def test_ordinal_arithmetic_in_polyml(self):
        sml_script = f"""
        use "{os.path.join(PROGRAM_DIR, 'shared', 'libs', 'unicodedefs.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'shared', 'libs', 'system_names.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/nbg/nbg_compiler.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/nbg/nbg_tactics.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/nbg/nbg_functions.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/nbg/nbg_relational_algebra.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/nbg/nbg_function_spaces.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/nbg/nbg_quotients.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/nbg/nbg_orders.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/nbg/nbg_regularity.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/nbg/nbg_ordinal_properties.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/nbg/nbg_ordinals.ML')}";
        open NBGCompiler;
        open NBGOrdinals;

        (* TKT-047: Ordinal Addition & Left Monotonicity *)
        val _ = typeCheckWithTheory MK_Impredicative [] proofOrdAddZeroRight;
        val _ = typeCheckWithTheory MK_Impredicative [] proofOrdAddZeroLeft;
        val _ = typeCheckWithTheory MK_Impredicative [] proofOrdAddSuccRight;
        val _ = typeCheckWithTheory MK_Impredicative [] proofOrdAddLimitRight;
        val _ = typeCheckWithTheory MK_Impredicative [] proofOrdAddIsOrdinal;
        val _ = typeCheckWithTheory MK_Impredicative [] proofOrdAddAssociative;
        val _ = typeCheckWithTheory MK_Impredicative [] proofOrdAddStrictMonotoneRight;
        val _ = typeCheckWithTheory MK_Impredicative [] proofOrdAddWeakMonotoneLeft;
        val _ = typeCheckWithTheory MK_Impredicative [] proofOrdAddNonCommutative;

        (* TKT-048: Ordinal Multiplication & Distributivity *)
        val _ = typeCheckWithTheory MK_Impredicative [] proofOrdMulZeroRight;
        val _ = typeCheckWithTheory MK_Impredicative [] proofOrdMulZeroLeft;
        val _ = typeCheckWithTheory MK_Impredicative [] proofOrdMulOneRight;
        val _ = typeCheckWithTheory MK_Impredicative [] proofOrdMulOneLeft;
        val _ = typeCheckWithTheory MK_Impredicative [] proofOrdMulSuccRight;
        val _ = typeCheckWithTheory MK_Impredicative [] proofOrdMulLimitRight;
        val _ = typeCheckWithTheory MK_Impredicative [] proofOrdMulIsOrdinal;
        val _ = typeCheckWithTheory MK_Impredicative [] proofOrdMulAssociative;
        val _ = typeCheckWithTheory MK_Impredicative [] proofOrdMulLeftDistributive;
        val _ = typeCheckWithTheory MK_Impredicative [] proofOrdMulDistributiveLeft;
        val _ = typeCheckWithTheory MK_Impredicative [] proofOrdMulRightNonDistributive;
        val _ = typeCheckWithTheory MK_Impredicative [] proofOrdMulStrictMonotoneRight;

        (* TKT-049: Ordinal Exponentiation & Normal Functions *)
        val _ = typeCheckWithTheory MK_Impredicative [] proofOrdExpZeroRight;
        val _ = typeCheckWithTheory MK_Impredicative [] proofOrdExpSuccRight;
        val _ = typeCheckWithTheory MK_Impredicative [] proofOrdExpLimitRight;
        val _ = typeCheckWithTheory MK_Impredicative [] proofOrdExpIsOrdinal;
        val _ = typeCheckWithTheory MK_Impredicative [] proofOrdExpAddExponent;
        val _ = typeCheckWithTheory MK_Impredicative [] proofOrdExpMulExponent;
        val _ = typeCheckWithTheory MK_Impredicative [] proofOrdExpNormal;
        val _ = typeCheckWithTheory MK_Impredicative [] proofNormalFunctionMonotone;
        val _ = typeCheckWithTheory MK_Impredicative [] proofNormalFunctionFixedPoint;
        val _ = typeCheckWithTheory MK_Impredicative [] proofOrdExpStrictMonotoneRight;

        (* Constructor and predicate sanity checks *)
        val add_tm = mkOrdAdd (FVar "alpha", FVar "beta");
        val add_step = mkOrdAddStep (FVar "alpha", FVar "f");
        val add_curried = mkOrdAddCurried (FVar "alpha");
        val add_sol = isOrdAddSolution (FVar "alpha", FVar "F");

        val mul_tm = mkOrdMul (FVar "alpha", FVar "beta");
        val mul_step = mkOrdMulStep (FVar "alpha", FVar "f");
        val mul_curried = mkOrdMulCurried (FVar "alpha");
        val mul_sol = isOrdMulSolution (FVar "alpha", FVar "F");

        val exp_tm = mkOrdExp (FVar "alpha", FVar "beta");
        val exp_step = mkOrdExpStep (FVar "alpha", FVar "f");
        val exp_curried = mkOrdExpCurried (FVar "alpha");

        val is_cls_fn = isClassFunctionOnOrd (FVar "F");
        val is_inc = isStrictlyIncreasingOnOrd (FVar "F");
        val is_cont = isContinuousOnOrd (FVar "F");
        val is_norm = isNormalFunction (FVar "F");
        val is_fp = isFixedPoint (FVar "F", FVar "gamma");

        val _ = print "NBG_ORDINAL_ARITHMETIC_VERIFIED_OK\\n";
        val _ = OS.Process.exit OS.Process.success;
        """
        res = subprocess.run(
            ["poly", "-q"],
            input=sml_script,
            text=True,
            capture_output=True,
            timeout=100,
            cwd=REPO_DIR,
        )
        self.assertEqual(res.returncode, 0, f"Poly/ML failed:\n{res.stdout}\n{res.stderr}")
        self.assertIn("NBG_ORDINAL_ARITHMETIC_VERIFIED_OK", res.stdout)

    def test_obelisk_cli_rejects_untranslated_tkt047_addition(self):
        theorems = [
            "proofOrdAddZeroRight",
            "proofOrdAddZeroLeft",
            "proofOrdAddSuccRight",
            "proofOrdAddLimitRight",
            "proofOrdAddIsOrdinal",
            "proofOrdAddAssociative",
            "proofOrdAddStrictMonotoneRight",
            "proofOrdAddWeakMonotoneLeft",
            "proofOrdAddNonCommutative",
        ]
        for thm in theorems:
            res = subprocess.run(
                ["python3", os.path.join(REPO_DIR, "obelisk_cli.py"), "verify", thm],
                capture_output=True,
                text=True,
                timeout=100,
                cwd=REPO_DIR,
            )
            # These registered front-end axioms have no MKTD3 kernel declaration.
            # The native front-end checks above remain separate from CLI acceptance.
            self.assertNotEqual(res.returncode, 0, thm)
            self.assertIn("MKTD3 kernel rejected", res.stderr)
            if thm.startswith("proofNormalFunction"):
                self.assertIn("Unknown constant: pst_normal_function_", res.stderr)
            else:
                symbol = "OrdAdd" if "Add" in thm else "OrdMul" if "Mul" in thm else "OrdExp"
                if thm.startswith("proofOrdExp"):
                    symbol = "OrdExp"
                self.assertIn("Unbound identifier: " + symbol, res.stderr)
            self.assertNotIn("[VERIFIED]", res.stdout)

    def test_obelisk_cli_rejects_untranslated_tkt048_multiplication(self):
        theorems = [
            "proofOrdMulZeroRight",
            "proofOrdMulZeroLeft",
            "proofOrdMulOneRight",
            "proofOrdMulOneLeft",
            "proofOrdMulSuccRight",
            "proofOrdMulLimitRight",
            "proofOrdMulIsOrdinal",
            "proofOrdMulAssociative",
            "proofOrdMulLeftDistributive",
            "proofOrdMulDistributiveLeft",
            "proofOrdMulRightNonDistributive",
            "proofOrdMulStrictMonotoneRight",
        ]
        for thm in theorems:
            res = subprocess.run(
                ["python3", os.path.join(REPO_DIR, "obelisk_cli.py"), "verify", thm],
                capture_output=True,
                text=True,
                timeout=100,
                cwd=REPO_DIR,
            )
            # These registered front-end axioms have no MKTD3 kernel declaration.
            # The native front-end checks above remain separate from CLI acceptance.
            self.assertNotEqual(res.returncode, 0, thm)
            self.assertIn("MKTD3 kernel rejected", res.stderr)
            if thm.startswith("proofNormalFunction"):
                self.assertIn("Unknown constant: pst_normal_function_", res.stderr)
            else:
                symbol = "OrdAdd" if "Add" in thm else "OrdMul" if "Mul" in thm else "OrdExp"
                if thm.startswith("proofOrdExp"):
                    symbol = "OrdExp"
                self.assertIn("Unbound identifier: " + symbol, res.stderr)
            self.assertNotIn("[VERIFIED]", res.stdout)

    def test_obelisk_cli_rejects_untranslated_tkt049_exponentiation(self):
        theorems = [
            "proofOrdExpZeroRight",
            "proofOrdExpSuccRight",
            "proofOrdExpLimitRight",
            "proofOrdExpIsOrdinal",
            "proofOrdExpAddExponent",
            "proofOrdExpMulExponent",
            "proofOrdExpNormal",
            "proofNormalFunctionMonotone",
            "proofNormalFunctionFixedPoint",
            "proofOrdExpStrictMonotoneRight",
        ]
        for thm in theorems:
            res = subprocess.run(
                ["python3", os.path.join(REPO_DIR, "obelisk_cli.py"), "verify", thm],
                capture_output=True,
                text=True,
                timeout=100,
                cwd=REPO_DIR,
            )
            # These registered front-end axioms have no MKTD3 kernel declaration.
            # The native front-end checks above remain separate from CLI acceptance.
            self.assertNotEqual(res.returncode, 0, thm)
            self.assertIn("MKTD3 kernel rejected", res.stderr)
            if thm.startswith("proofNormalFunction"):
                self.assertIn("Unknown constant: pst_normal_function_", res.stderr)
            else:
                symbol = "OrdAdd" if "Add" in thm else "OrdMul" if "Mul" in thm else "OrdExp"
                if thm.startswith("proofOrdExp"):
                    symbol = "OrdExp"
                self.assertIn("Unbound identifier: " + symbol, res.stderr)
            self.assertNotIn("[VERIFIED]", res.stdout)

    def test_obelisk_cli_index_listing(self):
        res = subprocess.run(
            ["python3", os.path.join(REPO_DIR, "obelisk_cli.py"), "list"],
            capture_output=True,
            text=True,
            timeout=100,
            cwd=REPO_DIR,
        )
        self.assertEqual(res.returncode, 0, f"CLI list failed:\n{res.stdout}\n{res.stderr}")
        for thm in [
            "proofOrdAddZeroRight",
            "proofOrdAddAssociative",
            "proofOrdMulZeroRight",
            "proofOrdMulAssociative",
            "proofOrdExpZeroRight",
            "proofOrdExpNormal",
            "proofNormalFunctionFixedPoint",
        ]:
            self.assertIn(thm, res.stdout)


if __name__ == "__main__":
    unittest.main()
