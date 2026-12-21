#!/usr/bin/env python3
"""
Unit test suite for Morse-Kelley (MK) vs von Neumann-Bernays-Godel (NBG)
class comprehension quantifier bounds and telemetry logging.
Implements Ticket 7442 (ID 10442) and Ticket 7441 (ID 10441).
"""

import os
import subprocess
import unittest

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
PROGRAM_DIR = os.path.join(REPO_DIR, "program")


class TestMKComprehensionQuantifierBounds(unittest.TestCase):
    def run_poly(self, sml_code: str) -> subprocess.CompletedProcess:
        return subprocess.run(
            ["poly", "-q", "--error-exit"],
            input=sml_code + "\nval _ = OS.Process.exit OS.Process.success;\n",
            text=True,
            capture_output=True,
            timeout=100,
        )

    def test_predicative_set_sort_comprehension_bounds_accepted_in_nbg(self):
        """Quantifiers bounded by SetSort inside class comprehension {x | phi(x)}
        must satisfy isPredicativeFormula and compile in Stage I (NBG_Predicative)."""
        sml = f"""
        use "{os.path.join(PROGRAM_DIR, 'shared', 'libs', 'unicodedefs.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'shared', 'libs', 'system_names.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/nbg/nbg_compiler.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/nbg/nbg_surface_compiler.ML')}";
        open NBGCompiler;
        open NBGSurfaceCompiler;

        val src =
          "theory NBG_Predicative; " ^
          "formula PredSub = forall (A:Class). forall (z:Class). z in {{ x | forall (y:Set). y in x -> y in A }}; " ^
          "theorem thm_pred_compr : forall (A:Class). forall (z:Class). " ^
          "  z in {{ x | forall (y:Set). y in x -> y in A }} -> " ^
          "  (Set(z) /\\\\ (forall (y:Set). y in z -> y in A)) = " ^
          "  Lam (A:Class) => Lam (z:Class) => " ^
          "    fst(compr(x. forall (y:Set). y in x -> y in A, z));";

        val _ =
          case compileSurfaceString src of
            SurfaceCompileSuccess {{ verifiedTheorems, ... }} =>
              print ("PRED_COMPR_OK=" ^ Int.toString (List.length verifiedTheorems) ^ "\\n")
          | SurfaceCompileFailure err =>
              print ("PRED_COMPR_ERR=" ^ err ^ "\\n");
        """
        res = self.run_poly(sml)
        self.assertEqual(res.returncode, 0, res.stderr)
        self.assertIn("PRED_COMPR_OK=1", res.stdout)

    def test_impredicative_class_sort_comprehension_rejected_in_nbg_predicative(self):
        """Quantifiers over ClassSort inside {x | phi(x)} must be rejected in
        Stage I (NBG_Predicative) by isPredicativeFormula."""
        sml = f"""
        use "{os.path.join(PROGRAM_DIR, 'shared', 'libs', 'unicodedefs.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'shared', 'libs', 'system_names.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/nbg/nbg_compiler.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/nbg/nbg_surface_compiler.ML')}";
        open NBGCompiler;
        open NBGSurfaceCompiler;

        val src =
          "theory NBG_Predicative; " ^
          "theorem bad_impred_in_nbg : forall (z:Class). " ^
          "  z in {{ x | forall (Y:Class). x in Y -> x in Y }} -> " ^
          "  (Set(z) /\\\\ (forall (Y:Class). z in Y -> z in Y)) = " ^
          "  Lam (z:Class) => " ^
          "    fst(compr(x. forall (Y:Class). x in Y -> x in Y, z));";

        val _ =
          case compileSurfaceString src of
            SurfaceCompileSuccess _ => print "UNEXPECTED_SUCCESS\\n"
          | SurfaceCompileFailure err => print ("EXPECTED_REJECT=" ^ err ^ "\\n");
        """
        res = self.run_poly(sml)
        self.assertEqual(res.returncode, 0, res.stderr)
        self.assertIn("EXPECTED_REJECT=", res.stdout)
        self.assertIn("Predicative Comprehension violation", res.stdout)

    def test_impredicative_class_sort_comprehension_accepted_in_mk_impredicative(self):
        """In Stage II (MK_Impredicative), universal and existential quantifiers
        over ClassSort inside {x | phi(x)} must compile and verify cleanly."""
        sml = f"""
        use "{os.path.join(PROGRAM_DIR, 'shared', 'libs', 'unicodedefs.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'shared', 'libs', 'system_names.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/nbg/nbg_compiler.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/nbg/nbg_surface_compiler.ML')}";
        open NBGCompiler;
        open NBGSurfaceCompiler;

        val src =
          "theory MK_Impredicative; " ^
          "theorem mk_forall_class_compr : forall (z:Class). " ^
          "  z in {{ x | forall (Y:Class). x in Y -> x in Y }} -> " ^
          "  (Set(z) /\\\\ (forall (Y:Class). z in Y -> z in Y)) = " ^
          "  Lam (z:Class) => " ^
          "    fst(compr(x. forall (Y:Class). x in Y -> x in Y, z)); " ^
          "theorem mk_exists_class_compr : forall (z:Class). " ^
          "  z in {{ x | exists (Y:Class). x in Y }} -> " ^
          "  (Set(z) /\\\\ (exists (Y:Class). z in Y)) = " ^
          "  Lam (z:Class) => " ^
          "    fst(compr(x. exists (Y:Class). x in Y, z));";

        val _ =
          case compileSurfaceString src of
            SurfaceCompileSuccess {{ verifiedTheorems, ... }} =>
              print ("MK_IMPRED_OK=" ^ Int.toString (List.length verifiedTheorems) ^ "\\n")
          | SurfaceCompileFailure err =>
              print ("MK_IMPRED_ERR=" ^ err ^ "\\n");
        """
        res = self.run_poly(sml)
        self.assertEqual(res.returncode, 0, res.stderr)
        self.assertIn("MK_IMPRED_OK=2", res.stdout)


if __name__ == "__main__":
    unittest.main()
