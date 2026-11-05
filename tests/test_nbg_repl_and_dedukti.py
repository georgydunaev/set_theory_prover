#!/usr/bin/env python3
"""
Unit test suite verifying Gemini 4 Argon's:
  - program/nbg_tactics.ML (Tactic combinators, De Morgan, Dunaev Relational Algebra)
  - program/nbg_dedukti_exporter.ML & export/nbg_propositions_as_types.lp
  - tools/nbg_repl.py CLI inspector & normalizer
"""

import os
import subprocess
import unittest

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
PROGRAM_DIR = os.path.join(REPO_DIR, "program")
TOOLS_DIR = os.path.join(REPO_DIR, "tools")
EXPORT_LP = os.path.join(REPO_DIR, "export", "nbg_propositions_as_types.lp")


class TestNBGReplAndDedukti(unittest.TestCase):
    def test_nbg_tactics_and_dedukti_in_polyml(self):
        sml_script = f"""
        use "{os.path.join(PROGRAM_DIR, 'nbg_compiler.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'nbg_tactics.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'nbg_dedukti_exporter.ML')}";
        open NBGCompiler;
        open NBGTactics;
        open NBGDeduktiExporter;

        val pA = TSet (FVar "A");
        val pB = TSet (FVar "B");
        val pC = TSet (FVar "C");

        val _ = typeCheck [] (proofIffRefl pA);
        val _ = typeCheck [] (proofIffSym pA pB);
        val _ = typeCheck [] (proofIffTrans pA pB pC);
        val _ = typeCheck [] (proofContraposition pA pB);
        val _ = typeCheck [] (proofDeMorganNotOr pA pB);
        val _ = typeCheck [] (proofDeMorganAndNotToNotOr pA pB);
        val _ = typeCheck [] proofDiffExcludesRight;
        val _ = typeCheck [] proofDiffSubclassLeft;
        val cPrf = proveFromComprehension "x" (TIn (FVar "x", FVar "A")) (FVar "z");
        val _ = typeCheck [] cPrf;
        val _ = typeCheck [] proofDunaevPairCongruence;

        val cart = mkDunaevCartesian (FVar "A", FVar "B");
        val conv = mkConverseRel (FVar "R");
        val comp = mkRelComp (FVar "S", FVar "R");
        val _ = case (cart, conv, comp) of
            (CKappa (_, TSigma (_, ClassSort, _)),
             CKappa (_, TSigma (_, ClassSort, _)),
             CKappa (_, TSigma (_, ClassSort, _))) => ()
          | _ => OS.Process.exit OS.Process.failure;

        val cert = generateNBGCertificate ();
        val _ = if String.size cert > 1000 then print "NBG_TACTICS_AND_DEDUKTI_OK\\n"
                else OS.Process.exit OS.Process.failure;
        val _ = OS.Process.exit OS.Process.success;
        """
        res = subprocess.run(
            ["poly", "-q"],
            input=sml_script,
            text=True,
            capture_output=True,
            timeout=15,
        )
        self.assertEqual(res.returncode, 0, f"Poly/ML failed:\n{res.stdout}\n{res.stderr}")
        self.assertIn("NBG_TACTICS_AND_DEDUKTI_OK", res.stdout)
        self.assertTrue(os.path.isfile(EXPORT_LP))

    def test_nbg_repl_cli(self):
        repl_py = os.path.join(TOOLS_DIR, "nbg_repl.py")
        res = subprocess.run(
            ["python3", repl_py, "--normalize", "proofCantorDiagonal"],
            text=True,
            capture_output=True,
            timeout=15,
        )
        self.assertEqual(res.returncode, 0, f"CLI failed:\n{res.stdout}\n{res.stderr}")
        self.assertIn("THEOREM:    proofCantorDiagonal", res.stdout)
        self.assertIn("NORM_SIZE:", res.stdout)


if __name__ == "__main__":
    unittest.main()
