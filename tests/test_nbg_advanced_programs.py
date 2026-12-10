#!/usr/bin/env python3
"""
Unit test suite verifying examples/nbg_advanced_theorems.nbg and Dedukti export.
Architected by Gemini 4 Argon; Implemented by Gemini 3.8 Flash (TKT-631).
"""

import os
from pathlib import Path
import subprocess
import tempfile
import unittest

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
PROGRAM_DIR = os.path.join(REPO_DIR, "program")
EXAMPLES_DIR = os.path.join(REPO_DIR, "examples")
EXPORT_DIR = os.path.join(REPO_DIR, "export")


class TestNBGAdvancedPrograms(unittest.TestCase):
    def test_compile_advanced_theorems_and_export_lp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        exported = Path(scratch.name, "nbg_advanced_theorems.lp")
        sml_script = f"""
        use "{os.path.join(PROGRAM_DIR, 'libs', 'unicodedefs.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'libs', 'system_names.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'nbg/nbg_compiler.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'nbg/nbg_tactics.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'nbg/nbg_surface_compiler.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'nbg/nbg_dedukti_exporter.ML')}";
        open NBGCompiler;
        open NBGSurfaceCompiler;
        open NBGDeduktiExporter;

        val filePath = "{os.path.join(EXAMPLES_DIR, 'nbg_advanced_theorems.nbg')}";
        val res = compileSurfaceFile filePath;
        val _ = case res of
                  SurfaceCompileSuccess r =>
                    if List.length (#verifiedTheorems r) >= 5 then ()
                    else OS.Process.exit OS.Process.failure
                | SurfaceCompileFailure _ => OS.Process.exit OS.Process.failure;

        val inStream = TextIO.openIn filePath;
        val content = TextIO.inputAll inStream;
        val _ = TextIO.closeIn inStream;
        val toks = tokenize content;
        val decls = parseProgram toks;
        fun getThms [] = []
          | getThms (TheoremDecl {{ name, proofTerm, ... }} :: rest) = (name, proofTerm) :: getThms rest
          | getThms (_ :: rest) = getThms rest;
        val thms = getThms decls;
        val lpPath = "{exported}";
        val _ = exportTheoremsToLPFile lpPath thms;

        val _ = print "NBG_ADVANCED_PROGRAMS_VERIFIED_OK\\n";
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
        self.assertIn("NBG_ADVANCED_PROGRAMS_VERIFIED_OK", res.stdout)
        self.assertEqual(exported.read_bytes(), Path(EXPORT_DIR, exported.name).read_bytes())


if __name__ == "__main__":
    unittest.main()
