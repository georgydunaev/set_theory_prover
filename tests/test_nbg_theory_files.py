"""The libraries of proof expressions (program/mktd3/library/nbg_*.mktd3): the pedestal accepts every proof, and its normal form
for the same statement."""
import os
import sys
import tempfile
import unittest

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from tools.polyml import NBG_LIBRARY, build_nbg_load_preamble, nbg_theorem_files, run_polyml  # noqa: E402
from tools.sml_utils import sml_string  # noqa: E402


class NbgTheoryFiles(unittest.TestCase):
    def test_proofs(self):
        rc, out, err = run_polyml(f"""
        {build_nbg_load_preamble()}
        val declarations = ProofExpressionReader.extractCheckedTheorems {sml_string(NBG_LIBRARY)};
        fun normal (d : ProofExpressionReader.CheckedTheorem) : ProofExpressionReader.CheckedTheorem =
          {{ name = #name d, theoryName = #theoryName d, theory = #theory d, formula = #formula d,
            proofTerm = ProofExpressions.normalizeExpr (#proofTerm d), proofSize = #proofSize d, normalizedSize = #normalizedSize d }};
        fun report word = List.app (fn (name, NONE) => print (word ^ "=" ^ name ^ "\\n") | (name, SOME m) => print ("PROBLEM=" ^ name ^ ": " ^ String.toString m ^ "\\n"));
        val _ = report "ACCEPTED" (ProofExpressionToPedestal.elaborateDeclarations declarations);
        val _ = report "NORMAL" (ProofExpressionToPedestal.elaborateDeclarations (List.map normal declarations));
        """)
        self.assertEqual(rc, 0, out[-3000:] + err)
        lines = out.splitlines()
        self.assertEqual([line for line in lines if line.startswith("PROBLEM=")], [])
        names = sorted(nbg_theorem_files())
        self.assertGreater(len(names), 0)
        for word in ("ACCEPTED", "NORMAL"):
            self.assertEqual(sorted(line.split("=", 1)[1] for line in lines if line.startswith(word + "=")), names)

    def test_library_theorem_needs_its_own_statement(self):
        """`library theorem` is believed by the reader; the pedestal refuses a proof that cites a wrong statement."""
        def verdict(statement):
            with tempfile.TemporaryDirectory() as tmp:
                path = os.path.join(tmp, "a.mktd3")
                with open(path, "w", encoding="utf-8") as f:
                    f.write(f"theory MKTD3;\nlibrary theorem thm_emptyset_is_set : {statement};\n"
                            f"theorem t : {statement} = thm_emptyset_is_set;\n")
                rc, out, err = run_polyml(f"""
                {build_nbg_load_preamble()}
                val [(_, result)] = ProofExpressionToPedestal.elaborateDeclarations (ProofExpressionReader.extractCheckedTheorems {sml_string(path)});
                val _ = print (case result of NONE => "RESULT=accepted\\n" | SOME _ => "RESULT=refused\\n");
                """)
            self.assertEqual(rc, 0, out[-3000:] + err)
            return next(line for line in out.splitlines() if line.startswith("RESULT="))[7:]
        self.assertEqual(verdict("isSet(0)"), "accepted")
        self.assertEqual(verdict("Bot"), "refused")


if __name__ == "__main__":
    unittest.main()
