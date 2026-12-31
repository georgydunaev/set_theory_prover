"""The libraries of proof expressions as .mktd3 files (program/mktd3/library/nbg_*.mktd3): the pedestal accepts every proof,
and each theorem states the same as the SML proof of its name (program/mktd3/library/nbg_*.ML and program/mktd3/surface/)."""
import os
import sys
import tempfile
import unittest

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from tools.polyml import PROGRAM_DIR, build_nbg_load_preamble, proof_expression_proofs, run_polyml  # noqa: E402
from tools.sml_utils import sml_string  # noqa: E402

LAST = os.path.join(PROGRAM_DIR, "mktd3", "library", "nbg_ordinals.mktd3")   # each file uses the one before it


class NbgTheoryFiles(unittest.TestCase):
    def test_statements_and_proofs(self):
        proofs = list(proof_expression_proofs())
        rows = ", ".join(f'("{value}", {structure}.{value})' for _, structure, value in proofs)
        rc, out, err = run_polyml(f"""
        {build_nbg_load_preamble()}
        open ProofExpressions;
        val declarations = ProofExpressionReader.extractCheckedTheorems {sml_string(LAST)};
        fun pedestalTerm ty = ProofExpressionToPedestal.translateNBGTypeToDependent [] ty;
        val _ = List.app (fn (name, proof) =>
          case List.find (fn th => #name th = name) declarations of
            NONE => print ("PROBLEM=" ^ name ^ " is in no .mktd3 file\\n")
          | SOME th =>
              if DependentEval.alphaEq (pedestalTerm (#formula th)) (pedestalTerm (typeCheckWithTheory StageIII_MetaQuotation [] proof))
              then print "SAME\\n" else print ("PROBLEM=" ^ name ^ " states " ^ typeToString (#formula th) ^ "\\n")) [{rows}];
        val _ = List.app (fn (_, NONE) => print "ACCEPTED\\n" | (name, SOME m) => print ("PROBLEM=" ^ name ^ ": " ^ String.toString m ^ "\\n"))
          (ProofExpressionToPedestal.elaborateDeclarations declarations);
        """)
        self.assertEqual(rc, 0, out[-3000:] + err)
        lines = out.splitlines()
        self.assertEqual([line for line in lines if line.startswith("PROBLEM=")], [])
        self.assertGreater(len(proofs), 0)
        self.assertEqual(lines.count("SAME"), len(proofs))
        self.assertEqual(lines.count("ACCEPTED"), len(proofs))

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
