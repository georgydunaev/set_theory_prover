"""The library of MKTDS in the proof checker written as a theory file, in parts (tools/check_mktds_library_in_obt.py): the first library file with
selector proofs is accepted, and the tool refuses parts that do not fit together. The whole library: run the tool."""
import io
import os
import sys
import tempfile
import unittest
from contextlib import redirect_stdout

sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "tools"))
import check_mktds_library_in_obt as library  # noqa: E402
import obt_checkers  # noqa: E402

NAMES = "double_negation_selected loeb consistency_scheme_provable consistency_scheme_not_strongly_provable".split()
DEFINITION, AXIOM = "define isSet $A : (B $A)", "axiom comprehension : (C)"
# what the pedestal wants of a part, without the theorems
GIVEN = [DEFINITION, AXIOM]


def text(lines):
    return "\n".join(lines + ["end\n"])


class TestAccept(unittest.TestCase):
    def setUp(self):
        self.parts = library.Parts()
        self.parts.accept(1, text(GIVEN + ["theorem step_7 : (D)", "scheme step_8 : (E %P) if notFree ?x %P", "theorem loeb : (F)"]),
                          text(GIVEN + ["theorem loeb : (F)"]))

    def refused(self, message, printed, expected=()):
        with self.assertRaisesRegex(obt_checkers.Rejected, message):
            self.parts.accept(2, "\n".join(printed), text(GIVEN + list(expected)))

    def test_accepted(self):
        more = "define isNew $A : (G $A)"
        self.parts.accept(2, text([more] + GIVEN + ["axiom step_7 : (D)", "axiom step_8 : (E %P) if notFree ?x %P", "theorem mine : (H)"]),
                          text([more] + GIVEN + ["theorem mine : (H)"]))
        self.assertEqual((self.parts.printed, self.parts.taken), (2, 2))

    def test_refused(self):
        self.refused("no part before proves", GIVEN + ["axiom step_7 : (Bot)", "end"])
        self.refused("no part before proves", GIVEN + ["axiom step_8 : (E %P)", "end"])                 # without its condition
        self.refused("no part before proves", GIVEN + ["axiom step_9 : (D)", "end"])
        self.refused("no part before proves", GIVEN + ["axiom step_9 : (D)", "theorem step_9 : (D)", "end"])  # from itself
        self.refused("another definition or axiom", [DEFINITION, "axiom comprehension : (Bot)", "end"])
        self.refused("another definition or axiom", GIVEN + ["axiom falsity : (Bot)", "end"])
        self.refused("another definition or axiom", GIVEN + ["axiom loeb : (F)", "end"])                # only the names step_... are taken
        self.refused("missing", [AXIOM, "end"])
        self.refused("the checker stops", GIVEN + ["error: a side condition is false"])
        self.refused("the checker stops", [])
        self.refused("printed", GIVEN + ["theorem mine : (I)", "end"], ["theorem mine : (H)"])
        self.refused("printed", GIVEN + ["end"], ["theorem mine : (H)"])

    def test_same_definition_in_all_parts(self):
        other = ["define isSet $A : (Bot)", AXIOM]
        with self.assertRaisesRegex(obt_checkers.Rejected, "another definition"):
            self.parts.accept(2, text(other), text(other))


class TestLibraryFile(unittest.TestCase):
    def test_selector_proofs(self):
        theorems = "[%s]" % ", ".join('("%s", %s)' % (n, "MKTDSSelectorProofs." + n if n == NAMES[0] else 'MKTDSTheoryFiles.theorem "%s"' % n) for n in NAMES)
        # --only leaves out the theorem with another name
        theorems = '(("left_out", MKTDSSelectorProofs.double_negation_selected) :: %s)' % theorems
        with tempfile.TemporaryDirectory(prefix="mktds_library_test_") as folder, redirect_stdout(io.StringIO()) as out:
            # small parts, so that there are several
            result = library.main(["--upto", "mktds/mktds_explicit_consistency.mktds", theorems, "--only", *NAMES, "--size", "150000", "--keep", folder])
        self.assertEqual(result, 0, out.getvalue()[-2000:])
        self.assertRegex(out.getvalue(), r"accepted, 4 theorems; [1-9]\d+ times a part took")


if __name__ == "__main__":
    unittest.main()
