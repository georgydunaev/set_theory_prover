"""#8114: one axiom list for MKTD1A and MKTD3.

Every primitive axiom rule of the MKTD1A pedestal (the rows of its axiom table whose rule ends in Ax, and the constructors
P<Name>Ax_prf of Thm.rule_principle) has a row in VerifiedTheorems.mktd1AxiomRules, and every row names a real pedestal rule; every
class-theory axiom that MKTD3 postulates (mktdAxiomTable) is the counterpart of an MKTD1A pedestal axiom or
is marked as proved in MKTD1A. The MKTD3 side (every pst_ and axm_ postulate classified) is checked when
program/mktd3/library/verified_theorems.ML loads.
"""
import re
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
AXIOM_TABLE = ROOT / "program" / "mktd1" / "pedestal" / "axiom_table.ML"
THEOREMS = ROOT / "program" / "mktd1" / "pedestal" / "07_theorems.ML"
VERIFIED = ROOT / "program" / "mktd3/library/verified_theorems.ML"


def mktd1_axiom_rules():
    src = THEOREMS.read_text(encoding="utf-8")
    start = src.index("fun rule_principle")
    end = src.index("fun principles_used", start)
    rows = re.findall(r'^ +row\d [^\n]*\("axm_\w+", "(\w+Ax)",', AXIOM_TABLE.read_text(encoding="utf-8"), re.M)
    return set(rows) | set(re.findall(r"\|\s*P(\w+Ax)_prf\b", src[start:end]))


def sml_list(name):
    src = VERIFIED.read_text(encoding="utf-8")
    start = src.index("val " + name)
    end = src.index("\n  ]", start)
    return src[start:end]


class TestMktdAxiomTable(unittest.TestCase):
    def test_every_mktd1_axiom_rule_has_a_row(self):
        rules = mktd1_axiom_rules()
        self.assertGreater(len(rules), 10)
        rows = set(re.findall(r'\("(\w+)",', sml_list("mktd1AxiomRules")))
        self.assertEqual(sorted(rules - rows), [], "MKTD1A axiom rules missing from mktd1AxiomRules")
        self.assertEqual(sorted(rows - rules), [], "mktd1AxiomRules rows that are no MKTD1A rule")

    def test_every_mktd3_axiom_is_paired(self):
        counterparts = set(re.findall(r'\("\w+", "(ax_\w+)"\)', sml_list("mktd1AxiomRules")))
        table = sml_list("mktdAxiomTable")
        for name, note in re.findall(r'\("(ax_\w+)", "[^"]*", "([^"]*)"\)', table):
            with self.subTest(axiom=name):
                self.assertTrue(name in counterparts or "MKTD1A proves it" in note,
                                name + " has no MKTD1A pedestal axiom and is not marked as proved in MKTD1A")


if __name__ == "__main__":
    unittest.main()
