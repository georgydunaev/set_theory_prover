"""No rule, axiom or theorem has the name of a symbol (docs/decided/decisions.txt, systems/rule-and-symbol-names).

Looked up in the sources, without Poly/ML: MKTD1A, and the MKTD3 library with the texts built on it.
The type checker of theory files refuses a shared name inside one file (tests/test_obt.py). What the programs define while they run is
checked by EntryNames (program/shared/libs/entry_names.ML): in the page generators, program/mktds/mktds_theorems.ML, nbgt_pedestal.ML and
base_labels.ML.
"""
import re
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PROGRAM = ROOT / "program"


def text(path):
    return path.read_text(encoding="utf-8")


def theory_names(paths):
    """(names of axioms and theorems, names of symbols) of .obt and .mktd3 files"""
    statements, symbols = {}, {}
    for path in paths:
        source = re.sub(r"#.*", "", text(path))
        for word, name in re.findall(r"^(Type|Const|Axm|Thm|Schema|Example|Counterexample|abbrev\w+|axiom|definition|(?:term )?theorem)\s+([^\s:({]+)", source, re.M):
            to = symbols if word in ("Type", "Const", "definition") or (word.startswith("abbrev") and word != "abbrevPrf") else statements
            # a file X_model.obt declares the symbols of X.obt again, some as abbreviations of proofs
            if to is symbols or not path.name.endswith("_model.obt"):
                to.setdefault(name, path.name)
        for block in re.findall(r"^(?:Type|Const)\s.*?^\s*End\s*;", source, re.M | re.S):
            for name in re.findall(r"\|-\s*\(*([^\s():;]+)", block):     # the symbols that the rules are about
                symbols.setdefault(name, path.name)
    return statements, symbols


class TestSharedNames(unittest.TestCase):
    def separate(self, statements, symbols):
        self.assertTrue(statements and symbols)
        self.assertEqual(sorted(set(statements) & set(symbols)), [])

    def test_mktd3_and_texts(self):
        self.separate(*theory_names([*sorted((PROGRAM / "mktd3/theories").glob("*.mktd3")), *sorted((ROOT / "texts").glob("*/*.obt"))]))

    def test_mktd1(self):
        # an entry has a prefix that says its kind (decision mktd1/entry-names), so it is enough that no symbol has one
        files = [p for end in ("*.ML", "*.mktd1") for p in sorted((PROGRAM / "mktd1").rglob(end))]
        symbols = {s for p in files for s in re.findall(r'\b(?:TpSymbol|CpSymbol|TpBinder|CpBinder)[ (]*"([^"]+)"', text(p))}
        self.assertGreater(len(symbols), 50)
        self.assertEqual([s for s in sorted(symbols) if re.match(r"(axm|rul|thm|lem|stm|def)_", s)], [])
        rules = {line.split("\t")[0] for line in text(ROOT / "docs/reference/proof_constructors.tsv").splitlines() if line[:1] not in ("#", "\t", "")}
        self.separate(rules, symbols)


if __name__ == "__main__":
    unittest.main()
