"""No proof of MKTD1A cites a later row of the outline (program/mktd1/outline.txt).

The citations are read from the published data of the derivations (MKTD1A/proofs/NAME.json), the order from outline.txt. A lemma without a row of its
own (sections "Congruence rules" and "Other lemmas") counts as part of the proofs that cite it.
[WHY] The data may be older than outline.txt. A theorem without a derivation is not looked at, so a new or renamed one is
checked after the next site run.
"""
import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from workspace_paths import sibling  # noqa: E402

PROOFS = Path(sibling("obeliskproofassistant.github.io")) / "MKTD1A/proofs"


def rows(outline):
    lines = (line.strip() for line in outline.splitlines())
    return [line for line in lines if line and line[0] not in "#=["]


def later_citations(rows, cited):
    """The pairs (row, later row that its proof cites); cited: name -> the names that its proof cites."""
    position = {name: i for i, name in enumerate(rows)}

    def rows_used(name):
        found, seen, todo = set(), {name}, list(cited.get(name, ()))
        while todo:
            other = todo.pop()
            if other in position:
                found.add(other)
            elif other not in seen:
                seen.add(other)
                todo += cited.get(other, ())
        return found

    return [(name, other) for name in rows for other in sorted(rows_used(name), key=position.get)
            if position[other] > position[name]]


class OutlineOrder(unittest.TestCase):
    def test_later_citations(self):
        outline = "# comment\n= A\n[pedestal]\nthm_a\nthm_b\n== B\nthm_c\n"
        self.assertEqual(rows(outline), ["thm_a", "thm_b", "thm_c"])
        cited = {"thm_a": {"lem_x"}, "lem_x": {"lem_y", "lem_x"}, "lem_y": {"thm_c"}, "thm_b": {"thm_a", "thm_c"}, "thm_c": {"thm_a"}}
        self.assertEqual(later_citations(rows(outline), cited), [("thm_a", "thm_c"), ("thm_b", "thm_c")])

    def test_mktd1(self):
        if not any(PROOFS.glob("*.json")):
            self.skipTest("the site has no data of derivations yet: they are published by the next site run")
        if not PROOFS.is_dir():
            self.skipTest("the site repository is not beside this one")
        if '"lines":' not in next(PROOFS.glob("*.json")).read_text(encoding="utf-8"):
            self.skipTest("the data of the site has its old form: it is published again by the next site run")
        cited = {file.stem: {premise for step in json.loads(file.read_text(encoding="utf-8"))["lines"]
                             for premise in step.get("premises", ()) if isinstance(premise, str)}
                 for file in PROOFS.glob("*.json")}
        self.assertTrue(any(cited.values()), "no citation found: has the form of the data changed?")
        order = rows((ROOT / "program/mktd1/outline.txt").read_text(encoding="utf-8"))
        self.assertEqual(later_citations(order, cited), [], "rows of program/mktd1/outline.txt whose proof cites a later row")


if __name__ == "__main__":
    unittest.main()
