#!/usr/bin/env python3
"""tools/unused_names.py: what is a use of a name, on small theory files, .mktd3 blocks and facts of MKTD1A."""
import os
import sys
import unittest

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, REPO)
from tools import unused_names  # noqa: E402

BASE = """
Type Bounded (A : type)
  Formation
    Box : type ;
  Introduction
    (a : Nat) |- (box a) : Box ;
    (a : Nat) |- (other a) : Box ;       # box and other: a comment is no use
  Elimination
    (b : Box) |- (open b) : Nat ;
    (b : Box) |- b : type ;
  Computation
    (a : Nat) |- (open (other a)) =COMP= a : Nat ;
End ;
Const
  plus : Nat ;
  one : Nat ;
  Computation
    (x : Nat) |- (plus x) =COMP= (plus one) : Nat ;
End ;
Axm lonely : Box ;
Axm cited : Box ;
abbrevTerm shown := (box one) ;
abbrevTerm again (x : Nat) := (again x) ;
discouraged again : reason use cited ;
Thm result : Box := (open cited) ;
"""
USER = "Thm two : Box := (plus lonely) ;\nThm sample : Box := shown ;\n"


class UnusedNames(unittest.TestCase):
    def names(self, blocks, sees):
        return {(name, kind, shown) for _, kind, name, shown in unused_names.unused(blocks, sees)}

    def test_theory_files(self):
        blocks = {"base": unused_names.obt_blocks(BASE, set())}
        alone = self.names(blocks, {"base": ["base"]})
        self.assertEqual({("other", "Symbol of Bounded", False), ("plus", "Const", False), ("lonely", "Axm", False), ("shown", "Def", False),
                          ("again", "Def", False)}, alone)
        blocks["user"] = unused_names.obt_blocks(USER, {"sample"})
        both = self.names(blocks, {"base": ["base"], "user": ["base", "user"]})
        self.assertEqual({("other", "Symbol of Bounded", False), ("shown", "Def", True), ("again", "Def", False)}, both)
        self.assertEqual(alone, self.names(blocks, {"base": ["base"], "user": ["user"]}), "a file that does not use the other one cites nothing of it")

    def test_facts_of_mktd1a(self):
        facts = "\n".join("\t".join(row) for row in [
            ("entry", "def_a", "Def"), ("symbol", "def_a", "p A"), ("shows", "def_a", "p A"),
            ("entry", "def_b", "Def"), ("symbol", "def_b", "p B"), ("shows", "thm_t", "p B"),
            ("entry", "lem_c", "Lem"), ("entry", "lem_d", "Lem"), ("entry", "lem_e", "Lem"), ("entry", "lem_made", "Lem"),
            ("entry", "thm_t", "Thm"), ("cites", "thm_t", "lem_c"), ("same", "thm_t", "lem_d"), ("cites", "lem_e", "lem_e"), ("rule", "PCut_prf")])
        found = dict(unused_names.mktd1a_unused(facts, {"lem_e"}, ["Cut", "Credo"]))
        self.assertEqual([["Credo"], ["def_a"], [], ["lem_e"], ["lem_made"]], list(found.values()))


if __name__ == "__main__":
    unittest.main()
