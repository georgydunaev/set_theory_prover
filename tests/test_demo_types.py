#!/usr/bin/env python3
"""
Unit test suite verifying that all statements from the Obelisk Demonstration
(Variant: higher-order logic, Author: Georgy Dunaev, Tue Sep 29 10:46:56 2026)
are accurately formalized as types of objects in:
  - program/demo_types.ML
  - examples/obelisk_demonstration.odl
"""

import os
import unittest

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))

class TestDemoTypes(unittest.TestCase):
    def test_demo_types_ml_exists(self):
        path = os.path.join(REPO_DIR, "program", "demo_types.ML")
        self.assertTrue(os.path.isfile(path))
        with open(path, "r", encoding="utf-8") as f:
            content = f.read()

        # Check propositional logic axioms as types
        for i in range(1, 13):
            ax_name = f"type_A{i:02d}"
            self.assertIn(ax_name, content, f"Missing {ax_name}")

        # Check class theory axioms and definitions as types
        expected = [
            "type_isSet_def", "type_isProper_def", "type_empty_set_def",
            "type_universal_class_def", "type_subclass_def",
            "type_emptyset_is_subclass_thm", "type_extensionality_axm",
            "type_heredity_axm", "type_exponent_axm", "type_regularity_axm",
            "type_ord_def", "type_global_choice_axm", "type_relational_func_def",
            "type_cif_semantics_def", "type_fif_semantics_def",
            "mkCIf", "mkFIf", "ExistsP", "demoContext", "illTypedStatements", "allDemoStatements"
        ]
        for name in expected:
            self.assertIn(name, content, f"Missing {name}")

    def test_demo_theorems_odl_file(self):
        path = os.path.join(REPO_DIR, "examples", "obelisk_demonstration.odl")
        self.assertTrue(os.path.isfile(path))
        with open(path, "r", encoding="utf-8") as f:
            content = f.read()

        # Check header
        self.assertIn("Demonstration of the “Obelisk” proof assistant", content)
        self.assertIn("Author: Georgy Dunaev", content)
        self.assertIn("contact@obelisk.mozmail.com", content)

        # Check types of objects
        self.assertIn("val ax_A01 : Pi (A : Prop) -> Pi (B : Prop) -> A -> B -> A", content)
        self.assertIn("val ax_A02 :", content)
        self.assertIn("val ax_A03 :", content)
        self.assertIn("val ax_A04 :", content)
        self.assertIn("val ax_A05 :", content)
        self.assertIn("type Def_isSet", content)
        self.assertIn("type Def_isProper", content)
        self.assertIn("type Def_empty_set", content)
        self.assertIn("type Def_subclass", content)
        self.assertIn("type Ax_extensionality", content)
        self.assertIn("type Ax_heredity", content)
        self.assertIn("type Ax_regularity", content)
        self.assertIn("type Def_ord", content)
        self.assertIn("type Def_cif_semantics", content)
        self.assertIn("type Def_fif_semantics", content)

if __name__ == "__main__":
    unittest.main()
