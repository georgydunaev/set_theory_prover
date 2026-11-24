#!/usr/bin/env python3
"""
Test suite verifying User Directive #15 multi-approach subproject architecture:
- approaches/foundations (Higher-Order Set & Class Theory Foundations)
- approaches/newchecker (12,137-line Sequent Calculus Engine)
- approaches/classic_checker (Morse-Kelley Sequent Calculus with Restored Code)
"""
import os
import sys
import unittest

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
if REPO_DIR not in sys.path:
    sys.path.insert(0, REPO_DIR)

from program.approaches.foundations.test_foundations import TestFoundationsApproach
from program.approaches.newchecker.test_newchecker import TestNewCheckerApproach
from program.approaches.classic_checker.test_classic_checker import TestClassicCheckerApproach

class TestMultiApproachIntegration(unittest.TestCase):
    def test_all_approaches_exist(self):
        root = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "program", "approaches"))
        self.assertTrue(os.path.isdir(os.path.join(root, "foundations")))
        self.assertTrue(os.path.isdir(os.path.join(root, "newchecker")))
        self.assertTrue(os.path.isdir(os.path.join(root, "classic_checker")))

if __name__ == "__main__":
    unittest.main()
