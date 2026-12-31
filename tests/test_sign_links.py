"""Which entry each sign of a plain formula leads to (program/shared/html/sign_links.ML), with the table of a system that has every kind of sign."""
import re
import sys
import unittest
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO))
from tools.polyml import run_polyml

PROGRAM = r'''
val _ = OS.FileSys.chDir "program";
use "shared/libs/000_use_all_libs.ML";
use "shared/html/html_common.ML";
use "shared/html/minimal_system_pages.ML";
val {signs, quantifiers, exists} =
  SignLinks.class_signs {connective = MarkedSigns.Entry, forall_in = "forall_in", forall_sets = "forall_sets", exists_in = "exists_in"};
val link = SignLinks.link {signs = signs, quantifiers = quantifiers, exists = exists, names = fn "isSet" => SOME "isSet" | "V" => SOME "V" | _ => NONE,
  constants = ["V"], brackets = {class = "class", pair = "upair", single = "singleton", image = "image"}};
use "mktds/site/mktds_signs.ML";
val scheme = MKTDSSigns.link {names = SOME, constants = []};
val _ = List.app (fn s => (print ("\nCASE " ^ MarkedSigns.html (fn e => SOME ("@" ^ e)) (scheme s) ^ "\nPLAIN " ^ MarkedSigns.plain (scheme s)))) [SCHEMES];
val _ = List.app (fn s => (print ("\nCASE " ^ MarkedSigns.html (fn e => SOME ("@" ^ e)) (link s) ^ "\nPLAIN " ^ MarkedSigns.plain (link s)))) [CASES];
'''
A, E, I, L, R = "∀", "∃", "∈", "⟨", "⟩"
CASES = [f"isSet(x) := {E}y. x {I} y", "{x | x = a}", f"{{a, b}} = {{{L}a, b{R}}}", "f[a] = p[t/x]", f"{A}x {I} a. {A}y set. {E}!z. V = V",
         f"({A}x. x = {L}x, x{R}), x", 'code("=") = isSet']

# statements of MKTDS, whose words and letters are links too; they are printed before CASES
SCHEMES = ["(P[S/x]), if S is free for x in P, and x and y are different variables", "(H, x ∈ A ⊢ ⋀[P₁, P]) infer", f"{A}b set. b = '01'b", 'c("Bot")',
           "a theorem with the open side condition C, and one that says that C holds"]


class SignLinks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        literals = lambda cases: ", ".join('"' + "".join("\\" + c if c in '"\\' else c if ord(c) < 128 else "".join(f"\\{b:03d}" for b in c.encode()) for c in s) + '"'
                                              for s in cases)
        code, out, err = run_polyml(PROGRAM.replace("SCHEMES", literals(SCHEMES)).replace("CASES", literals(CASES)), timeout=100)
        if code:
            raise AssertionError(out[-2000:] + err)
        html, plain = re.findall(r"^CASE (.*)$", out, re.M), re.findall(r"^PLAIN (.*)$", out, re.M)
        n = len(SCHEMES)
        cls.html, cls.plain, cls.schemes, cls.plain_schemes = html[n:], plain[n:], html[:n], plain[:n]

    def links(self, i, html=None):
        """(sign, entry); a variable has the number of its binder, counted in this formula"""
        found = re.findall(r'<(a href="([^"]*)"|span id="([^"]*)")[^>]*>(.*?)</', (html or self.html)[i])
        binders = [b for _, _, b, _ in found if b]
        return [(sign, f"binder {binders.index(b)}" if b else f"to {binders.index(h[1:])}" if h.startswith("#") else h[1:].removeprefix("site:glossary/math.html#"))
                for _, h, b, sign in found]

    def test_the_text_is_unchanged(self):
        self.assertEqual(self.plain, CASES)
        self.assertEqual(self.plain_schemes, SCHEMES)

    def test_letters_and_words_of_a_scheme(self):
        page = lambda name: "site:glossary/mktds.html#" + name
        letter, put = page("metavariable"), page("substitution")
        self.assertEqual(self.links(0, self.schemes),
                         [("P", letter), ("[", put), ("S", letter), ("/", put), ("x", letter), ("]", put), ("S", letter), ("is free for", "FreeFor"), ("x", letter),
                          ("P", letter), ("x", letter), ("y", letter), ("are different variables", "Distinct")])
        self.assertEqual([sign for sign, _ in self.links(1, self.schemes)], ["H", "x", "∈", "A", "⊢", "⋀", "P₁", "P"])
        self.assertEqual(self.links(2, self.schemes), [(A, "forall_sets"), ("b", "binder 0"), ("set", "isSet"), ("b", "to 0"), ("=", "equality"),
                                                       ("'01'b", page("code-of-a-name"))])
        self.assertIn(('&quot;Bot&quot;', page("code-of-a-name")), self.links(3, self.schemes))
        self.assertEqual(self.links(4, self.schemes), [("side condition C", page("side-condition")), ("C holds", page("side-condition"))])

    def test_names_and_binders(self):
        self.assertEqual(self.links(0), [("isSet", "isSet"), ("(", "isSet"), (")", "isSet"), (":=", "definition"), (E, "exists"), ("y", "binder 0"),
                                         (I, "membership"), ("y", "to 0")])

    def test_the_three_braces(self):
        self.assertEqual(self.links(1), [("{", "class"), ("x", "binder 0"), ("|", "class"), ("x", "to 0"), ("=", "equality"), ("}", "class")])
        self.assertEqual(self.links(2), [("{", "upair"), ("}", "upair"), ("=", "equality"), ("{", "singleton"), (L, "pair"), (R, "pair"), ("}", "singleton")])

    def test_an_image_is_no_substitution(self):
        self.assertEqual(self.links(3), [("[", "image"), ("]", "image"), ("=", "equality")])

    def test_quantifiers(self):
        self.assertEqual([entry for sign, entry in self.links(4) if sign[0] in A + E], ["forall_in", "forall_sets", "exists_unique"])

    def test_the_scope_ends_at_the_bracket(self):
        self.assertEqual([entry for sign, entry in self.links(5) if sign == "x"], ["binder 0", "to 0", "to 0", "to 0"])

    def test_no_link_inside_a_quotation(self):
        self.assertEqual(self.links(6), [("=", "equality")])


if __name__ == "__main__":
    unittest.main()
