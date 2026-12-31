#!/usr/bin/env python3
"""The grammars of the source formats (docs/reference/syntaxes/grammars/*.peg) derive the files of the project.

The articles docs/reference/syntaxes/*_file_syntax.tex print these grammars; tools/peg.py runs them."""
import glob
import os
import re
import subprocess
import sys
import unittest

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(REPO, "tools"))
import peg  # noqa: E402

GRAMMARS = os.path.join(REPO, "docs", "reference", "syntaxes", "grammars")
GENERATED = os.environ.get("OBELISK_GEN_DIR") or os.path.join(REPO, "..", "obeliskproofassistant.github.io", "generated")
PROOF_WORDS = ("formula", "class", "theorem", "val", "Formula", "Theorem", "Val", "type", "Type")


def grammar(name):
    return peg.Grammar(os.path.join(GRAMMARS, name + ".peg"))


def tracked(extension):
    out = subprocess.run(["git", "ls-files", "*." + extension], cwd=REPO, capture_output=True, text=True, check=True)
    return [os.path.join(REPO, name) for name in out.stdout.split()]


def read(path):
    with open(path, encoding="latin-1") as f:  # one character for each byte
        return f.read()


def refusal(g, text):
    def run():
        try:
            g.check(text)
            return ""
        except peg.Refused as problem:
            return str(problem)
    return peg.deep(run)


def nullable(g, node, known):
    kind = node[0]
    if kind == "name":
        return node[1] in known or node[1] == "end"
    if kind in ("lit", "split"):
        return False
    if kind == "seq":
        return all(nullable(g, part, known) for part in node[1])
    if kind == "or":
        return any(nullable(g, part, known) for part in node[1])
    return kind in "*?&!" or nullable(g, node[1], known)


def first_names(g, node, known):
    """The nonterminals that the expression can try before it has taken a token."""
    kind = node[0]
    if kind == "name":
        return {node[1]} & set(g.rules)
    if kind == "lit":
        return set()
    if kind == "split":
        return first_names(g, node[1], known) | first_names(g, node[2], known)
    if kind == "or":
        return set().union(*[first_names(g, part, known) for part in node[1]])
    if kind == "seq":
        found = set()
        for part in node[1]:
            found |= first_names(g, part, known)
            if not nullable(g, part, known):
                break
        return found
    return first_names(g, node[1], known)


def repeated(node):
    if node[0] in "*+":
        yield node[1]
    for part in node[1:]:
        for inner in part if isinstance(part, list) else [part]:
            if isinstance(inner, tuple):
                yield from repeated(inner)


class TestGrammars(unittest.TestCase):
    def test_every_expression_has_one_result(self):
        """No nonterminal reaches itself without taking a token, and no repeated expression is empty."""
        for path in glob.glob(os.path.join(GRAMMARS, "*.peg")):
            g, known = peg.Grammar(path), set()
            while True:
                more = {name for name, body in g.rules.items() if nullable(g, body, known)}
                if more == known:
                    break
                known = more
            reach = {name: first_names(g, body, known) for name, body in g.rules.items()}
            for _ in reach:
                for name in reach:
                    reach[name] = reach[name].union(*[reach[other] for other in reach[name]])
            with self.subTest(grammar=os.path.basename(path)):
                self.assertEqual([name for name in reach if name in reach[name]], [])
                self.assertEqual([e for body in g.rules.values() for e in repeated(body) if nullable(g, e, known)], [])
                self.assertEqual(set(g.rules) - {"file"} - g.used(list(g.rules.values())), set())  # no unused rule

    def test_every_grammar_is_printed(self):
        articles = "".join(read(p) for p in glob.glob(os.path.join(GRAMMARS, "..", "*_file_syntax.tex")))
        for path in glob.glob(os.path.join(GRAMMARS, "*.peg")):
            self.assertIn("\\grammarfile{" + os.path.basename(path)[:-4] + "}", articles)

    def test_two_theories_one_term_language(self):
        with open(os.path.join(GRAMMARS, "mktd3.peg"), encoding="utf-8") as f, \
                open(os.path.join(GRAMMARS, "mktd2.peg"), encoding="utf-8") as g:
            self.assertEqual(f.read().replace("'theory' 'MKTD3'", "'theory' 'MKTD2'"), g.read())


class TestFiles(unittest.TestCase):
    def derives(self, g, paths):
        self.assertTrue(paths)
        for path in paths:
            with self.subTest(file=os.path.relpath(path, REPO)):
                self.assertEqual(refusal(g, read(path)), "")

    def test_obt(self):
        self.derives(grammar("obt"), tracked("obt"))

    def test_obt_names_and_labels(self):
        self.assertEqual(refusal(grammar("obt"), r"Thm t : (f (\Gamma. \pi_1. A_{ij}. \omega_{12}. a_b'. (g A_{ij}))) := b;"
                                 "discouraged t : special-case use a b allowed c; discouraged b : demonstration; checked t : MKTD3 axioms a b; checked b : MKTD3;"), "")

    def test_obt_examples(self):
        self.assertEqual(refusal(grammar("obt"), "Example e of D (x : A) : (D x) := t where t := p; Section (K : A); Counterexample c of D : Not (D 0) := p; End;"), "")

    def test_mktd1(self):
        self.derives(grammar("mktd1"), tracked("mktd1"))

    def test_mktds(self):
        self.derives(grammar("mktds"), tracked("mktds"))

    def test_mktds_definitions(self):
        self.assertEqual(refusal(grammar("mktds"), 'theory MKTDS; use "mktds/library.mktds"; use "mktds/x.ML"; definition f(A, b) "" : {x | x in A /\\ x in b};'
                                 'definition c "" : f(c, c); definition p(a) "" : forall x. x in a;'), "")

    def test_mktd3(self):
        proofs, terms, files = grammar("mktd3_proofs"), grammar("mktd3"), {}
        for path in tracked("mktd3"):
            # the two languages of .mktd3 files differ in the word of the first declaration after theory and use
            words = re.sub(r"\(\*.*?\*\)|#[^\n]*|\b(theory|Theory|use)\b[^;]*;", " ", read(path), flags=re.S).split()
            # "type Sum;" of the terms says where a declaration stands; that of the proofs has an = behind the name
            proof = bool(words) and words[0] in PROOF_WORDS and not (words[0] == "type" and words[1].endswith(";"))
            files.setdefault(proof, []).append(path)
        self.derives(terms, files[False])
        self.derives(proofs, files[True])

    def test_mktd3_signs(self):
        """The signs of proof_expression_reader.ML count as the ASCII words."""
        text = "theory MKTD3; theorem t (A B : Class) (h : A ⊆ B ∧ ¬ A ∈ ω) : ∀ (x : Class). x = ∅ → (A ∪ B) = (A ∩ x) ∨ ⊤ ↔ ⊥ = h;"
        self.assertEqual(refusal(grammar("mktd3_proofs"), text.encode().decode("latin-1")), "")

    def test_mktd3_names(self):
        self.assertEqual(refusal(grammar("mktd3"), r"theory MKTD3; abbrevFm f (\Gamma_1 A_{ij} : Class) := (Id Class \Gamma_1 A_{ij});"), "")

    def test_nbgt(self):
        self.derives(grammar("nbgt"), tracked("nbgt"))

    def test_base(self):
        self.derives(grammar("base"), tracked("base"))

    def test_generated(self):
        """The formats that only generators write."""
        for name in ("NBGT.nbgt", "MKTDS.mktds", "ZFCT.zfct", "MKTD2.mktd2"):
            path = os.path.join(GENERATED, name)
            if os.path.exists(path):
                self.derives(grammar(name.split(".")[1]), [path])
            else:
                print(f"not checked: {path} does not exist")

    def test_refusals(self):
        for name, text in (
                ("obt", 'Thm t : (a := b;'), ("obt", "Type T End"), ("obt", "Example e : a := b;"), ("obt", "Example e of D := b;"), ("obt", "Thm t : a = b := c;"),
                ("obt", "Type T Computation x : T; End;"), ("obt", "discouraged t demonstration;"), ("obt", "discouraged t : weaker use;"), ("obt", "checked t : MKTD3 axioms;"),
                ("obt", r"Thm t : (f (\Gamma_{1}. a)) := b;"), ("obt", "Thm t : (f (A_{}. a)) := b;"), ("obt", "Thm t : (f (A_{i}b. a)) := b;"), ("mktd3", "constant c : Class;"),
                ("mktd3", "theory MKTD3; constant c : (Class);"), ("mktd2", "theory MKTD3;"),
                ("mktd3", r"theory MKTD3; constant \Gamma_1 : Class;"), ("mktd3", "theory MKTD3; abbrevFm f (A_{i}b : Class) := Prop;"),
                ("mktd3_proofs", "theory MKTD3; theorem t : Top;"), ("mktd1", "theory MKTD1A; lemma l : Top proof qed;"),
                ("mktd1", "theory MKTD1A; lemma l : exists x. Top proof obtain x where h : Top by r; take y; show Top by h; qed;"),
                ("mktds", 'theory MKTDS; theorem t : Bot proof qed s;'), ("mktds", 'theory MKTDS; scheme s "" : P /\\ Q \\/ P proof qed s;'),
                ("mktds", 'theory MKTDS; scheme s "" : P proof s = impI P s; qed s;'), ("mktds", 'theory MKTDS; definition f(A) : A = A;'),
                ("mktds", 'theory MKTDS; definition f() "" : Bot;'), ("mktds", 'theory MKTDS; definition c "" : c; use "mktds/x.ML";'),
                ("zfct", "theory ZFCT;"), ("nbgt", 'theory NBGT; section "a"; section "b"; section "c"; theorem t : Bot;'),
                ("base", "theory BASE; theorem t : Bot;"), ("base", "theory BASE; theorem t : a = b = c by search;"), ("base", "theory BASE; axiom a : exists x in. Bot;"),
                ("nbgt", "theory NBGT; theorem t : Bot by left;"), ("nbgt", "theory NBGT; theorem t : Bot proof fix x; qed;")):
            with self.subTest(grammar=name, text=text):
                self.assertNotEqual(refusal(grammar(name), text), "")


if __name__ == "__main__":
    unittest.main()
