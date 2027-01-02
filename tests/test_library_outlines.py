"""tools/library_outlines.py: the outlines of the theories of texts/, here of two small libraries."""
import re
import sys
import tempfile
import unittest
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO / "tools"))
import library_outlines

SPEC = """@ One | One | base
A comment, see https://example.org/a.
# Chapter
base/pairs | Pairs

@ Two | Two | more
# Chapter
more/uses | Uses
"""
PAIRS = f'''# texts/base/pairs.obt
# Said of the file.
#
# Not on the page.
use "{REPO}/program/mktd3/theories/mktd3_types.obt";

# the same element
# Example: x and x,
# for each x.
# Counterexample: 0 and 1.
# Defining Same: same
abbrevFm Same (A : type) (x : A) (y : A) := (Id A x y) ;
Schema same (A : type) (x : A) : (Same A x x) :=
  (refl A x) ;
abbrevTerm scaled (E : type) (c : E) (x : E) : E := x ;
abbrevTerm gzero (E : type) (e : E) : E := e ;
Example same_zero of Same : (Same Nat 0 0) := (refl 0) ;
Schema twice (E : type) (c : E) (x : E) : (Id E (scaled E c (scaled E c x)) x) := (refl E x) ;
'''
USES = '''use "../base/pairs.obt";
Schema again (A : type) (x : A) : (Same A x x) := (same A x) ;
'''


class LibraryOutlines(unittest.TestCase):
    def test_rows_links_and_files_without_a_chapter(self):
        with tempfile.TemporaryDirectory() as folder:
            texts = Path(folder) / "texts"
            for name, text in (("base/pairs", PAIRS), ("base/new_file", USES.replace("../base/", "")), ("more/uses", USES)):
                path = texts / (name + ".obt")
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text, encoding="utf-8")
            made = library_outlines.Outlines(SPEC, texts, folder)
            one, two = [made.page(library) for library in made.libraries]
        self.assertEqual(re.findall(r'<span id="([^"]+)"><span class="ol-num">([\d.]+) ', one), [("Same", "1.1"), ("same", "1.2"), ("scaled", "1.3"), ("gzero", "1.4"), ("same_zero", "1.5"), ("twice", "1.6"), ("again", "2.1")])
        self.assertIn(library_outlines.REST + " (1)", one)
        self.assertIn('# Said of the file.', one)
        self.assertNotIn("Not on the page", one)
        self.assertIn('  <span class="ol-comment"># the same element</span>', one)
        said = [one.index(text) for text in ('# the same element', ' := ', '# Example: x and x,', '# for each x.', '# Counterexample: 0 and 1.')]
        self.assertEqual(said, sorted(said), "the examples stand after the statement")
        self.assertIn('<a class="ol-name" href="../texts/base/pairs.html#L13">same</a>', one)
        self.assertIn('  <span class="ol-comment"># defining law: <a href="#same">same</a></span>\n', one)
        self.assertNotIn("# Defining", one)
        self.assertIn('href="../texts/base/pairs.html#L14" data-last="L14"', one)
        self.assertIn('href="#Same"', one)
        # the page names the files of another library at its beginning, each section the files that it uses
        line = 'use &quot;<a href="../texts/base/pairs.html">../base/pairs.obt</a>&quot;;'
        self.assertEqual((one.count("use &quot;"), two.count(line)), (1, 2))
        self.assertLess(two.index(line), two.index("Chapter"))
        # the sign of an operation leads to it and names the structure; its definition and a use without a sign show the name
        self.assertIn('<a href="#scaled" class="sym-link" title="a number times a vector of E">⋅</a>', one)
        self.assertIn("(c ⋅ (c ⋅ x)) = x", re.sub(r"<[^>]+>", "", one))
        self.assertIn("scaled(E, c, x) := x", re.sub(r"<[^>]+>", "", one))
        self.assertIn('href="../MKTD3/outline.html"', one)
        self.assertIn('href="../One/outline.html#Same"', two)
        self.assertNotIn('href="@', one + two)

    def test_a_definition_and_its_example_link_to_each_other(self):
        with tempfile.TemporaryDirectory() as folder:
            texts = Path(folder) / "texts"
            for name, text in (("base/pairs", PAIRS), ("more/uses", USES + "Counterexample other of Same : (Forall (h : (Same Nat 1 0)) -> False) := p ;\n")):
                path = texts / (name + ".obt")
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text, encoding="utf-8")
            made = library_outlines.Outlines(SPEC, texts, folder)
            one, two = [made.page(library) for library in made.libraries]
        self.assertIn('<span class="ol-kind ol-Thm">Example </span><a class="ol-name" href="../texts/base/pairs.html#L17">same_zero</a>'
                      ' <span class="ol-kind ol-Thm">of</span> <a href="#Same" class="sym-link">Same</a>\n', one)
        self.assertIn('# Example, proved: <a href="#same_zero">same_zero</a>', one)
        self.assertIn('# Counterexample, proved: <a href="../Two/outline.html#other">other</a>', one)
        self.assertIn('<span class="ol-kind ol-Thm">of</span> <a href="../One/outline.html#Same" class="sym-link">Same</a>', two)

    def test_the_library_over_mktds(self):
        spec = "@ Lib | Lib | program/mktds\nAbout.\n# Chapter\nmktds/mktds_proof_codes | Codes\nSaid of the file.\n"
        sign = lambda entry, shown: f'<a href="@{entry}" class="sym-link">{shown}</a>'     # as library_rows.ML writes it
        rows = [f"Def\tmktds/mktds_proof_codes.ML\tby_axiom\t{sign('forall', '∀')}a. {sign('by_axiom', 'by_axiom')}(a)",
                f"Def\tmktds/mktds_other.ML\tgraph\tgraph = {{pair′ | {sign('exists_in', '∃')}z ∈ pair′. isSet(z)}}",
                f"Def\tmktds/mktds_other.ML\tcode_eq\tcode_eq = {sign('site:glossary/mktds.html#code-of-a-name', '&quot;=&quot;')}",
                f"Thm\taxiom_lemma\tby_axiom and isSet are explained; see a --> b, Sigma_n and Pi_(n + 1)\t⊢ {sign('forall_sets', '∀')}a set. {sign('isSet', 'isSet')}(a)"]
        with tempfile.TemporaryDirectory() as folder:
            system = Path(folder) / "MKTDS"
            system.mkdir()
            (system / "MKTDS_outline.html").write_text("".join(f'<span id="{n}"><span class="ol-num">1.1 </span></span>' for n in ("def_isSet", "forall_sets", "exists_in", "equality")),
                                                       encoding="utf-8")
            made = library_outlines.MktdsOutline(spec, folder, rows)
            page = made.page(made.libraries[0])
        self.assertEqual(re.findall(r'<span id="([^"]+)"><span class="ol-num">([\d.]+) ', page), [("by_axiom", "1.1"), ("axiom_lemma", "1.2"), ("graph", "2.1"), ("code_eq", "2.2")])
        for text in ('# Said of the file.', library_outlines.REST + " (2)", '<a href="#by_axiom" class="sym-link">by_axiom</a>(a)',
                     '# <a href="#by_axiom" class="sym-link">by_axiom</a> and <a href="../MKTDS/outline.html#def_isSet" class="sym-link">isSet</a> are explained; see a ⟶ b, Σₙ and Πₙ₊₁',
                     '<a href="../MKTDS/outline.html#def_isSet" class="sym-link">isSet</a>(a)', '<a href="../MKTDS/outline.html#forall_sets" class="sym-link">∀</a>a set',
                     '{pair′ | <a href="../MKTDS/outline.html#exists_in" class="sym-link">∃</a>z ∈ pair′. ', '<a href="../glossary/mktds.html#code-of-a-name" class="sym-link">',
                     '\n  ∀a. '):     # the outline of MKTDS in this test has no row for this sign
            self.assertIn(text, page)

    def test_a_mktds_file_has_a_page_with_its_proofs(self):
        file = "mktds/mktds_element_induction"
        text = (library_outlines.REPO / "program" / (file + ".mktds")).read_text(encoding="utf-8").split("\n")
        shown = ["" for _ in text]
        shown[-1] = '<a class="type" href="@complement">complement</a> <a class="type" href="@no_such_lemma">x</a> <a class="keyword" href="../../words/mktds/by.html">by</a>'
        rows = [f"Def\t{file}.mktds\tcomplement\tcomplement", "Thm\telement_induction\tinduction\t⊢ x", f"File\t{file}.mktds\t\t" + "\f".join(shown)]
        with tempfile.TemporaryDirectory() as folder:
            made = library_outlines.MktdsOutline("@ Lib | Lib | program/mktds\nAbout.\n", folder, rows)
            page, (name, source), = made.page(made.libraries[0]), *made.source_pages(made.libraries[0]).items()
        first, last = map(int, re.search(rf'"{name}#L(\d+)" data-last="L(\d+)"', page).groups())
        self.assertEqual((text[first - 2], text[last]), ("proof", "qed;"))
        self.assertIn('<a class="type" href="outline.html#complement">complement</a> <span class="type">x</span> <a class="keyword" href="../words/mktds/by.html">by</a></span>', source)

    def test_definitions_that_a_program_makes_alike_are_a_closed_section(self):
        names = ["quoted_a", "quoted_b", "definition_of_a", "quoted_c", "by_axiom", "quoted_d"]
        with tempfile.TemporaryDirectory() as folder:
            made = library_outlines.MktdsOutline("@ Lib | Lib | program/mktds\nAbout.\n", folder, [f"Def\tmktds/mktds_proof_codes.ML\t{n}\t{n}" for n in names])
            page = made.page(made.libraries[0])
        self.assertEqual(re.findall(r'<span id="([^"]+)"><span class="ol-num">1.(\d+) ', page), [(n, str(i)) for i, n in enumerate(names, 1)])
        inside, = re.findall(r'<details class="ol-sec"><summary class="ol-head">4 definitions: .*?</details>', page, re.S)
        self.assertEqual(re.findall(r'<span id="([^"]+)"><span class="ol-num">', inside), names[:4])

    def test_a_very_long_statement_is_folded(self):
        folded = library_outlines.MktdsOutline.folded
        self.assertEqual(folded("a =\n  b"), "  a =\n  b\n")
        self.assertEqual(folded("a <b>=</b>\n" + "b" * 3000), '<details class="ol-long"><summary title="Show the statement">  a <b>=</b> … <span class="ol-dots">(3,004 characters)</span></summary>' + "b" * 3000 + "</details>")

    def test_the_list_of_the_libraries_can_be_read(self):
        found = library_outlines.libraries(library_outlines.SPEC.read_text(encoding="utf-8"), library_outlines.TEXTS)
        self.assertEqual([library.folder for library in found], ["Analysis", "FunctionalAnalysis", "DifferentialGeometry", "Thesis", "SelectorProofs", "ConstructibleSets"])


if __name__ == "__main__":
    unittest.main()
