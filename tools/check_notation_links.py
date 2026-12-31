#!/usr/bin/env python3
"""Check occurrence links in a generated index. Optionally list the evidence for each symbol page."""
import argparse
import csv
from collections import Counter
import functools
from html.parser import HTMLParser
import json
import re
from pathlib import Path
from urllib.parse import urldefrag

import outline_parts


class Page(HTMLParser):
    def __init__(self, source):
        super().__init__()
        self.ids = Counter()
        self.links = []
        self.parts = []
        self.anchor = None
        self.in_section = False
        self.paragraph = None
        self.summary = ""
        self.feed(source)

    def handle_starttag(self, tag, attrs):
        attrs = dict(attrs)
        if tag == "section":
            self.in_section = True
        if tag == "p" and self.in_section and not self.summary:
            self.paragraph = []
        if "id" in attrs:
            self.ids[attrs["id"]] += 1
        if tag == "a":
            self.anchor = [attrs.get("href", ""), ""]
            self.links.append(self.anchor)

    def handle_data(self, data):
        self.parts.append((data, self.anchor[0] if self.anchor else None))
        if self.paragraph is not None:
            self.paragraph.append(data)
        if self.anchor is not None:
            self.anchor[1] += data

    def handle_endtag(self, tag):
        if tag == "section":
            self.in_section = False
        if tag == "p" and self.paragraph is not None:
            self.summary = " ".join("".join(self.paragraph).split())
            self.paragraph = None
        if tag == "a":
            self.anchor = None


# [WHY] What no row of the outline declares has a page that explains it: the letters and signs of the rules
# (tools/constructor_notation.py), a word of the glossary, and a symbol.
EXPLAINED = re.compile(r"proofs/notation_[\w-]+\.html|(\.\./(glossary|MKTD3/symbols)|symbols)/[\w-]+\.html(#[\w.-]+)?")


class Outline(HTMLParser):
    """The links of the signs in an outline: each leads to a row of the outline or to a page that explains the sign.

    folder is the folder of the outline, from which its links are resolved."""
    def __init__(self, source, folder):
        super().__init__()
        self.seen = set()
        self.numbers = []
        self.in_number = False
        self.in_comment = 0   # open spans, counted from the span of a comment
        self.uses = []        # (address, stands in a comment)
        self.with_row = set()   # pages of symbols that have a row
        self.feed(source)
        # [WHY] 2026-12-11: explicit substitution phi(|t/x|) declares x after the body that uses it,
        # so a use need only resolve to a declaration somewhere on the page, not an earlier one.
        # [WHY] 2026-12-31: a sign without a row leads to a page: the arrow and the letters of a rule to their notation, the colon
        # to the glossary (PRESENTATION_RULES.md, "Formulas"). A symbol with a row leads to it; only in a comment may it lead to its page.
        for href, commented in dict.fromkeys(self.uses):
            if href.startswith("#"):
                assert href[1:] in self.seen, ("undeclared outline occurrence", href)
                continue
            assert commented or href not in self.with_row, ("outline occurrence leads to a page and not to its row", href)
            assert commented or EXPLAINED.fullmatch(href), ("undeclared outline occurrence", href)
            target, anchor = urldefrag(href)
            assert (folder / target).is_file(), ("outline occurrence leads to a missing page", href)
            assert not anchor or anchor in page_ids(folder / target), ("outline occurrence leads to a missing place", href)

    def handle_starttag(self, tag, attrs):
        attrs = dict(attrs)
        if "id" in attrs:
            self.seen.add(attrs["id"])
        if tag == "span":
            if attrs.get("class") == "ol-num":
                self.in_number = True
            if self.in_comment or attrs.get("class") == "ol-comment":
                self.in_comment += 1
        if tag == "a" and attrs.get("class") == "sym-link":
            self.uses.append((attrs["href"], bool(self.in_comment)))
            if attrs["href"].startswith("#") and "data-symbol-page" in attrs:
                self.with_row.add(attrs["data-symbol-page"])

    def handle_data(self, data):
        if self.in_number and data.strip():
            self.numbers.append(data.strip())

    def handle_endtag(self, tag):
        if tag == "span":
            self.in_number = False
            self.in_comment = max(0, self.in_comment - 1)


@functools.cache
def page_ids(path):
    return set(Page(path.read_text()).ids)


def check(root, inventory):
    site = root.parent  # the system pages are at the site root, data files in generated/
    if not __debug__:
        raise RuntimeError("Run the notation checks with Python assertions enabled")
    entries = json.loads((root / "theory_db.json").read_text())["entries"]
    rows = {r["name"]: r for r in entries}
    projection = "def_tagged_projection"
    assert "pr(s)(L)={x|TaggedElement(x,s)∈L}" in rows[projection]["formula_unicode"]
    for name, position, component in (("first", 1, "A"), ("second", 2, "B")):
        entry = f"def_{name}_projection"
        assert f"pr{position}(L)=pr(set{position})(L)" in rows[entry]["formula_unicode"], entry
        theorem = f"thm_dunaev_{name}_projection"
        assert f"pr{position}((A,B))={component}" in rows[theorem]["formula_unicode"], theorem
        html = (site / f"MKTD1A/definitions/{entry}.html").read_text()
        blocks = re.findall(r'<div class="formula-unicode">(.*?)</div>', html, re.S)
        assert blocks, entry
        for block in blocks:
            parts = Page(block).links
            assert [f"{projection}.html", "pr("] in parts, entry
            assert [f"{projection}.html", ")("] in parts, entry
    assert "TaggedElement(a,n)" in rows["def_mark"]["formula_unicode"]
    assert "∃(a∈A)(" in rows["def_mark"]["formula_unicode"]
    assert "∀(x∈A)(" in rows["def_maps_into"]["formula_unicode"]
    assert "isClassList(L)" in rows["def_class_lists"]["formula_unicode"]
    assert "(G:A→B)" in rows["def_card_less_eq"]["formula_unicode"]
    for name, head in (("equality", "FamEq"), ("membership", "FamIn")):
        entry = "def_family_" + name
        over = entry + "_over"
        assert f"{head}(F,G)⟷((Dom(F)=Dom(G))∧{head}Over(F,G,(Dom(F)∩Dom(G))))" in rows[entry]["formula_unicode"], entry
        assert [f"../MKTD1A/definitions/{over}.html", head + "Over"] in Page(rows[entry]["formula_unicode_html"]).links, entry
    assert "FamIn(f,F)" in rows["thm_dependent_product_characterization"]["formula_unicode"]
    assert "FamEq(f,g)" in rows["thm_dependent_product_extensionality"]["formula_unicode"]
    assert "FamEqOver(H,G,X)" in rows["thm_m_corecursion_unique"]["formula_unicode"]
    family = (site / "MKTD1A/definitions/def_family.html").read_text()
    dest = "def_pure_graph.html"
    blocks = [b for b in re.findall(r'<div class="formula-unicode">(.*?)</div>', family, re.S) if "isPureGraph" in b]
    assert len(blocks) == 2, "def_family"
    for block in blocks:
        assert [dest, "isPureGraph"] in Page(block).links, "def_family"
    assert (site / "MKTD1A/definitions/def_pure_graph.html").is_file()
    stage = "../MKTD1A/definitions/def_von_neumann_stage_laws.html"
    application = "../MKTD1A/symbols/valof-op.html"
    for name in ("def_von_neumann_stage_laws", "def_von_neumann_stage_graph"):
        page = Page(rows[name]["formula_unicode_html"])
        variables = [href for href, label in page.links if label == "V"]
        assert variables and all(h.startswith("#binding-") and page.ids[h[1:]] == 1 for h in variables), name
        assert len(set(variables)) == 1, name
        assert {text for href, text in page.links if href == stage} >= {"isVStageSequence", "(", ")"}, name
        if name == "def_von_neumann_stage_laws":
            assert {text for href, text in page.links if href == application} == {"(", ")"}
            uses = [i for i, part in enumerate(page.parts[:-1]) if part == ("V", variables[0])
                    and page.parts[i + 1][0].startswith("(")]
            # V(A) and V(B) in V(A) = U {Y | exists B. B in A /\ Y = P(V(B))}
            assert len(uses) == 2 and all(page.parts[i + 1] == ("(", application) for i in uses), name
            assert any("(" in label and href is None for label, href in page.parts), name
    pair = "../MKTD1A/symbols/opair-op.html"
    assert {text for href, text in Page(rows["def_value_at_arg"]["formula_unicode_html"]).links if href == pair} >= {"(", ")"}

    assert ["../MKTD1A/symbols/universal-class-const.html", "V"] in Page(rows["def_value_at_arg"]["formula_unicode_html"]).links
    assert len(Page(rows["rul_in_t"]["side_condition_unicode_html"]).links) == 2

    occurrences = Counter()
    for path in [site / "MKTD1A/outline.html", site / "MKTD2/outline.html", site / "MKTD3/outline.html",
                 *sorted((site / "MKTD1A/definitions").glob("*.html"))]:
        source = outline_parts.published(site, path.parent.name) if path.name == "outline.html" else path.read_text()
        assert chr(30) not in source and chr(31) not in source, path
        page = Page(source)
        for href, text in page.links:
            target, anchor = urldefrag(href)
            if not target and anchor.startswith(("binding-", "term-binding-")):
                assert page.ids[anchor] == 1, (path, anchor, text)
            if "symbols/" in target:
                assert (path.parent / target).is_file(), (path, target)
                if text in ("(", ")"):
                    assert not Path(target).name in {"parentheses.html", "mktd1-parentheses.html", "mktd3-parentheses.html"}, path
                if path.name == "outline.html":
                    occurrences[path.parent.name, Path(target).name] += 1
        if path.name == "outline.html":
            outline = Outline(source, path.parent)
            if path.parent.name == "MKTD3":   # section.row, as in the other systems that are printed from a theory file
                assert outline.numbers and len(set(outline.numbers)) == len(outline.numbers), path
            else:
                assert outline.numbers == [str(n + 1) for n in range(len(outline.numbers))], path
            # [WHY] The typing colon is no symbol (predicate, function or constant symbol): no outline lists or links it.
            # The text of the outline of MKTD3 is its theory file, which has no such rows.
            plain = "" if path.parent.name == "MKTD3" else (root / f"{path.parent.name}_outline.txt").read_text()
            assert not re.search(r"^Judgement ", plain, re.M), path
            assert "typing-colon" not in source, path
        if path.name == "outline.html" and path.parent.name == "MKTD1A":
            for name, kind in (("Term", "Sort"), ("Expression", "Sort Constructor"),
                               ("formula-metavariables", "Metavar"), ("variables", "Var")):
                assert re.search(rf"^{kind} +{name}(?: |$)", plain, re.M), (name, kind)
            for name in ("def_at_most_one_binder", "def_exists_unique_binder", "def_description_binder"):
                assert rows[name]["kind"] == "Definition Schema", name
                assert re.search(rf"^Def Schema +{name}$", plain, re.M), name
            # [WHY] The conditional is one closed formula, with quantifiers for its formula and its classes, and no schema.
            assert rows["def_class_conditional"]["kind"] == "Definition"
            assert re.search(r"^Def +def_class_conditional$", plain, re.M)
            assert rows["def_value_at_arg"]["kind"] == "Definition"
            assert ["#def_pure_graph", "isPureGraph"] in page.links
            assert ["#def_value_at_arg", "("] in page.links
        if path.name == "outline.html" and path.parent.name in ("MKTD2", "MKTD3"):
            application = "#Forall.elim" if path.parent.name == "MKTD3" else "#mktd3-application"   # MKTD3: the rule of the theory file
            assert [application, "("] in page.links
            assert ["#EmptySet", chr(0x2205)] in page.links
            assert not occurrences[path.parent.name, "mktd1-valof-op.html"]

    mktd3 = site / "MKTD3"
    assert not (mktd3 / "context").exists()
    empty = Page((mktd3 / "symbols/emptyset-const.html").read_text())
    # every record has its MKTD3 page; def_empty_set is also an MKTD2 record with its own MKTD2
    # page (program/mktd2/mktd2_classification.ML)
    assert any(href == "../definitions/def_empty_set.html" for href, _ in empty.links)
    assert (mktd3 / "definitions/def_empty_set.html").is_file()
    assert (site / "MKTD2/definitions/def_empty_set.html").is_file()
    empty_text = "".join(text for text, _ in empty.parts)
    for system in ("MKTD2", "MKTD3"):
        library = json.loads((root / (system + "_library.json")).read_text())
        by_name = ({r["name"]: r["statement"] for r in library["records"]} if system == "MKTD3" else
                   {r["name"]: r["statement_unicode"] for r in library["theorems"]})
        if system == "MKTD2":
            empty_statement = by_name["def_empty_set"]
        assert "∀(z∈X)" in by_name["def_subclass"], system
        assert "∃(a∈A)" in by_name["def_mark"], system
        assert "TaggedElement(a, n)" in by_name["def_mark"], system
        assert "pr(s)(L)" in by_name["def_tagged_projection"], system
        assert "TaggedElement(a, s)" in by_name["def_tagged_projection"], system
        assert "pr1(L) = pr(set1)(L)" in by_name["def_first_projection"], system
        assert "pr2(L) = pr(set2)(L)" in by_name["def_second_projection"], system
        assert "(G : A → B)" in by_name["def_card_less_eq"], system
        assert "Injective(G)" in by_name["def_card_less_eq"], system
    assert "EmptySet : Class" in empty_text and empty_statement in empty_text
    outline_links = Page(outline_parts.published(site, "MKTD3")).links
    assert ["definitions/EmptySet.html", "EmptySet"] in outline_links
    assert ["emptyset-const.html", "EmptySet"] in Page((mktd3 / "symbols/index.html").read_text()).links

    pages = sorted(site.glob("MKTD[123]*/symbols/*.html"))
    records = []
    for path in pages:
        if path.name == "index.html":
            continue
        source = path.read_text()
        for filler in ("Typed arguments as specified by the Syntactic", "See Category &amp; Syntactic/Semantic Signature above"):
            assert filler not in source, path
        page = Page(source)
        description = page.summary
        if not description and path.parent.parent == mktd3:
            declaration = re.search(r'<h2>Pedestal declaration</h2><div class="formula-unicode">(.*?)</div>', source, re.S)
            if declaration:
                text = "".join(part for part, _ in Page(declaration[1]).parts)
                if re.fullmatch(r"\w+ : .+", text):
                    description = text
        assert description, f"{path} lacks an explanation or typed declaration"
        references = sorted({url for url, _ in page.links if re.search(
            r"(^|/)(proofs|definitions|axioms|theorems|rules|statements)/", url)})
        review = []
        if not references:
            review.append("no linked index entry")
        if not any(occurrences[outline, path.name] for outline in ("MKTD1A", "MKTD3")):
            review.append("no linked use in either outline")
        records.append((str(path.relative_to(site)), description, occurrences["MKTD1A", path.name],
                        occurrences["MKTD3", path.name], " ".join(references), ", ".join(review)))
    if inventory:
        with inventory.open("w", newline="") as out:
            writer = csv.writer(out)
            writer.writerow(("page", "explanation or declaration", "MKTD1A outline links", "MKTD3 outline links", "index references", "review signals"))
            writer.writerows(records)
    print(f"Checked role-specific links and {len(records)} symbol pages.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("generated", type=Path)
    parser.add_argument("--inventory", type=Path)
    args = parser.parse_args()
    check(args.generated, args.inventory)
