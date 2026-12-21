#!/usr/bin/env python3
"""Check occurrence links in a generated index. Optionally list the evidence for each symbol page."""
import argparse
import csv
from collections import Counter
from html.parser import HTMLParser
import json
import re
from pathlib import Path
from urllib.parse import urldefrag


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


class Outline(HTMLParser):
    def __init__(self, source):
        super().__init__()
        self.seen = set()
        self.numbers = []
        self.in_number = False
        self.uses = []
        self.feed(source)
        # [WHY] 2026-12-11: explicit substitution phi(|t/x|) declares x after the body that uses it,
        # so a use need only resolve to a declaration somewhere on the page, not an earlier one.
        for href in self.uses:
            assert href.startswith("#") and href[1:] in self.seen, ("undeclared outline occurrence", href)

    def handle_starttag(self, tag, attrs):
        attrs = dict(attrs)
        if "id" in attrs:
            self.seen.add(attrs["id"])
        if tag == "span" and attrs.get("class") == "ol-num":
            self.in_number = True
        if tag == "a" and attrs.get("class") == "sym-link":
            self.uses.append(attrs["href"])

    def handle_data(self, data):
        if self.in_number and data.strip():
            self.numbers.append(int(data))

    def handle_endtag(self, tag):
        if tag == "span":
            self.in_number = False


def check(root, inventory):
    site = root.parent  # the system pages are at the site root, data files in generated/
    if not __debug__:
        raise RuntimeError("Run the notation checks with Python assertions enabled")
    entries = json.loads((root / "theory_db.json").read_text())["sections"]
    rows = {r["name"]: r for section in entries for r in section["entries"]}
    projection = "def_tagged_projection"
    assert "pr(s)(L)={x|TaggedElement(x,s)∈L}" in rows[projection]["formula_unicode"]
    for name, position, component in (("first", 1, "A"), ("second", 2, "B")):
        entry = f"def_{name}_projection"
        assert f"pr{position}(L)=pr(set{position})(L)" in rows[entry]["formula_unicode"], entry
        theorem = f"thm_dunaev_{name}_projection"
        assert f"pr{position}((A,B))={component}" in rows[theorem]["formula_unicode"], theorem
        html = (site / f"MKTD1/definitions/{entry}.html").read_text()
        for view in ("unicode", "ansii", "latex"):
            blocks = re.findall(r'<div class="formula-' + view + r'">(.*?)</div>', html, re.S)
            assert blocks, (entry, view)
            for block in blocks:
                if view == "latex":
                    assert r"\href{def_tagged_projection.html}{\mathrm{pr}(}" in block, (entry, view)
                else:
                    parts = Page(block).links
                    assert [f"{projection}.html", "pr("] in parts, (entry, view)
                    assert [f"{projection}.html", ")("] in parts, (entry, view)
    assert "TaggedElement(a,n)" in rows["def_mark"]["formula_unicode"]
    assert "∃(a∈A)(" in rows["def_mark"]["formula_unicode"]
    assert "∀(x∈A)(" in rows["def_maps_into"]["formula_unicode"]
    assert "ClassList(L)" in rows["def_class_lists"]["formula_unicode"]
    assert "(G:A→B)" in rows["def_card_less_eq"]["formula_unicode"]
    for name, head in (("equality", "FamEq"), ("membership", "FamIn")):
        entry = "def_family_" + name
        over = entry + "_over"
        assert f"{head}(F,G)⟷{head}Over(F,G,Dom(G))" in rows[entry]["formula_unicode"], entry
        assert [f"../MKTD1/definitions/{over}.html", head + "Over"] in Page(rows[entry]["formula_unicode_html"]).links, entry
    assert "FamIn(f,F)" in rows["thm_dependent_product_characterization"]["formula_unicode"]
    assert "FamEq(f,g)" in rows["thm_dependent_product_extensionality"]["formula_unicode"]
    assert "FamEqOver(H,G,X)" in rows["thm_m_corecursion_unique"]["formula_unicode"]
    family = (site / "MKTD1/definitions/def_family.html").read_text()
    dest = "def_pure_graph.html"
    for view in ("unicode", "ansii", "latex"):
        blocks = [b for b in re.findall(r'<div class="formula-' + view + r'">(.*?)</div>', family, re.S)
                  if "PureGraph" in b]
        assert len(blocks) == 2, ("def_family", view)
        for block in blocks:
            if view == "latex":
                # [WHY] b6feafd (2026-12-08): the LaTeX printer sets PureGraph upright.
                assert r"\href{" + dest + r"}{\mathrm{PureGraph}}" in block, ("def_family", view)
            else:
                assert [dest, "PureGraph"] in Page(block).links, ("def_family", view)
    assert (site / "MKTD1/definitions/def_pure_graph.html").is_file()
    stage = "../MKTD1/definitions/def_von_neumann_stage_laws.html"
    application = "../MKTD1/symbols/valof-op.html"
    for name in ("def_von_neumann_stage_laws", "def_von_neumann_stage_graph"):
        page = Page(rows[name]["formula_unicode_html"])
        variables = [href for href, label in page.links if label == "V"]
        assert variables and all(h.startswith("#binding-") and page.ids[h[1:]] == 1 for h in variables), name
        assert len(set(variables)) == 1, name
        assert {text for href, text in page.links if href == stage} >= {"VStageLaws", "(", ")"}, name
        if name == "def_von_neumann_stage_laws":
            assert {text for href, text in page.links if href == application} == {"(", ")"}
            uses = [i for i, part in enumerate(page.parts[:-1]) if part == ("V", variables[0])
                    and page.parts[i + 1][0].startswith("(")]
            # V(A) and V(B) in V(A) = U {Y | exists B. B in A /\ Y = P(V(B))}
            assert len(uses) == 2 and all(page.parts[i + 1] == ("(", application) for i in uses), name
            assert any("(" in label and href is None for label, href in page.parts), name
        latex = rows[name]["formula_latex_linked"]
        declaration = re.findall(r"\\cssId\{([^}]+)\}\{V\}", latex)
        bound_uses = re.findall(r"\\href\{([^}]+)\}\{V\}", latex)
        assert len(declaration) == 1 and set(bound_uses) == {"#" + declaration[0]}, name
    pair = "../MKTD1/symbols/opair-op.html"
    assert {text for href, text in Page(rows["def_value_at_arg"]["formula_unicode_html"]).links if href == pair} >= {"(", ")"}

    assert ["../MKTD1/symbols/universal-class-const.html", "V"] in Page(rows["def_value_at_arg"]["formula_unicode_html"]).links
    assert len(Page(rows["rul_in_t"]["side_condition_unicode_html"]).links) == 2

    occurrences = Counter()
    for path in [site / "MKTD1/outline.html", site / "MKTD2/outline.html", site / "MKTD3/outline.html",
                 *sorted((site / "MKTD1/sections").glob("sec-*.html")), site / "MKTD1/definitions/def_von_neumann_stage_laws.html"]:
        source = path.read_text()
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
            outline = Outline(source)
            assert outline.numbers == list(range(1, len(outline.numbers) + 1)), path
            plain = (root / f"{path.parent.name}_outline.txt").read_text()
            # [WHY] The typing colon is no symbol (predicate, function or constant symbol): no outline lists or links it.
            assert not re.search(r"^Judgement ", plain, re.M), path
            assert "typing-colon" not in source, path
        if path.name == "outline.html" and path.parent.name == "MKTD1":
            for name, kind in (("Term", "Sort"), ("Expression", "Sort Schema"),
                               ("formula-metavariables", "Metavar"), ("variables", "Var")):
                assert re.search(rf"^{kind} +{name}(?: |$)", plain, re.M), (name, kind)
            for name in ("def_at_most_one_binder", "def_exists_unique_binder",
                         "def_description_binder", "def_class_conditional"):
                assert rows[name]["kind"] == "Definition Schema", name
                assert re.search(rf"^Def Schema +{name}$", plain, re.M), name
            assert rows["def_value_at_arg"]["kind"] == "Definition"
            assert ["#def_pure_graph", "PureGraph"] in page.links
            assert ["#def_value_at_arg", "("] in page.links
        if path.name == "outline.html" and path.parent.name in ("MKTD2", "MKTD3"):
            assert ["#mktd3-application", "("] in page.links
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
    records = json.loads((root / "MKTD3_library.json").read_text())["theorems"]
    for system in ("MKTD2", "MKTD3"):
        library = json.loads((root / (system + "_library.json")).read_text())["theorems"]
        by_name = {r["name"]: r["statement_unicode"] for r in library}
        assert "∀(z∈X)" in by_name["def_subclass"], system
        assert "∃(a∈A)" in by_name["def_mark"], system
        assert "TaggedElement(a, n)" in by_name["def_mark"], system
        assert "pr(s)(L)" in by_name["def_tagged_projection"], system
        assert "TaggedElement(a, s)" in by_name["def_tagged_projection"], system
        assert "pr1(L) = pr(set1)(L)" in by_name["def_first_projection"], system
        assert "pr2(L) = pr(set2)(L)" in by_name["def_second_projection"], system
        assert "(G : A → B)" in by_name["def_card_less_eq"], system
        assert "Injective(G)" in by_name["def_card_less_eq"], system
    empty_definition = next(record for record in records if record["name"] == "def_empty_set")
    assert "EmptySet : Class" in empty_text and empty_definition["statement_unicode"] in empty_text
    # [WHY] (operator, 2026-12-18) a symbol row's number links to its symbol page, its name to its
    # definition in the outline
    outline_links = Page((mktd3 / "outline.html").read_text()).links
    assert ["#def_empty_set", "EmptySet"] in outline_links
    assert any(href == "symbols/emptyset-const.html" and text.strip().isdigit() for href, text in outline_links)
    assert ["emptyset-const.html", "EmptySet"] in Page((mktd3 / "symbols/index.html").read_text()).links

    pages = sorted(site.glob("MKTD*/symbols/*.html"))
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
            declaration = re.search(r'<h2>Kernel declaration</h2><div class="formula-unicode">(.*?)</div>', source, re.S)
            if declaration:
                text = "".join(part for part, _ in Page(declaration[1]).parts)
                if re.fullmatch(r"\w+ : .+", text):
                    description = text
        assert description, f"{path} lacks an explanation or typed declaration"
        references = sorted({url for url, _ in page.links if "proofs/" in url
                             or "sections/sec-" in url or "../definitions/" in url})
        review = []
        if not references:
            review.append("no linked index entry")
        if not any(occurrences[outline, path.name] for outline in ("MKTD1", "MKTD3")):
            review.append("no linked use in either outline")
        records.append((str(path.relative_to(site)), description, occurrences["MKTD1", path.name],
                        occurrences["MKTD3", path.name], " ".join(references), ", ".join(review)))
    if inventory:
        with inventory.open("w", newline="") as out:
            writer = csv.writer(out)
            writer.writerow(("page", "explanation or declaration", "MKTD1 outline links", "MKTD3 outline links", "index references", "review signals"))
            writer.writerows(records)
    print(f"Checked role-specific links and {len(records)} symbol pages.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("generated", type=Path)
    parser.add_argument("--inventory", type=Path)
    args = parser.parse_args()
    check(args.generated, args.inventory)
