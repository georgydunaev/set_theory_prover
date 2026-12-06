#!/usr/bin/env python3
"""Check occurrence links in a generated catalogue. Optionally list the evidence for each symbol page."""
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


def check(root, inventory):
    if not __debug__:
        raise RuntimeError("Run the notation checks with Python assertions enabled")
    entries = json.loads((root / "theory_db.json").read_text())["sections"]
    rows = {r["num"]: r for section in entries for r in section["entries"]}
    # Every occurrence of a named, printed symbol must remain navigable in the
    # standalone views. Learn spellings from definition links in the catalogue;
    # the PureGraph case also covers a definition without a numbered entry.
    named = {"PureGraph"}
    for row in rows.values():
        for href, label in Page(row["formula_unicode_html"]).links:
            if href.startswith("proofs/def_") and re.fullmatch(r"[A-Za-z][A-Za-z0-9_]+", label):
                named.add(label)
    words = re.compile(r"\b(?:" + "|".join(map(re.escape, sorted(named))) + r")\b")
    for row in rows.values():
        path = root / "proofs" / (row["name"] + ".html")
        source = path.read_text()
        for view, body in re.findall(r'<div class="formula-(unicode|ansii) [^"]*">(.*?)</div>', source, re.S):
            for text, href in Page(body).parts:
                match = words.search(text)
                assert href or not match, (path, view, match and match[0])
    family = (root / "proofs" / "def_family.html").read_text()
    dest = "../proofs/def_pure_graph.html"
    for view in ("unicode", "ansii", "latex"):
        blocks = [b for b in re.findall(r'<div class="formula-' + view + r' [^"]*">(.*?)</div>', family, re.S)
                  if "PureGraph" in b]
        assert len(blocks) == 2, ("def_family", view)
        for block in blocks:
            if view == "latex":
                assert r"\href{" + dest + "}{PureGraph}" in block, ("def_family", view)
            else:
                assert [dest, "PureGraph"] in Page(block).links, ("def_family", view)
    assert (root / "proofs/def_pure_graph.html").is_file()
    stage = "proofs/def_von_neumann_stage_laws.html"
    application = "symbols/valof-op.html"
    for number in ("3.81", "3.82"):
        page = Page(rows[number]["formula_unicode_html"])
        variables = [href for href, label in page.links if label == "V"]
        assert variables and all(h.startswith("#binding-") and page.ids[h[1:]] == 1 for h in variables), number
        assert len(set(variables)) == 1, number
        assert {text for href, text in page.links if href == stage} >= {"VStageLaws", "(", ")"}, number
        if number == "3.81":
            assert {text for href, text in page.links if href == application} == {"(", ")"}
            uses = [i for i, part in enumerate(page.parts[:-1]) if part == ("V", variables[0])
                    and page.parts[i + 1][0].startswith("(")]
            assert len(uses) == 5 and all(page.parts[i + 1] == ("(", application) for i in uses), number
            assert any("(" in label and href is None for label, href in page.parts), number
        latex = rows[number]["formula_latex_linked"]
        declaration = re.findall(r"\\cssId\{([^}]+)\}\{V\}", latex)
        bound_uses = re.findall(r"\\href\{([^}]+)\}\{V\}", latex)
        assert len(declaration) == 1 and set(bound_uses) == {"#" + declaration[0]}, number
    pair = "symbols/opair-op.html"
    assert {text for href, text in Page(rows["3.25"]["formula_unicode_html"]).links if href == pair} >= {"(", ")"}

    assert ["symbols/universal-class-const.html", "V"] in Page(rows["3.25"]["formula_unicode_html"]).links
    assert len(Page(rows["3.120"]["side_condition_unicode_html"]).links) == 2

    occurrences = Counter()
    for path in [root / "outline_mktd1.html", root / "outline_mktd2.html",
                 root / "mktd1_entries.html", root / "proofs" / (rows["3.81"]["name"] + ".html")]:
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
                    assert not target.endswith("/parentheses.html"), path
                if path.name.startswith("outline_"):
                    occurrences[path.name, Path(target).name] += 1
        if path.name == "outline_mktd2.html":
            assert occurrences[path.name, "mktd2-application.html"] > 0
            assert not occurrences[path.name, "valof-op.html"]

    pages = sorted((root / "symbols").glob("*.html"))
    records = []
    for path in pages:
        if path.name == "index.html":
            continue
        source = path.read_text()
        for filler in ("Typed arguments as specified by the Syntactic", "See Category &amp; Syntactic/Semantic Signature above"):
            assert filler not in source, path
        page = Page(source)
        assert page.summary, f"{path} lacks an explanation"
        references = sorted({url for url, _ in page.links if "proofs/" in url
                             or "mktd1_entries.html#" in url or "mktd2_context_" in url})
        review = []
        if not references:
            review.append("no linked catalogue entry")
        if not any(occurrences[outline, path.name] for outline in ("outline_mktd1.html", "outline_mktd2.html")):
            review.append("no linked use in either outline")
        records.append((path.name, page.summary, occurrences["outline_mktd1.html", path.name],
                        occurrences["outline_mktd2.html", path.name], " ".join(references), ", ".join(review)))
    if inventory:
        with inventory.open("w", newline="") as out:
            writer = csv.writer(out)
            writer.writerow(("page", "explanation", "MKTD1 outline links", "MKTD2 outline links", "catalogue references", "review signals"))
            writer.writerows(records)
    print(f"Checked role-specific links and {len(records)} symbol pages.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("generated", type=Path)
    parser.add_argument("--inventory", type=Path)
    args = parser.parse_args()
    check(args.generated, args.inventory)
