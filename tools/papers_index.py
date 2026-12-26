#!/usr/bin/env python3
"""Copy the built papers to the site and generate the index page of its papers/ directory.

  python3 tools/papers_index.py <docs/explain/papers> <site>/papers      (called by build_models.sh --papers)
  python3 tools/papers_index.py --check [<docs/explain/papers>]          (report papers that name another system or cite nothing)

A paper is docs/explain/papers/<part>/<name>.tex, published as papers/<part>/<name>.pdf; the parts are those
of tools/site_sections.py. Title and summary of a paper are its \\title{...} and \\papersummary{...},
each on one source line. The labels [.mktd1], ... are those of tools/formalised.py. The textbooks by other
authors are the rows of docs/reference/textbooks.tsv; the site links to them and has no copy. A paper whose PDF was not built keeps its last published PDF, if there is
one; a PDF whose source is gone is removed.

The check is a report, never a condition for publishing (AGENTS.md, principle 6)."""
import html
import os
import re
import shutil
import sys

from formalised import Formalised, publish_texts, table
from site_sections import MACRO, SECTIONS, TITLE

MACROS = {**{m: TITLE[k] for k, m in MACRO.items()}, r"\MKT": "MKT", r"\MK": "MK", r"\NBG": "NBG"}


def argument(text, macro):
    """The plain text of the argument of \\macro, which ends at the last brace of its line."""
    m = re.search(r"^\\" + macro + r"\{(.*)\}\s*$", text, re.M)
    if not m:
        return ""
    s = m.group(1).replace("{}", "")
    for k in sorted(MACROS, key=len, reverse=True):
        s = s.replace(k, MACROS[k])
    s = re.sub(r"\\(?:emph|textbf|code|ab)\{([^}]*)\}", r"\1", s)
    s = s.replace("~", " ").replace("---", "—").replace("--", "–").replace("``", "“").replace("''", "”")
    return re.sub(r"\\([_&%$#])", r"\1", s)


def papers(src):
    """(part, name, source text) of every paper, in display order."""
    for part, _ in SECTIONS:
        folder = os.path.join(src, part)
        for f in sorted(os.listdir(folder)) if os.path.isdir(folder) else []:
            if f.endswith(".tex"):
                with open(os.path.join(folder, f), encoding="utf-8") as h:
                    text = h.read()
                if re.search(r"^\\documentclass", text, re.M):
                    yield part, f[:-4], text


def foreign_systems(part, text):
    """The systems other than its own that a paper names: by macro anywhere, or in plain text."""
    body = re.sub(r"(?<!\\)%.*", "", text)
    return [k for k, m in MACRO.items() if k != part
            and (re.search(re.escape(m) + r"(?![a-zA-Z])", body) or re.search(rf"\b{TITLE[k]}\b", body))]


def check(src):
    bad = [(p, n, foreign_systems(p, t)) for p, n, t in papers(src)]
    for part, name, systems in bad:
        if systems:
            print(f"papers: {part}/{name}.tex names {', '.join(TITLE[s] for s in systems)}")
    silent = [f"{p}/{n}" for p, n, t in papers(src) if "\\cite" not in t or "\\bibliography{references}" not in t]
    for paper in silent:
        print(f"papers: {paper}.tex has no list of references")
    return sum(1 for *_, s in bad if s) + len(silent)


def textbook_card(formalised, key, title, author, edition, url):
    document, title = "textbooks/" + key, html.escape(title)
    heading = f'<a href="{html.escape(url)}">{title}</a> (PDF)' if url else f"{title} (no public PDF is known)"
    return (f'  <section class="card">\n    <h3>{heading}{formalised.labels(document)}</h3>\n'
            f"    <p>{html.escape(author)}, {html.escape(edition)}.</p>\n"
            f'{formalised.details(document) or "    <p>Nothing is formalised yet.</p>" + chr(10)}  </section>\n')


def main(src, dst):
    os.makedirs(dst, exist_ok=True)
    site = os.path.dirname(os.path.abspath(dst))
    publish_texts(site)
    formalised, unformalised = Formalised(site), []
    cards, published = {k: [] for k, _ in SECTIONS}, set()
    for part, name, text in papers(src):
        rel = f"{part}/{name}.pdf"
        published.add(rel)
        built, target = os.path.join(src, rel), os.path.join(dst, rel)
        os.makedirs(os.path.dirname(target), exist_ok=True)
        if os.path.exists(built):
            shutil.copyfile(built, target)
        if not os.path.exists(target):
            continue
        title = html.escape(argument(text, "title") or name)
        document = f"papers/{part}/{name}"
        if document not in formalised.rows:
            unformalised.append(document)
        cards[part].append(
            f'  <section class="card">\n    <h3><a href="{rel}">{title}</a> (PDF){formalised.labels(document)}</h3>\n'
            f'    <p>{html.escape(argument(text, "papersummary"))}</p>\n'
            f'{formalised.details(document)}  </section>\n')
    for folder, _, files in os.walk(dst):
        for f in files:
            path = os.path.join(folder, f)
            if f.endswith(".pdf") and os.path.relpath(path, dst) not in published:
                os.remove(path)
    cards["textbooks"] = [textbook_card(formalised, *row) for row in table("textbooks")]
    parts = [(k, t) for k, t in [*SECTIONS, ("textbooks", "Textbooks")] if cards[k]]
    jump = " · ".join(f'<a href="#{k}">{t}</a>' for k, t in parts)
    body = "\n".join(f'  <h2 id="{k}">{t}</h2>\n\n' + "\n".join(cards[k]) for k, t in parts)
    page = f"""<!DOCTYPE html>
<!-- generated by set_theory_prover/tools/papers_index.py -->
<html lang="en">
<head>
  <meta charset="UTF-8">
  <meta name="viewport" content="width=device-width, initial-scale=1.0">
  <title>Papers — Obelisk Proof Assistant</title>
  <meta name="description" content="Papers on mathematics and on each of the Obelisk systems, with complete proofs.">
  <link rel="canonical" href="https://obeliskproofassistant.github.io/papers/index.html">
  <link rel="icon" type="image/x-icon" href="../myfavicon.ico">
  <link rel="stylesheet" href="../css/section_pages.css">
</head>
<body>
<main>
  <nav><a href="../index.html">Obelisk home</a> · <a href="../syntaxes/index.html">Syntaxes</a> · <a href="../rules/index.html">Rules</a> · <a href="../models/index.html">Models</a></nav>
  <h1>Papers</h1>
  <p class="lead">The papers under Mathematics are about theories of classes and need no knowledge of Obelisk. Every other paper is about one system; where it names a pedestal theorem, it also says whether the pedestal has accepted it. The proofs are written for a human reader. A label such as [.mktd3] after a title links to the place where this system has formalised a part of the document. The textbooks are by other authors.</p>
  <p>{jump}</p>

{body}</main>
</body>
</html>
"""
    with open(os.path.join(dst, "index.html"), "w", encoding="utf-8") as out:
        out.write(page)
    print(f"papers: {len(published)} on {dst}/index.html")
    print("papers without a formalisation: " + (", ".join(unformalised) or "none"))


if __name__ == "__main__":
    if sys.argv[1] == "--check":
        default = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../docs/explain/papers")
        sys.exit(1 if check(sys.argv[2] if len(sys.argv) > 2 else default) else 0)
    main(sys.argv[1], sys.argv[2])
    check(sys.argv[1])
