#!/usr/bin/env python3
"""Generate the pages of the part Mathematics from the papers in docs/explain/papers/math/.

  python3 tools/math_entries.py <docs/explain/papers> <site>     (called by build_models.sh --papers --publish)
  python3 tools/math_entries.py --check [<docs/explain/papers>]  (compare the numbers with the built PDFs)

Every definition, theorem, lemma, ... of these papers is one entry, with the number that LaTeX gives it
and a link to this place of the PDF, where the proof is. Written to <site>/mathematics/:
outline.html, outline.txt, entries.html, entries.json.

[WHY] The statements are not written a second time for the site: the paper is the only source. Their LaTeX
is a small subset (inline and display math, enumerate, \\emph and a few text macros), translated here;
MathJax typesets the formulas with the macros of common.tex. A command that is not known is an error in
`--check` and is shown as it is on the page."""
import html
import json
import os
import re
import subprocess
import sys

KINDS = {"theorem": "Theorem", "lemma": "Lemma", "proposition": "Proposition", "corollary": "Corollary",
         "definition": "Definition", "example": "Example", "remark": "Remark", "axiomblock": "Axioms"}
from site_sections import TITLE

SITE = "https://obeliskproofassistant.github.io/"
ACCENTS = {'\\"o': "ö", '\\"u': "ü", '\\"a': "ä", "\\'e": "é", "\\'{e}": "é", '\\"{o}': "ö"}
MATH = re.compile(r"\\\[(.+?)\\\]|\$(.+?)\$|(\\begin\{(gather|align)\*?\}.+?\\end\{\4\*?\})", re.S)
# [WHY] The papers in the order in which one needs the other, in groups; a paper that is not here comes last, and --check reports it.
GROUPS = [
    ("Classes, ordinals and cardinals", ["class_theory", "basic_theorems", "ordinal_arithmetic", "cardinal_arithmetic", "union_and_size"]),
    ("Extending a theory: equality, constants, definitions", ["leibniz_equality", "extension_by_constants", "extension_by_definitions"]),
    ("Theories inside a class theory", ["nbg_inside_mk", "inference_of_mkt"])]


def outline_intro(name):
    """The lines of "@ name" in docs/reference/outline_intros.txt: the comment at the beginning of an outline."""
    path = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "docs", "reference", "outline_intros.txt")
    with open(path, encoding="utf-8") as f:
        return f.read().split(f"\n@ {name}\n", 1)[1].split("\n\n", 1)[0].splitlines()


def argument(text, macro):
    from papers_index import argument as plain
    return plain(text, macro)


def macros(text):
    """{name: definition} of the \\newcommand lines that MathJax can use."""
    out = {}
    for name, arity, body in re.findall(r"^\\newcommand\{\\(\w+)\}(?:\[(\d)\])?\{(.*)\}\s*$", text, re.M):
        if "\\href" in body or "\\detokenize" in body or name in ("thmstatus", "pedestalthm", "papersummary"):
            continue
        body = body.replace("\\textup", "\\text")
        out[name] = [body, int(arity)] if arity else body
    return out


class Paper:
    def __init__(self, name, text):
        text = re.sub(r"(?<!\\)%.*", "", text)
        self.name, self.title, self.summary = name, argument(text, "title"), argument(text, "papersummary")
        self.macros, self.sections, self.entries, self.labels, self.unknown = macros(text), [], [], {}, set()
        sec = num = eq = 0
        token = re.compile(r"\\section\{(?P<sec>(?:[^{}]|\{[^{}]*\})*)\}|\\begin\{equation\}|\\label\{(?P<lab>[^}]*)\}"
                           r"|\\begin\{(?P<env>" + "|".join(KINDS) + r")\}(?:\[(?P<name>(?:[^\[\]{}]|\{[^{}]*\})*)\])?")
        here = ""
        for m in token.finditer(text):
            if m["sec"] is not None:
                sec, num, here = sec + 1, 0, str(sec + 1)
                self.sections.append((here, m["sec"]))
            elif m["lab"] is not None:
                self.labels[m["lab"]] = here
            elif m["env"]:
                num += 1
                here = f"{sec}.{num}"
                body = text[m.end():text.index("\\end{" + m["env"] + "}", m.end())]
                label = re.match(r"\s*\\label\{([^}]*)\}", body)
                self.entries.append({"num": here, "section": str(sec), "kind": KINDS[m["env"]], "label": label[1] if label else "",
                                     "tex_name": m["name"] or "", "tex": re.sub(r"\\label\{[^}]*\}", "", body).strip()})
            else:
                eq += 1
                here = str(eq)

    def link(self, label):
        """A \\ref: a link to the entry on this page, or to the section in the PDF."""
        num = self.labels.get(label, "?")
        if any(e["num"] == num and e["label"] == label for e in self.entries):
            return f'<a href="#{self.name}-{num}" target="_self">{num}</a>'
        return f'<a href="../papers/math/{self.name}.pdf#nameddest=section.{num}">{num}</a>' if label.startswith("sec:") else num

    def text_html(self, s):
        """Text outside of math."""
        s = html.escape(s, quote=False)
        for k, v in ACCENTS.items():
            s = s.replace(k, v)
        s = s.replace("``", "“").replace("''", "”").replace("---", "—").replace("--", "–").replace("~", " ").replace("\\ ", " ")
        s = re.sub(r"\\(?:ref|eqref)\{([^}]*)\}", lambda m: self.link(m[1]), s)
        s = re.sub(r"\\mathref\{([^{}]*)\}\{([^{}]*)\}\{([^{}]*)\}", r'<a href="#\1-\3" target="_self">\2 \3</a>', s)
        s = re.sub(r"\\cite\{([^}]*)\}", r"[\1]", s)
        s = re.sub(r"\\([_%$#]|&amp;)", r"\1", s)
        for _ in range(3):
            s = re.sub(r"\\sitelink\{([^{}]*)\}\{([^{}]*)\}", rf'<a href="{SITE}\1">\2</a>', s)
            s = re.sub(r"\\(?:code|raw|texttt)\{([^{}]*)\}", r"<code>\1</code>", s)
            s = re.sub(r"\\(?:emph|textit)\{([^{}]*)\}", r"<em>\1</em>", s)
            s = re.sub(r"\\textsc\{([^{}]*)\}", lambda m: m[1].upper(), s)
            s = re.sub(r"\\(?:textup|ab|textbf)\{([^{}]*)\}", r"\1", s)
        s = re.sub(r"\\(MKT|MK|NBG)\b(?:\{\}| )?", r"\1", s)
        s = re.sub(r"\\begin\{enumerate\}(\[[^\]]*\])?",
                   lambda m: f'<ol class="{"alpha" if "alph" in (m[1] or "") else "roman" if "roman" in (m[1] or "") else "arabic"}">', s)
        s = s.replace("\\end{enumerate}", "</li></ol>")
        s = re.sub(r"\\begin\{itemize\}(\[[^\]]*\])?", "<ul>", s).replace("\\end{itemize}", "</li></ul>")
        s = re.sub(r"(<[ou]l[^>]*>)\s*\\item\s*", r"\1<li>", s)
        s = re.sub(r"\s*\\item\s*", "</li><li>", s)
        self.unknown.update(re.findall(r"\\[a-zA-Z]+|\\.", s))
        return s

    def html(self, tex):
        # Formulas are put aside first, so that the rules for text see whole arguments such as \emph{a $x$ b}.
        kept = []

        def keep(m):
            kept.append("\\[" + m[1] + "\\]" if m[1] is not None else m[3] if m[3] is not None else "\\(" + m[2] + "\\)")
            return f"\x00{len(kept) - 1}\x00"
        s = self.text_html(MATH.sub(keep, tex))
        s = re.sub(r"\n\s*\n", "<br>\n", s)
        return re.sub("\x00(\\d+)\x00", lambda m: html.escape(kept[int(m[1])], quote=False), s)


def read(src):
    from papers_index import papers
    order = [name for _, names in GROUPS for name in names]
    return sorted((Paper(name, text) for part, name, text in papers(src) if part == "math"),
                  key=lambda p: order.index(p.name) if p.name in order else len(order))


HEAD = """<!DOCTYPE html>
<!-- generated by set_theory_prover/tools/math_entries.py from set_theory_prover/docs/explain/papers/math/ -->
<html lang="en">
<head>
  <meta charset="UTF-8">
  <meta name="viewport" content="width=device-width, initial-scale=1.0">
  <title>{title} — Obelisk Proof Assistant</title>
  <meta name="description" content="{description}">
  <link rel="canonical" href="{site}mathematics/{page}">
  <base target="_top">
  <link rel="icon" type="image/x-icon" href="../myfavicon.ico">
  <link rel="stylesheet" href="../css/section_pages.css">
  <script>
    window.MathJax = {{ tex: {{ inlineMath: [['\\\\(', '\\\\)']], displayMath: [['\\\\[', '\\\\]']], macros: {macros} }} }};
  </script>
  <script id="MathJax-script" async src="https://cdn.jsdelivr.net/npm/mathjax@3/es5/tex-mml-chtml.js"></script>
</head>
<body>
<main>
  <nav><a href="../index.html">Obelisk home</a> · <a href="{other}">{other_name}</a> · <a href="../papers/index.html#math">Papers</a></nav>
  <h1>{title}</h1>
  <p class="lead">{lead}</p>
"""
FOOT = "</main>\n</body>\n</html>\n"


def formal_links(ps, site):
    """{(paper, number): [(system, theorem, what)]} from docs/reference/formalised_statements.tsv, and the errors in it."""
    from formalised import table
    nums, out, bad = {(p.name, e["label"]): e["num"] for p in ps for e in p.entries if e["label"]}, {}, []
    for paper, label, system, names, *what in table("formalised_statements"):
        if (paper, label) not in nums:
            bad.append(f"formalised_statements.tsv: no such statement: {paper} {label}")
            continue
        for name in names.split():
            if site and not os.path.exists(os.path.join(site, f"{TITLE[system]}/theorems/{name}.html")):
                bad.append(f"formalised_statements.tsv: {paper} {label}: not on the site: {TITLE[system]} {name}")
            else:
                out.setdefault((paper, nums[paper, label]), []).append((system, name, what[0] if what else ""))
    return out, bad


def formal_html(rows):
    """One line for each system: "MKTD1A: (a) NAME, NAME; (b) NAME", the theorems that formalise a statement."""
    systems = {}
    for system, name, what in rows:
        systems.setdefault(system, {}).setdefault(what, []).append(
            f'<a href="../{TITLE[system]}/theorems/{name}.html"><code>{name}</code></a>')
    return "".join(f"<div><small>{TITLE[s]}: " + "; ".join(
        (html.escape(what) + ": " if what else "") + ", ".join(links) for what, links in parts.items()) + "</small></div>"
        for s, parts in systems.items())


def entry_html(p, e, tag, formal=""):
    name = f" ({p.html(e['tex_name'])})" if e["tex_name"] else ""
    url = f"../papers/math/{p.name}.pdf#nameddest=theorem.{e['num']}"
    return (f'<{tag} class="entry" id="{p.name}-{e["num"]}"><a href="{url}"><b>{e["kind"]} {e["num"]}</b></a>{name}. '
            f'{p.html(e["tex"])}{formal}</{tag}>\n')


def main(src, site):
    ps = read(src)
    out = os.path.join(site, "mathematics")
    os.makedirs(out, exist_ok=True)
    shared = {}
    for file in (os.path.join(src, REFERENCE, "article_preamble.tex"), os.path.join(src, "common.tex")):
        with open(file, encoding="utf-8") as h:
            shared.update(macros(h.read()))
    shared["textsc"] = ["\\text{#1}", 1]   # MathJax has no small capitals
    for p in ps:
        shared.update(p.macros)
    used = "".join(e["tex"] + e["tex_name"] for p in ps for e in p.entries) + "".join(t for p in ps for _, t in p.sections)
    shared = {k: v for k, v in shared.items() if re.search(rf"\\{k}(?![a-zA-Z])", used)}

    def head(title, description, page, other, other_name, lead):
        return HEAD.format(title=title, description=description, page=page, other=other, other_name=other_name, lead=lead,
                           site=SITE, macros=json.dumps(shared, ensure_ascii=False).replace("<", "\\u003c"))

    def write(name, text):
        with open(os.path.join(out, name), "w", encoding="utf-8") as h:
            h.write(text)

    from formalised import Formalised
    formalised = Formalised(os.path.dirname(os.path.abspath(out)))
    proved, bad = formal_links(ps, site)
    print("\n".join(bad), end="\n" if bad else "")

    def entry(p, e):
        return entry_html(p, e, "div", formal_html(proved.get((p.name, e["num"]), [])))

    def group(p):
        """The heading of the group that begins with this paper."""
        return next((title for title, names in GROUPS if names[0] == p.name), None)
    page = head("Mathematics: entries", "The definitions and theorems of the mathematics papers, with their numbers and statements.",
                "entries.html", "outline.html", "Outline",
                "The definitions and theorems of the papers under Mathematics. They are about theories of classes and not about "
                "a system of Obelisk, and they are proved on paper; a label such as [.mktd1] links to the place where a system has formalised a part of a paper. A number links to the place in the paper; what a statement "
                "presupposes is explained there.")
    page += "  <p>" + " · ".join(f'<a href="entries.html#{p.name}" target="_self">{html.escape(p.title)}</a>' for p in ps) + "</p>\n"
    for p in ps:
        page += (f'  <h2 id="{p.name}"><a href="../papers/math/{p.name}.pdf">{html.escape(p.title)}</a>{formalised.labels("papers/math/" + p.name)}</h2>\n'
                 f"  <p>{html.escape(p.summary)}</p>\n" + "".join("  " + entry(p, e) for e in p.entries))
    write("entries.html", page + FOOT)

    page = head("Mathematics: outline", "Outline of the mathematics papers: every definition and theorem in collapsible sections.",
                "outline.html", "entries.html", "Entries", "Every section of the papers under Mathematics, with its definitions and theorems. Below a statement are the theorems of the systems that formalise it; a statement without them is proved on paper only.")
    intro = outline_intro("Mathematics")
    page += "  <p>" + "<br>\n  ".join(re.sub(r"https://\S+", r'<a href="\g<0>">\g<0></a>', "# " + html.escape(line)) for line in intro) + "</p>\n"
    text = ("Outline of the part Mathematics\n\n# Generated by set_theory_prover/tools/math_entries.py from docs/explain/papers/math/.\n"
            "# Number, kind, name; then the statement in LaTeX (macros: docs/explain/papers/common.tex).\n"
            + "".join(f"# {line}\n" for line in intro))
    for p in ps:
        if group(p):
            page += f"  <h2>{group(p)}</h2>\n"
            text += f"\n\n# {group(p)}\n"
        page += f'  <details open><summary><b>{html.escape(p.title)}</b>{formalised.labels("papers/math/" + p.name)}</summary>\n'
        text += f"\n= {p.title}\n"
        for num, title in p.sections:
            es = [e for e in p.entries if e["section"] == num]
            label = f"{num}. {p.html(title)}"
            text += f"\n== {num}. {title}\n"
            if es:
                page += f"    <details><summary>{label}</summary>\n" + "".join("      " + entry(p, e) for e in es) + "    </details>\n"
            else:
                page += f'    <p class="plain"><a href="../papers/math/{p.name}.pdf#nameddest=section.{num}">{label}</a></p>\n'
            for e in es:
                text += f"\n{e['num']:<8} {e['kind']} {e['tex_name']}".rstrip() + "\n" + "".join(
                    f"           {line.strip()}\n" for line in e["tex"].splitlines() if line.strip())
        page += "  </details>\n"
    write("outline.html", page + FOOT)
    write("outline.txt", text)

    records = [{"paper": p.name, "paper_title": p.title, "num": e["num"], "kind": e["kind"], "name": e["tex_name"],
                "statement_tex": e["tex"],
                "formalised": [{"system": TITLE[s], "theorem": n, "part": w, "url": f"{SITE}{TITLE[s]}/theorems/{n}.html"}
                               for s, n, w in proved.get((p.name, e["num"]), [])], "url": f"{SITE}papers/math/{p.name}.pdf#nameddest=theorem.{e['num']}"}
               for p in ps for e in p.entries]
    write("entries.json", json.dumps({"_provenance": "Generated by set_theory_prover/tools/math_entries.py from docs/explain/papers/math/.",
                                      "part": "Mathematics", "proofs": "on paper, not checked by a pedestal",
                                      "macros": shared, "total_count": len(records), "records": records},
                                     ensure_ascii=False, indent=1) + "\n")
    print(f"mathematics: {len(records)} entries of {len(ps)} papers on {out}")


REFERENCE = "../../reference"   # from the folder of the papers: the articles and the preamble that both share


def check(src):
    bad, ps = 0, read(src)
    entries = {(p.name, e["kind"], e["num"]) for p in ps for e in p.entries}
    for folder, _, files in (*os.walk(src), *os.walk(os.path.join(src, REFERENCE))):
        for f in files:
            if f.endswith(".tex") and f not in ("common.tex", "article_preamble.tex"):
                with open(os.path.join(folder, f), encoding="utf-8") as h:
                    for ref in re.findall(r"\\mathref\{([^{}]*)\}\{([^{}]*)\}\{([^{}]*)\}", h.read()):
                        if ref not in entries:
                            bad += 1
                            print(f"mathematics: {f}: no such statement: {' '.join(ref)}")
    site = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../obeliskproofassistant.github.io")
    wrong = formal_links(ps, site if os.path.isdir(site) else None)[1]
    bad += len(wrong)
    print("\n".join(wrong), end="\n" if wrong else "")
    ordered = {name for _, names in GROUPS for name in names}
    for p in ps:
        if p.name not in ordered:
            bad += 1
            print(f"mathematics: {p.name}.tex: not in GROUPS of tools/math_entries.py")
        for e in p.entries:
            p.html(e["tex"]), p.html(e["tex_name"])
        if p.unknown:
            bad += 1
            print(f"mathematics: {p.name}.tex: unknown in a statement: {' '.join(sorted(p.unknown))}")
        pdf = os.path.join(src, "math", p.name + ".pdf")
        if os.path.exists(pdf):
            dests = subprocess.run(["pdfinfo", "-dests", pdf], capture_output=True, text=True).stdout
            real = set(re.findall(r'"theorem\.([\d.]+)"', dests))
            if real != {e["num"] for e in p.entries}:
                bad += 1
                print(f"mathematics: {p.name}: numbers differ from the PDF: {sorted(real ^ {e['num'] for e in p.entries})}")
    return bad


if __name__ == "__main__":
    if sys.argv[1] == "--check":
        default = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../docs/explain/papers")
        sys.exit(1 if check(sys.argv[2] if len(sys.argv) > 2 else default) else 0)
    main(sys.argv[1], sys.argv[2])
