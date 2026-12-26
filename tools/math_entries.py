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
SITE = "https://obeliskproofassistant.github.io/"
ACCENTS = {'\\"o': "ö", '\\"u': "ü", '\\"a': "ä", "\\'e": "é", "\\'{e}": "é", '\\"{o}': "ö"}
MATH = re.compile(r"\\\[(.+?)\\\]|\$(.+?)\$", re.S)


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
                self.entries.append({"num": here, "section": str(sec), "kind": KINDS[m["env"]],
                                     "tex_name": m["name"] or "", "tex": re.sub(r"\\label\{[^}]*\}", "", body).strip()})
            else:
                eq += 1
                here = str(eq)

    def text_html(self, s):
        """Text outside of math."""
        s = html.escape(s, quote=False)
        for k, v in ACCENTS.items():
            s = s.replace(k, v)
        s = s.replace("``", "“").replace("''", "”").replace("---", "—").replace("--", "–").replace("~", " ").replace("\\ ", " ")
        s = re.sub(r"\\(?:ref|eqref)\{([^}]*)\}", lambda m: self.labels.get(m[1], "?"), s)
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
        s = re.sub(r"(<ol[^>]*>)\s*\\item\s*", r"\1<li>", s)
        s = re.sub(r"\s*\\item\s*", "</li><li>", s)
        self.unknown.update(re.findall(r"\\[a-zA-Z]+|\\.", s))
        return s

    def html(self, tex):
        # Formulas are put aside first, so that the rules for text see whole arguments such as \emph{a $x$ b}.
        kept = []

        def keep(m):
            kept.append("\\[" + m[1] + "\\]" if m[1] is not None else "\\(" + m[2] + "\\)")
            return f"\x00{len(kept) - 1}\x00"
        s = self.text_html(MATH.sub(keep, tex))
        s = re.sub(r"\n\s*\n", "<br>\n", s)
        return re.sub("\x00(\\d+)\x00", lambda m: html.escape(kept[int(m[1])], quote=False), s)


def read(src):
    from papers_index import papers
    return [Paper(name, text) for part, name, text in papers(src) if part == "math"]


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


def entry_html(p, e, tag):
    name = f" ({p.html(e['tex_name'])})" if e["tex_name"] else ""
    url = f"../papers/math/{p.name}.pdf#nameddest=theorem.{e['num']}"
    return (f'<{tag} class="entry" id="{p.name}-{e["num"]}"><a href="{url}"><b>{e["kind"]} {e["num"]}</b></a>{name}. '
            f'{p.html(e["tex"])}</{tag}>\n')


def main(src, site):
    ps = read(src)
    out = os.path.join(site, "mathematics")
    os.makedirs(out, exist_ok=True)
    with open(os.path.join(src, "common.tex"), encoding="utf-8") as h:
        shared = macros(h.read())
    shared["textsc"] = ["\\text{#1}", 1]   # MathJax has no small capitals
    for p in ps:
        shared.update(p.macros)
    statements = "".join(e["tex"] + e["tex_name"] for p in ps for e in p.entries) + "".join(t for p in ps for _, t in p.sections)
    shared = {k: v for k, v in shared.items() if re.search(rf"\\{k}(?![a-zA-Z])", statements)}

    def head(title, description, page, other, other_name, lead):
        return HEAD.format(title=title, description=description, page=page, other=other, other_name=other_name, lead=lead,
                           site=SITE, macros=json.dumps(shared, ensure_ascii=False).replace("<", "\\u003c"))

    def write(name, text):
        with open(os.path.join(out, name), "w", encoding="utf-8") as h:
            h.write(text)

    from formalised import Formalised
    formalised = Formalised(os.path.dirname(os.path.abspath(out)))
    page = head("Mathematics: entries", "The definitions and theorems of the mathematics papers, with their numbers and statements.",
                "entries.html", "outline.html", "Outline",
                "The definitions and theorems of the papers under Mathematics. They are about theories of classes and not about "
                "a system of Obelisk, and they are proved on paper; a label such as [.mktd1] links to the place where a system has formalised a part of a paper. A number links to the place in the paper; what a statement "
                "presupposes is explained there.")
    page += "  <p>" + " · ".join(f'<a href="entries.html#{p.name}" target="_self">{html.escape(p.title)}</a>' for p in ps) + "</p>\n"
    for p in ps:
        page += (f'  <h2 id="{p.name}"><a href="../papers/math/{p.name}.pdf">{html.escape(p.title)}</a>{formalised.labels("papers/math/" + p.name)}</h2>\n'
                 f"  <p>{html.escape(p.summary)}</p>\n" + "".join("  " + entry_html(p, e, "div") for e in p.entries))
    write("entries.html", page + FOOT)

    page = head("Mathematics: outline", "Outline of the mathematics papers: every definition and theorem in collapsible sections.",
                "outline.html", "entries.html", "Entries", "Every section of the papers under Mathematics, with its definitions and theorems.")
    intro = outline_intro("Mathematics")
    page += "  <p>" + "<br>\n  ".join(re.sub(r"https://\S+", r'<a href="\g<0>">\g<0></a>', "# " + html.escape(line)) for line in intro) + "</p>\n"
    text = ("Outline of the part Mathematics\n\n# Generated by set_theory_prover/tools/math_entries.py from docs/explain/papers/math/.\n"
            "# Number, kind, name; then the statement in LaTeX (macros: docs/explain/papers/common.tex).\n"
            + "".join(f"# {line}\n" for line in intro))
    for p in ps:
        page += f'  <details open><summary><b>{html.escape(p.title)}</b>{formalised.labels("papers/math/" + p.name)}</summary>\n'
        text += f"\n= {p.title}\n"
        for num, title in p.sections:
            es = [e for e in p.entries if e["section"] == num]
            label = f"{num}. {p.html(title)}"
            text += f"\n== {num}. {title}\n"
            if es:
                page += f"    <details><summary>{label}</summary>\n" + "".join("      " + entry_html(p, e, "div") for e in es) + "    </details>\n"
            else:
                page += f'    <p class="plain"><a href="../papers/math/{p.name}.pdf#nameddest=section.{num}">{label}</a></p>\n'
            for e in es:
                text += f"\n{e['num']:<8} {e['kind']} {e['tex_name']}".rstrip() + "\n" + "".join(
                    f"           {line.strip()}\n" for line in e["tex"].splitlines() if line.strip())
        page += "  </details>\n"
    write("outline.html", page + FOOT)
    write("outline.txt", text)

    records = [{"paper": p.name, "paper_title": p.title, "num": e["num"], "kind": e["kind"], "name": e["tex_name"],
                "statement_tex": e["tex"], "url": f"{SITE}papers/math/{p.name}.pdf#nameddest=theorem.{e['num']}"}
               for p in ps for e in p.entries]
    write("entries.json", json.dumps({"_provenance": "Generated by set_theory_prover/tools/math_entries.py from docs/explain/papers/math/.",
                                      "part": "Mathematics", "proofs": "on paper, not checked by a pedestal",
                                      "macros": shared, "total_count": len(records), "records": records},
                                     ensure_ascii=False, indent=1) + "\n")
    print(f"mathematics: {len(records)} entries of {len(ps)} papers on {out}")


def check(src):
    bad = 0
    for p in read(src):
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
