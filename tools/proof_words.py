#!/usr/bin/env python3
"""The pages of the words and signs of the proof languages: <site>/words/<language>/<entry>.html and <site>/words/index.html.

  python3 tools/proof_words.py SITE        # write them
  python3 tools/proof_words.py --check     # read docs/reference/proof_words.txt and stop at a wrong link or example

The texts are in docs/reference/proof_words.txt. The displayed proofs link to the pages: tools/view_obt.py for .obt,
program/mktds/site/MKTDS_html_generator.ML for .mktds."""
import html
import os
import posixpath
import re
import shutil
import sys

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, REPO)
from tools import view_obt  # noqa: E402

SOURCE = os.path.join(REPO, "docs/reference/proof_words.txt")
LANGUAGES = {"obt": ("Words of theory files (.obt)", "the proofs of ZFCT, MKTD2, MKTD3, the libraries Analysis, Functional Analysis and Differential Geometry, and the other systems with a theory file"),
             "mktds": ("Words of .mktds files", "the proofs of MKTDS")}
# the pages of the other pages of this kind, in light and dark; the examples have the colours of the proofs
STYLE = f"""pre {{ background: {view_obt.PAPER}; color: {view_obt.TEXT}; padding: 1rem; border-radius: 8px; overflow-x: auto; font: .85rem/1.5 ui-monospace, "DejaVu Sans Mono", Menlo, Consolas, monospace; }}
pre a {{ color: inherit; text-decoration: none; }}
pre a:hover {{ text-decoration: underline; }}
.from {{ color: var(--muted); font-size: .9rem; margin: 1.2rem 0 .3rem; }}
.words a {{ display: inline-block; margin-right: .9rem; }}
""" + "\n".join(f"pre .{role} {{ color: {c};{' font-weight: 700;' if bold else ''} }}" for role, (c, bold) in view_obt.STYLE.items())


class WordError(Exception):
    """A wrong line of the source."""


def entries():
    """{(language, entry): (title, [paragraph, ...], [(file, name), ...])} in the order of the source."""
    found, here = {}, None
    with open(SOURCE, encoding="utf-8") as f:
        for number, line in enumerate(f, 1):
            line = line.strip()
            if line.startswith("@"):
                key, _, title = (s.strip() for s in line[1:].partition(" | "))
                language, _, entry = key.partition("/")
                if language not in LANGUAGES or not re.fullmatch(r"[A-Za-z-]+", entry) or not title or (language, entry) in found:
                    raise WordError(f"line {number}: {line}")
                here = found[language, entry] = (title, [], [])
            elif line.startswith(">"):
                here[2].append(tuple(line[1:].split()))
            elif line and not line.startswith("#"):
                here[1].append(line)
    return found


def marked(text, language, found, up="../../"):
    """A paragraph as HTML."""
    def one(m):
        if m[1]:
            target, _, shown = m[1].partition("|")
            key = tuple(target.split("/")) if "/" in target else (language, target)
            if key not in found:
                raise WordError(f"no entry {target}")
            return f'<a href="{up}words/{key[0]}/{key[1]}.html">{html.escape(shown or key[1])}</a>'
        if m[2]:
            target, _, shown = m[2].partition("|")
            return f'<a href="{up}{html.escape(target)}">{html.escape(shown)}</a>'
        return f"<code>{html.escape(m[3])}</code>"
    parts, at = [], 0
    for m in re.finditer(r"\[\[(.+?)\]\]|\[site:(.+?)\]|`(.+?)`", text):
        parts += [html.escape(text[at:m.start()], quote=False), one(m)]
        at = m.end()
    return "".join(parts) + html.escape(text[at:], quote=False)


def declaration(text, name):
    """(start, end) of the declaration of this name."""
    word = "scheme|theorem" if text.lstrip("# ").startswith("program/mktds") else "|".join(view_obt.BLOCK_WORDS)
    m = re.search(rf"^(?:{word}) +{re.escape(name)}(?![\w']).*?;[ \t]*(?:#.*)?$", text, re.S | re.M)
    if m and re.match("Type|Const|scheme|theorem", m[0]):
        m = re.compile(r".*?^(?:End *|qed(?: \w+)?);", re.S | re.M).match(text, m.start())
    if not m:
        raise WordError(f"no declaration {name}")
    return m.span()


def example(file, name):
    """The declaration as HTML, with a line that says where it is. In a file of texts/ each word is a link, as on the page of the file."""
    path = os.path.join(REPO, file)
    with open(path, encoding="utf-8") as f:
        text = f.read()
    start, end = declaration(text, name)
    first, last = text.count("\n", 0, start), text.count("\n", 0, end)
    if not file.endswith(".obt"):
        kind = "theorem_schemes" if text[start:].startswith("scheme") else "theorems"
        # the files mktds_*.mktds belong to the library Selector proofs, which has one outline and no pages of their own
        place, system = (f"MKTDS/{kind}/{name}.html", "MKTDS") if not os.path.basename(file).startswith("mktds_") else (f"SelectorProofs/outline.html#{name}", "the selector proofs")
        return f'<p class="from">Example: <a href="../../{place}">{name}</a> of {system}</p>\n<pre>{html.escape(text[start:end], quote=False)}</pre>\n'
    page = file.removesuffix(".obt") + ".html"
    links = view_obt.links_of(path, text, True, "../../" + view_obt.WORDS)

    def moved(address):
        if address.startswith("#"):
            return f"../../{page}{address}"
        return "../../" + posixpath.normpath(posixpath.join(posixpath.dirname(page), address))
    lines = view_obt.lines_of(text, True)[first:last + 1]
    inside = {number for line in lines for _, _, number in line}
    anchors = {number: id for number, id in links.anchors.items() if number in inside}
    here = {"#" + id for id in anchors.values()}
    links = view_obt.Links(places={n: a if a in here else moved(a) for n, a in links.places.items() if n in inside}, anchors=anchors)
    shown = "\n".join(view_obt.pieces_of(line, links) for line in lines)
    return (f'<p class="from">Example: <a href="../../{page}#L{first + 1}">{html.escape(name)}</a> in {html.escape(file)}</p>\n<pre>{shown}</pre>\n')


def page(title, lead, body, up):
    return f"""<!DOCTYPE html>
<html lang="en">
<head>
<!-- AUTO-GENERATED FILE. DO NOT EDIT. Source: set_theory_prover/docs/reference/proof_words.txt. Generator: set_theory_prover/tools/proof_words.py -->
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{html.escape(title)}</title>
<link rel="stylesheet" href="{up}css/section_pages.css">
<style>
{STYLE}
</style>
</head>
<body>
<main>
{lead}
<h1>{html.escape(title)}</h1>
{body}</main>
</body>
</html>
"""


def pages():
    """{path from the root of the site: HTML}"""
    found, result, index = entries(), {}, []
    for language, (heading, where) in LANGUAGES.items():
        here = [(entry, value) for (l, entry), value in found.items() if l == language]
        items = lambda up, own=None: "".join(f"<strong>{html.escape(t)}</strong> " if e == own else f'<a href="{up}{e}.html">{html.escape(t)}</a> ' for e, (t, _, _) in here)
        index.append(f'<section class="card">\n<h2>{heading}</h2>\n<p>They stand in {where}.</p>\n<p class="words">{items(language + "/")}</p>\n</section>\n')
        for entry, (title, paragraphs, examples) in here:
            if not paragraphs:
                raise WordError(f"no text for {language}/{entry}")
            try:
                body = "".join(f"<p>{marked(p, language, found)}</p>\n" for p in paragraphs) + "".join(example(*e) for e in examples)
            except (WordError, OSError, TypeError) as error:
                raise WordError(f"{language}/{entry}: {error}") from error
            body += f'<h2>{heading}</h2>\n<p class="words">{items("", entry)}</p>\n'
            nav = '<nav><a href="../../index.html">Obelisk home</a> · <a href="../index.html">Words of the proofs</a></nav>'
            result[f"words/{language}/{entry}.html"] = page(title, nav, body, "../../")
    result["words/index.html"] = page("Words of the proofs", '<nav><a href="../index.html">Obelisk home</a> · <a href="../syntaxes/index.html">Syntaxes</a></nav>',
                                      '<p class="lead">What each word and sign of a displayed proof means. In a proof, each of them links to its page here.</p>\n' + "".join(index), "../")
    return result


def main():
    if len(sys.argv) != 2 or sys.argv[1] != "--check" and not os.path.isdir(os.path.join(sys.argv[1], "css")):
        print(__doc__, file=sys.stderr)
        return 2
    try:
        found = pages()
    except WordError as error:
        print(f"proof_words: {error}", file=sys.stderr)
        return 1
    if sys.argv[1] == "--check":
        print(f"proof_words: {len(found)} pages")
        return 0
    site = sys.argv[1]
    shutil.rmtree(os.path.join(site, "words"), ignore_errors=True)
    for path, text in found.items():
        target = os.path.join(site, path)
        os.makedirs(os.path.dirname(target), exist_ok=True)
        with open(target, "w", encoding="utf-8") as f:
            f.write(text)
    missing = {a for path, text in found.items() for a in re.findall(r'href="([^"#]+)', text)
               if not os.path.exists(os.path.join(site, os.path.dirname(path), a))}
    if missing:
        print("proof_words: not on the site: " + ", ".join(sorted(missing)), file=sys.stderr)
    print(f"proof_words: {len(found)} pages")
    return 0


if __name__ == "__main__":
    sys.exit(main())
