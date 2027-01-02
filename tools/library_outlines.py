#!/usr/bin/env python3
"""The outlines of the libraries, the theories that texts/ builds on MKTD3 or ZFCT and program/mktds/ on MKTDS: SITE/<FOLDER>/<FOLDER>_outline.html, in
the format of the outlines of the systems.

    python3 tools/library_outlines.py --folders  # the folders on the site
    python3 tools/library_outlines.py SITE [FOLDER...]   # all or some; after the formalised texts (tools/papers_index.py), whose pages the rows link

The libraries, their chapters and the titles of the sections are docs/reference/library_outlines.txt. A section is one theory file, a row one
block of it. A name leads to its row: in this library, in the library that declares it, or in the outline of its system. The name of a row leads to
the theory file. The statements are printed by program/obt/site/library_rows.ML in the notation of the outline of that system.
The library over MKTDS has its proofs in Standard ML and in .mktds files; its rows come from program/mktds/site/library_rows.ML, which needs all of MKTDS: half a
minute after `tools/libraries.py check mktds` has passed, else about 15 minutes.
"""
# [WHY] (operator, 2026-12-29) decisions mktd3/libraries and mktds/library: a library is no system, so it has an outline and no pages of entries, rules or models.
import contextlib
import html
import io
import itertools
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(REPO), str(REPO / "tools")]
import admissible  # noqa: E402
import definition_examples  # noqa: E402
import outline_parts  # noqa: E402
import statement_lines  # noqa: E402
import theory_files  # noqa: E402
import view_obt  # noqa: E402
from tools.libraries import Checker, System  # noqa: E402
from tools.polyml import run_polyml  # noqa: E402
from tools.sml_utils import sml_string  # noqa: E402

TEXTS = REPO / "texts"
SPEC = REPO / "docs/reference/library_outlines.txt"
# system -> (the theory file with its rules, its notation in SML)
CORES = {"MKTD3": ("mktd3_types.obt", "MKTD3Pages.notation"), "ZFCT": ("zfct.obt", "ZFCTNotation.notation")}
DECLARATION = "TypeDeclaration"
PARTS = ("Rule", "Empty", "Remark")   # rows of library_rows.ML that are lines of the TypeDeclaration above them
REST = "Further files"
FAMILY = 4                          # so many rows of one family make a closed section
SML = "program/mktds"              # the "folder of texts" of the library over MKTDS
URL = re.compile(r"https://[^\s<>]*[^\s<>.,;:)]")
USE = re.compile(r'^(?:use|model) "([^"]+)"', re.M)
BLOCK = re.compile(r"(?:Type|Const|Axm|Thm|Schema|Example|Counterexample|abbrev\w+|Admissible\w+|[ \t]+(?:and|with)(?=\s+\S+ : ))\s+([^\s:(]+)")
EXAMPLE = re.compile(r"# (?:Example|Counterexample): ")   # [WHY] (Morty, 2026-12-30) an example is read after the definition; decision mktd3/definition-comments
HEADING = re.compile(r"^# =+ (.*\S) =+$")     # "# ==== sets ====" in a theory file, above the first block that it is about
DEFINING = re.compile(r"^# Defining (\S+): (.+)$", re.M)   # the laws that define a symbol; decision systems/defining-axioms
ADDRESS = re.compile(r'<a href="@([^"]*)"([^>]*)>(.*?)</a>', re.S)
LOADS = ("shared/libs/000_use_all_libs.ML", "shared/html/html_common.ML", "shared/html/minimal_system_pages.ML", "obt/obt_type_checker.ML",
         "obt/obt_files.ML", "obt/site/mktd3_pages.ML", "zfct/site/zfct_notation.ML", "obt/site/library_rows.ML")


class Library:
    def __init__(self, folder, title, texts, system="MKTD3"):
        self.folder, self.title, self.texts, self.system, self.about, self.chapters = folder, title, texts, system, [], []
        self.comments = {}      # file -> the lines of the comment of its section
        self.without_rows = []  # files with no section (lines "~ FILE"), such as copies that a program writes

    def files(self):
        return [name for _, files in self.chapters for name, _ in files]


def libraries(spec, texts):
    """The libraries of the text spec, each with every file of its folders of texts."""
    found = []
    for line in spec.splitlines():
        line = line.strip()
        parts = [p.strip() for p in line.lstrip("@#").split("|")]
        if line.startswith("@"):
            found.append(Library(parts[0], parts[1], parts[2].split(), *parts[3:]))
            if found[-1].system not in CORES:
                raise SystemExit(f"library_outlines: {parts[0]}: no system {parts[3]}; known: {', '.join(CORES)}")
        elif not line or not found:
            continue
        elif line.startswith("#"):
            found[-1].chapters.append((parts[0], []))
        elif line.startswith("~"):
            found[-1].without_rows += line[1:].split()
        elif found[-1].chapters and len(parts) == 1:
            found[-1].comments.setdefault(found[-1].files()[-1], []).append(line)
        elif found[-1].chapters:
            found[-1].chapters[-1][1].append((parts[0], parts[1]))
        else:
            found[-1].about.append(line)
    for library in found:
        if library.texts == [SML]:
            continue
        there = {f"{t}/{p.stem}" for t in library.texts for p in (Path(texts) / t).glob("*.obt")}
        listed = library.files()
        for name in sorted(set(listed + library.without_rows) - there):
            print(f"library_outlines: {library.folder}: no such file: {name}")
        if len(set(listed)) != len(listed):
            raise SystemExit(f"library_outlines: {library.folder}: a file is listed twice")
        library.chapters = [(t, [f for f in files if f[0] in there]) for t, files in library.chapters]
        library.chapters = [c for c in library.chapters if c[1]]
        rest = sorted(there - set(listed) - set(library.without_rows))
        if rest:
            print(f"library_outlines: {library.folder}: without a chapter: {', '.join(rest)}")
            library.chapters.append((REST, [(name, name.split("/")[1].replace("_", " ").capitalize()) for name in rest]))
    return found


def comments(text):
    """The comment at the beginning of a theory file, up to an empty line or a [WHY], and name -> the comment above a block."""
    head, above, lines = [], {}, text.split("\n")
    for line in lines:
        said = line[1:].strip()
        if not line.startswith("#") or said.startswith("[WHY]") or (head and not said):
            break
        if said.startswith("Written by tools/"):    # for whoever changes the file, not for a reader
            continue
        if not re.fullmatch(r"\S+\.obt", said):
            head.append(line)
    block = []
    for line in lines:
        m = BLOCK.match(line)
        if m:
            above.setdefault(m[1], block)
        line = HEADING.sub(r"# \1", line)
        block = block + [line] if line.startswith("#") and not re.match(r"#\s*-{3,}", line) else []
        if block and DEFINING.match(line):
            block.pop()
    return head, above


def explained(lines):
    """The comment above a block in two parts: what stands before the statement, and the examples, which stand after it."""
    first = next((i for i, line in enumerate(lines) if EXAMPLE.match(line)), len(lines))
    return lines[:first], lines[first:]


def defining(text):
    """symbol -> the laws that define it, from the lines "# Defining SYMBOL: LAW, LAW" of a theory file."""
    return {symbol: re.split(r",\s*", laws.strip()) for symbol, laws in DEFINING.findall(text)}


def proof_lines(text):
    """name -> (first, last line) of the proof of a theorem."""
    found = {}
    for m in re.finditer(r"^(?:Thm|Schema|Example|Counterexample|abbrevPrf|AdmissibleAxiom|AdmissibleConst[^;]*?\bwith) +(\S+)\s.*?:=\s*(.*?)\s*;[ \t]*$", text, re.S | re.M):
        found[m[1]] = (text.count("\n", 0, m.start(2)) + 1, text.count("\n", 0, m.end(2)) + 1)
    return found


def rows_of(paths, files, notation):
    """path -> [(kind, name, block, symbol, html)] for theory files, each of which stands after those it uses; notation: an SML value."""
    number = {path: i for i, path in enumerate(paths)}
    with tempfile.TemporaryDirectory() as tmp:
        jobs = []
        for path, i in number.items():
            copy = Path(tmp) / f"{i}.obt"
            copy.write_text(files.texts[path], encoding="utf-8")
            jobs.append(f"({sml_string(str(copy))}, {[number[p] for p in files.closure(path)[:-1]]})")
        output = Path(tmp) / "rows"
        loads = "\n".join(f"use {sml_string(name)};" for name in LOADS)
        code, out, err = run_polyml(f'val _ = OS.FileSys.chDir "program";\n{loads}\n'
                                    f"val _ = LibraryRows.write {notation} {sml_string(str(output))} [{', '.join(jobs)}];", timeout=300, heap=1500)
        if code:
            raise SystemExit(f"library_outlines: the theory files were not read:\n{out[-3000:]}\n{err}")
        found = {path: [] for path in paths}
        for line in output.read_text(encoding="utf-8").split("\n")[:-1]:
            i, *row = line.split("\t")
            found[paths[int(i)]].append(row)
    return found


def separate_names(place, statements, symbols):
    """No rule, axiom or theorem has the name of a symbol: decision systems/rule-and-symbol-names."""
    shared = sorted(set(statements) & set(symbols))
    if shared:
        raise SystemExit(f"library_outlines: {place}: a rule, axiom or theorem has the name of a symbol: {', '.join(shared)}")


def comment_span(body):
    """A line of a comment, as outline_comment_span (program/shared/html/html_common.ML) writes it; body: HTML."""
    return f'<span class="ol-comment"># {body}</span>\n'


def comment(text):
    link = lambda m: f'<a href="{m[0]}" target="_blank" rel="noopener">{m[0]}</a>'
    return comment_span(URL.sub(link, html.escape(text[1:].removeprefix(" "))))


def use_line(word, shown, name):
    """The line ("use" or "model") with which a theory file uses the file name of texts/, linked to its page."""
    return f'<span class="ol-comment">{word} &quot;<a href="../texts/{html.escape(name)}.html">{html.escape(shown)}</a>&quot;;</span>\n'


class Outlines:
    """The libraries over one system. Two files that do not use each other may declare the same name, so each name is looked up from its file."""
    def __init__(self, spec, texts, site, system="MKTD3"):
        self.texts, self.site, self.system = Path(texts).resolve(), Path(site), system
        self.core_file, notation = CORES[system]
        self.libraries = [library for library in libraries(spec, self.texts) if library.texts != [SML] and library.system == system]
        self.files = theory_files.Files()
        self.paths = {name: str(self.texts / (name + ".obt")) for library in self.libraries for name in library.files()}
        order = list(dict.fromkeys(p for path in self.paths.values() for p in self.files.closure(path)))
        self.rows = rows_of(order, self.files, notation)
        core = outline_parts.published(self.site, system) if (self.site / system / f"{system}_outline.html").exists() else ""
        self.core = set(re.findall(r'<span id="([^"]+)"><(?:span class="ol-num"|a class="ol-name")', core))
        # symbol -> the row or the rule that gives it a type, in the rules of the system
        self.core_symbols = {}
        for path in order:
            if path.endswith("/" + self.core_file):
                for _, row, _, symbol, _ in self.rows[path]:
                    if symbol:
                        self.core_symbols.setdefault(symbol, row)
        self.ids = {}       # path -> {name of a row: (folder of the library, id of its row)}
        self.symbols = {}   # path -> {symbol: the same of the row that gives it a type}
        # [WHY] A file X_model.obt declares the symbols of X.obt again, some as abbreviations of proofs: those are the symbols, no other theorems.
        separate_names(f"the libraries over {system}",
                       {row for path in self.paths.values() if not path.endswith("_model.obt") for kind, row, *_ in self.rows[path] if kind not in ("Def", DECLARATION, "Empty", "Remark")},
                       {symbol for path in self.paths.values() for kind, _, _, symbol, _ in self.rows[path] if kind in ("Def", DECLARATION, "Rule") and symbol})
        for library in self.libraries:
            taken = set()
            for name in library.files():
                here = self.ids[self.paths[name]] = {}
                symbols = self.symbols[self.paths[name]] = {}
                for kind, row, _, symbol, _ in self.rows[self.paths[name]]:
                    if kind in ("Empty", "Remark"):
                        continue
                    free = row if row not in taken else f"{name.split('/')[1]}-{row}"
                    if free in taken:
                        raise SystemExit(f"library_outlines: two rows have the name {free}")
                    taken.add(free)
                    here[row] = (library.folder, free)
                    if symbol:
                        symbols.setdefault(symbol, here[row])
        self.examples = {}      # (folder, id) of the row of a definition -> [(Example or Counterexample, (folder, id) of its row)]
        self.illustrated = {}   # (folder, id) of the row of an example -> (Example or Counterexample, its definition, (folder, id) of that or None)
        for path in self.paths.values():
            scope = self.scope(path)
            for word, name, of in definition_examples.examples(Path(path).read_text(encoding="utf-8")):
                self.illustrated[self.ids[path][name]] = (word, of, scope.get(of))
                self.examples.setdefault(scope.get(of), []).append((word, self.ids[path][name]))

    def scope(self, path):
        """symbol -> (folder, id), for the names that the file may use."""
        found = {}
        for used in self.files.closure(path):
            found.update(self.symbols.get(used, {}))
        return found

    def said(self, text):
        """A line of the comment at the beginning of a library."""
        return comment("# " + text)

    def uses(self, name):
        """[("use" or "model", the address as the theory file has it, the name of that file)] for its lines that name a file of a library."""
        named = {path: other for other, path in self.paths.items()}
        named.update({str(self.texts / (other + ".obt")): other for library in self.libraries for other in library.without_rows})
        path = Path(self.paths[name])
        text = path.read_text(encoding="utf-8")
        models = set(theory_files.MODEL.findall(text))
        found = [("model" if shown in models else "use", shown, named.get(str((path.parent / shown).resolve()))) for shown in USE.findall(text)]
        return [line for line in found if line[2]]

    def core_row(self, symbol):
        row = self.core_symbols.get(symbol, symbol)
        if row not in self.core:
            row = symbol        # an abbreviation of ZFCT has a row of its own name, not one for each rule
        # [WHY] The outline of MKTD3 has no row for some of its rules; all of them stand at its beginning.
        return f"../{self.system}/outline.html" + (f"#{html.escape(row)}" if row in self.core else "")

    @staticmethod
    def rules(parts, here, link, address):
        """The lines of a TypeDeclaration, as part_lines of program/shared/html/minimal_system_pages.ML writes them."""
        width, out, last = max((len(p[1]) for p in parts), default=0) + 2, [], None
        for kind, row, _, _, text in parts:
            if kind == "Rule":
                out.append(f'  <span id="{html.escape(here[row][1])}"><a class="ol-name" href="{address}">{html.escape(row)}</a></span>'
                           f'{" " * (width - len(row))}{ADDRESS.sub(link, text)}\n')
            elif kind == "Empty":
                out.append("  " + ("" if row == last else row).ljust(width) + comment_span(html.escape(text)))
            else:
                out.append("  " + comment_span(html.escape(text)))
            last = row
        return "".join(out)

    def count(self, name):
        """The number of the rows of a file."""
        return sum(row[0] not in PARTS for row in self.rows[self.paths[name]])

    def section(self, library, number, name, title):
        path = self.paths[name]
        with open(path, encoding="utf-8") as f:
            source = f.read()
        head, above = comments(source)
        lines, proofs, scope = view_obt.declarations(source), proof_lines(source), self.scope(path)
        page = f"../texts/{name}.html"
        core = view_obt.declarations(next((self.files.texts[p] for p in self.files.closure(path) if p.endswith("/" + self.core_file)), ""))

        def address_of(row):
            return f"#{html.escape(row[1])}" if row[0] == library.folder else f"../{row[0]}/outline.html#{html.escape(row[1])}"

        def link(m):
            symbol = html.unescape(m[1])
            if symbol.startswith("site:"):      # a sign of the judgements: MarkedSigns.page_prefix
                return f'<a href="../{html.escape(symbol[5:])}"{m[2]}>{m[3]}</a>'
            if symbol in scope:
                address = address_of(scope[symbol])
            elif symbol in core:
                address = self.core_row(symbol)
            else:
                unknown.update({symbol} - {"type", "app"})      # words of the theory files that no block declares
                return m[3]
            return f'<a href="{address}"{m[2]}>{m[3]}</a>'
        out, said, unknown = [], set(), set()
        laws, here = defining(source), self.ids[path]
        wrong = sorted((set(laws) - set(self.symbols[path])) | {law for names in laws.values() for law in names if law not in here})
        if wrong:
            raise SystemExit(f"library_outlines: {name}: a line \"# Defining\" has a name without a row in this file: {', '.join(wrong)}")
        entries, parts = [], {}     # the rows, and the lines of each TypeDeclaration
        for found in self.rows[path]:
            if found[0] in PARTS:
                parts[found[2]].append(found)
            else:
                entries.append(found)
                parts.setdefault(found[2], [])
        words = admissible.words(self.files.admitted[path])     # the word of the file in the place of Def, Thm and Axm
        for i, (kind, row, block, symbol, statement) in enumerate(entries, 1):
            line = lines.get(symbol) or lines.get(row.partition(".")[0]) or lines[block]
            notes, examples = explained([] if block in said else above.get(block, []))
            said.add(block)
            word, of, definition = self.illustrated.get(here[row], (words.get(row, kind), "", None))
            shown = f'<a href="{address_of(definition)}" class="sym-link">{html.escape(of)}</a>' if definition else html.escape(of)
            out.append(f'<span id="{html.escape(here[row][1])}"><span class="ol-num">{number}.{i} </span>'
                       f'<span class="ol-kind ol-{kind}">{word} </span><a class="ol-name" href="{page}#L{line}">{html.escape(row)}</a>' +
                       (f' <span class="ol-kind ol-{kind}">of</span> {shown}\n' if of else
                        f" {ADDRESS.sub(link, statement)}\n" if kind == DECLARATION and statement else "\n") +
                       "".join("  " + comment(n) for n in notes) +
                       (self.rules(parts[block], here, link, f"{page}#L{line}") if kind == DECLARATION else f"  {ADDRESS.sub(link, statement)}\n") +
                       "".join("  " + comment(n) for n in examples))
            if symbol and self.symbols[path].get(symbol) == here[row]:
                out += ["  " + comment_span(f'{word}, proved: <a href="{address_of(example)}">{html.escape(example[1])}</a>')
                        for word, example in self.examples.get(here[row], [])]
            if symbol in laws and self.symbols[path][symbol] == here[row]:     # the row that declares it, not its computation rules
                links = ", ".join(f'<a href="#{html.escape(here[law][1])}">{html.escape(law)}</a>' for law in laws[symbol])
                out.append("  " + comment_span(f'defining law{"s" if len(laws[symbol]) > 1 else ""}: {links}'))
            if row in proofs:
                first, last = proofs[row]
                out.append(f'<span class="ol-proof">Proof. <a class="ol-dots" href="{page}#L{first}" data-last="L{last}" title="Show the proof">'
                           "(...)</a> QED.</span>\n")
            out.append("</span>")
        if unknown:
            print(f"library_outlines: {name}: no row for {', '.join(sorted(unknown))}")
        return (f'<details class="ol-sec" open><summary class="ol-head">{number}. {html.escape(title)} ({self.count(name)})</summary>' +
                "".join(comment(n) for n in head) + "".join(use_line(*used) for used in self.uses(name)) + "".join(out) + "</details>")

    def page(self, library):
        body, number, width = [self.said(line) for line in library.about], 0, 0
        # [WHY] (operator, 2026-12-30) The files of other libraries stand here as the theory files name them, instead of a sentence that says it.
        own = set(library.files())
        # A file that one file uses and another one takes as a model is shown once, with "use".
        others = {other: (word, shown) for word, shown, other in sorted((line for name in library.files() for line in self.uses(name))) if other not in own}
        body += [use_line(*line, other) for other, line in sorted(others.items())]
        for title, files in library.chapters:
            sections = []
            for name, name_shown in files:
                number += 1
                width = max(width, len(f"{number}.{self.count(name)} "))
                sections.append(self.section(library, number, name, name_shown))
            count = sum(self.count(name) for name, _ in files)
            body.append(f'<details class="ol-sec" open><summary class="ol-head">{html.escape(title)} ({count})</summary>{"".join(sections)}</details>')
        title, downloads = html.escape(library.title), [("html", "html"), ("pdf", "pdf")]
        links = "|".join(f'<a href="../outlines/{library.folder}.{end}" download>{shown}</a>' for shown, end in downloads)
        return ('<!DOCTYPE html>\n<!-- generated by set_theory_prover/tools/library_outlines.py -->\n<html lang="en"><head><meta charset="UTF-8">'
                '<meta name="viewport" content="width=device-width, initial-scale=1">'
                f'<title>{title} outline</title><link rel="stylesheet" href="../css/obelisk_pages.css"><link rel="stylesheet" href="../css/formula_display.css">'
                f'<script src="../js/formula_display.js" defer></script></head><body data-theory="{library.folder}" class="outline-page">'
                f'<header class="outline-heading"><h1>{title} outline</h1><nav aria-label="Outline navigation"><a href="../index.html">Obelisk home</a> '
                f'&middot; [{links}]</nav></header><main><div class="outline" style="--numbers: {width}ch">{"".join(body)}</div></main></body></html>\n')


DEFINITION_COMMENTS = REPO / "docs/reference/selector_proofs_comments.txt"
SOURCE = "https://github.com/georgydunaev/set_theory_prover/blob"


def source_commit():
    """The last commit that changed the library over MKTDS. A link to it keeps the numbers of the lines right."""
    run = subprocess.run(["git", "-C", str(REPO), "log", "-1", "--format=%H", "--", f":(glob){SML}/*.ML", f":(glob){SML}/*.mktds"], capture_output=True, text=True)
    return run.stdout.strip() or "main"


class MktdsOutline(Outlines):
    """The library over MKTDS: its rows are definitions and theorems of Standard ML files and .mktds files."""

    def __init__(self, spec, site, rows):
        """rows: the lines that program/mktds/site/library_rows.ML writes."""
        self.site = Path(site)
        self.libraries = [library for library in libraries(spec, TEXTS) if library.texts == [SML]]
        core = outline_parts.published(self.site, "MKTDS") if (self.site / "MKTDS/MKTDS_outline.html").exists() else ""
        self.core = set(re.findall(r'<span id="([^"]+)"><span class="ol-num"', core))
        self.rows, self.own = {}, set()
        self.sources_shown = {}     # .mktds file -> its lines as HTML
        library, = self.libraries
        lines = [line for line in DEFINITION_COMMENTS.read_text(encoding="utf-8").splitlines() if line and not line.startswith("#")]
        self.families = [line[2:].split(" | ", 1) for line in lines if line.startswith("@ ")]
        explained = dict(line.split(" | ", 1) for line in lines if not line.startswith("@ "))
        for path in sorted((REPO / SML).glob("mktds_*.mktds")):     # a .mktds file says itself what its definitions mean
            explained.update(re.findall(r'^definition (\w+)[^"\n]*"([^"]*)"', path.read_text(encoding="utf-8"), re.M))
        for line in rows:
            kind, first, second, statement = line.split("\t")
            if kind == "File":
                self.sources_shown[first.rpartition(".")[0]] = statement.split("\f")
                continue
            if kind == "Def":
                name, file, notes = second, first.rpartition(".")[0], re.split(r" \| (?=Example: |Counterexample: )", explained[second]) if second in explained else []
            else:
                name, file, notes = first, self.file_of(first), [second]
            if name in self.own:
                raise SystemExit(f"library_outlines: two rows have the name {name}")
            self.own.add(name)
            self.rows.setdefault(file, []).append((kind, name, notes, statement))
        silent = [name for found in self.rows.values() for kind, name, notes, _ in found if kind == "Def" and not notes]
        if silent:
            print(f"library_outlines: {library.folder}: without a comment in {DEFINITION_COMMENTS.name}: {', '.join(silent)}")
        gone = sorted(set(explained) - self.own)
        if gone:
            print(f"library_outlines: {library.folder}: {DEFINITION_COMMENTS.name} explains what the outline does not have: {len(gone)} definitions, {', '.join(gone[:10])}")
        listed = library.files()
        for name in sorted(set(listed) - set(self.rows)):
            print(f"library_outlines: {library.folder}: no rows from {name}")
        rest = sorted(set(self.rows) - set(listed))
        if rest:
            print(f"library_outlines: {library.folder}: without a chapter: {', '.join(rest)}")
            library.chapters.append((REST, [(name, name.split("/")[1].replace("_", " ").capitalize()) for name in rest]))
        library.chapters = [(t, [f for f in files if f[0] in self.rows]) for t, files in library.chapters]
        self.paths = {name: name for name in self.rows}
        self.commit = source_commit()

    def uses(self, name):
        return []       # its lines "use" are not shown

    def file_of(self, theorem):
        """The file whose program has the proof: that of the structure which the list of theorems names, or the one that declares a value of this name."""
        if not hasattr(self, "sources"):
            self.sources = {f"mktds/{p.stem}": p.read_text(encoding="utf-8") for p in sorted((REPO / SML).glob("mktds_*.ML"))
                            if p.stem not in ("mktds_all", "mktds_theorems")}
            # ("name", "meaning", MKTDSStructure.value): the last structure of the entry has the proof
            listed = (REPO / SML / "mktds_theorems.ML").read_text(encoding="utf-8")
            self.opened = set(re.findall(r"\bMKTDS\w+", " ".join(re.findall(r"\bopen ((?:MKTDS\w+\s+)+)", listed))))
            entries = re.findall(r'\("(\w+)",\s*"[^"]*",([^"]*?)\)(?:,|\])', listed)
            # library.mktds belongs to the system
            self.texts = {f"mktds/{p.stem}": p.read_text(encoding="utf-8") for p in sorted((REPO / SML).glob("mktds_*.mktds"))}
            self.structures = {name: re.findall(r"\b(MKTDS\w+)\.", proof)[-1:] for name, proof in entries}
        for name, text in self.texts.items():
            if re.search(rf"^theorem {theorem}\b", text, re.M):
                return name
        for structure in self.structures.get(theorem, []):
            return next(name for name, text in self.sources.items() if re.search(rf"^structure {structure}\b", text, re.M))
        value = re.compile(rf"\bval (?:\([^)=]*\b{theorem}\b[^)=]*\)|{theorem}) *=")
        found = [name for name, text in self.sources.items() if value.search(text)]
        if len(found) > 1:      # a local value of another file has the same name; the list of theorems opens the structure of this one
            found = [name for name in found if self.opened & set(re.findall(r"^structure (\w+)", self.sources[name], re.M))]
        if len(found) != 1:
            raise SystemExit(f"library_outlines: the proof of {theorem} is in {found or 'no file'}")
        return found[0]

    def row_of(self, entry):
        """The address of the row of an entry: here, or in the outline of MKTDS, there of the definition if it has one."""
        if entry in self.own:
            return "#" + entry
        found = next((row for row in (f"def_{entry}", entry) if row in self.core), None)
        return found and f"../MKTDS/outline.html#{found}"

    def statement(self, text):
        """A statement whose signs have the addresses of their rows; text: HTML with links to "@" and an entry, from library_rows.ML."""
        def link(m):
            entry = html.unescape(m[1])
            address = "../" + entry[5:] if entry.startswith("site:") else self.row_of(entry)
            return f'<a href="{html.escape(address)}"{m[2]}>{m[3]}</a>' if address else m[3]
        return ADDRESS.sub(link, text)

    # the signs of a comment -> their entries; a sign with two meanings, such as a bracket, has none
    SIGNS = {"∈": "membership", "∉": "membership", "=": "equality", "≠": "equality", "⊥": "falsity", "¬": "negation", "∧": "conjunction", "∨": "disjunction",
             "⟶": "implication", "⟷": "equivalence", "∀": "forall", "∃": "exists", "⊆": "Subclass", "∅": "empty_class", "⋃": "union", "ω": "omega", "⟨": "pair", "⟩": "pair"}

    def said(self, text):
        """A comment in which the names of definitions and theorems, such as Proves or axiom_lemma, are links."""
        def link(m):
            address = self.row_of(self.SIGNS[m[0]]) if m[0] in self.SIGNS else self.row_of(m[0]) if "_" in m[0] or re.search(r"[a-z][A-Z]|[a-z]{2}\d", m[0]) or m.string[m.end():][:1] == "(" else None
            return f'<a href="{address}" class="sym-link">{m[0]}</a>' if address else m[0]
        # [WHY] An address of the web is a link already, and names stand only outside of tags.
        # [WHY] the comments of theorems are strings of Standard ML, which have ASCII letters only
        text = text.replace("<-->", "⟷").replace("-->", "⟶")
        text = re.sub(r"\b(Sigma|Pi)_(?:\((n \+ 1)\)|(\w)\b)", lambda m: {"Sigma": "Σ", "Pi": "Π"}[m[1]] + ("ₙ₊₁" if m[2] else m[3].translate(str.maketrans("0123n", "₀₁₂₃ₙ"))), text)
        parts = re.split(r"(<a .*?</a>|<[^>]*>|&[^;]*;)", comment("# " + text))
        return "".join(part if i % 2 else re.sub(r"[A-Za-z]\w*|[" + "".join(self.SIGNS) + "]", link, part) for i, part in enumerate(parts))

    def address_of_source(self, file, name, kind):
        """The place in the repository of the program that makes a definition or proves a theorem."""
        ending = next((e for e in (".mktds", ".ML") if (REPO / "program" / (file + e)).exists()), ".ML")
        source = REPO / "program" / (file + ending)
        text = source.read_text(encoding="utf-8") if source.exists() else ""
        place = re.search(rf"^(?:definition|theorem) {name}\b" if ending == ".mktds" else rf'"{name}"' if kind == "Def"
                          else rf"\bval (?:\([^)=]*\b{name}\b[^)=]*\)|{name}) *=", text, re.M)
        line = f"#L{text.count(chr(10), 0, place.start()) + 1}" if place else ""
        return f"{SOURCE}/{self.commit}/program/{file}{ending}{line}"

    def lemma_address(self, name):
        """The program of a lemma that has no row, which a Standard ML file gives to the .mktds files (MKTDSTheoryFiles.give), or None."""
        for declared in (rf"\bval {name} *=", rf'\("{name}",'):
            for file, text in getattr(self, "sources", {}).items():
                place = re.search(declared, text)
                if place:
                    return f"{SOURCE}/{self.commit}/program/{file}.ML#L{text.count(chr(10), 0, place.start()) + 1}"
        return None

    def source_pages(self, folder):
        """{file name: HTML} for each .mktds file: its text, coloured, each word and sign a link. The rows show the proofs from these pages."""
        def link(m):
            entry = html.unescape(m[2])
            address = self.row_of(entry)
            address = f"outline.html{address}" if address and address.startswith("#") else address or self.lemma_address(entry)
            return f'<a{m[1]} href="{html.escape(address)}">{m[3]}</a>' if address else f"<span{m[1]}>{m[3]}</span>"
        pages = {}
        for file, lines in self.sources_shown.items():
            name = file.split("/")[1]
            # mktds_source_page.ML writes its addresses for the pages of entries, one folder deeper
            rows = [f'<span id="L{n}"><a class="line" href="#L{n}" data-n="{n}"></a>{re.sub(r'<a([^>]*) href="@([^"]*)">(.*?)</a>', link, line).replace("../../", "../")}</span>'
                    for n, line in enumerate(lines, 1)]
            pages[name + ".html"] = view_obt.document(name + ".mktds", name + ".mktds", rows, len(rows), "../css/site.css",
                                                      f'<p><a href="outline.html">Outline of {html.escape(folder.title)}</a></p>\n')
        return pages

    def proof_address(self, file, name):
        """(address, last line) of the proof of a theorem on the page of its .mktds file: the lines between `proof` and `qed`."""
        lines = (REPO / "program" / (file + ".mktds")).read_text(encoding="utf-8").split("\n")
        start = next(i for i, line in enumerate(lines) if re.match(rf"theorem {name}\b", line))
        first = next(i for i in range(start, len(lines)) if lines[i].rstrip() == "proof")
        last = next(i for i in range(first, len(lines)) if re.match(r"qed\b", lines[i]))
        return f"{file.split('/')[1]}.html#L{first + 2}", f"L{last}"

    @staticmethod
    def folded(statement):
        """A very long statement, such as a proof that is written out as a term, is folded behind its first line."""
        first, _, rest = statement.partition("\n")
        size = len(re.sub(r"\n *", " ", html.unescape(re.sub(r"<[^>]*>", "", statement))))
        return f"  {statement}\n" if size < 3000 or not rest else (
            f'<details class="ol-long"><summary title="Show the statement">  {first} … <span class="ol-dots">({size:,} characters)</span></summary>{rest}</details>')

    def family(self, entry):
        """The number of the family of a row: definitions that a program makes alike, one for each sign or rule. None: it has none."""
        kind, name = entry[:2]
        return next((i for i, (pattern, _) in enumerate(self.families) if re.fullmatch(pattern, name)), None) if kind == "Def" else None

    def section(self, library, number, name, title):
        """[WHY] A family of several rows that stand together is a closed section: almost half of all definitions, which few readers want one by one."""
        out = [self.said(line) for line in library.comments.get(name, [])]
        number_of_row = itertools.count(1)
        for family, rows in itertools.groupby(self.rows[name], self.family):
            rows = list(rows)
            shown = self.rows_shown(number, number_of_row, name, rows)
            out += shown if family is None or len(rows) < FAMILY else [
                f'<details class="ol-sec"><summary class="ol-head">{len(rows)} definitions: {html.escape(self.families[family][1])}</summary>{"".join(shown)}</details>']
        return (f'<details class="ol-sec" open><summary class="ol-head">{number}. {html.escape(title)} ({len(self.rows[name])})</summary>' +
                "".join(out) + "</details>")

    def rows_shown(self, number, number_of_row, name, rows):
        out = []
        for (kind, row, notes, statement), i in zip(rows, number_of_row):      # rows first: at their end zip takes no number
            source = self.address_of_source(name, row, kind)
            dots = f'data-page="yes" href="{source}" title="The program that makes the proof"'
            if name in self.sources_shown:
                source = f"{name.split('/')[1]}.html" + source[source.rfind("#"):]
                if kind == "Thm":
                    address, last = self.proof_address(name, row)
                    dots = f'href="{address}" data-last="{last}" title="Show the proof"'
            out.append(f'<span id="{row}"><span class="ol-num">{number}.{i} </span><span class="ol-kind ol-{kind}">{kind} </span>'
                       f'<a class="ol-name" href="{source}">{row}</a>\n' + "".join("  " + self.said(n) for n in notes) +
                       f"{self.folded(statement_lines.lines(self.statement(statement)))}" +
                       (f'<span class="ol-proof">Proof. <a class="ol-dots" {dots}>(...)</a> QED.</span>\n'
                        if kind == "Thm" else "") + "</span>")
        return out


def mktds_rows():
    """[WHY] The tool that checks the libraries loads them from its saved state if they have passed: seconds, not a quarter of an hour. Otherwise it checks them first."""
    with tempfile.TemporaryDirectory() as tmp:
        output, script, said = Path(tmp) / "rows", Path(tmp) / "rows.ML", io.StringIO()
        script.write_text(f'val library_rows_output = {sml_string(str(output))};\nPolyML.use "mktds/site/library_rows.ML";\n', encoding="utf-8")
        with contextlib.redirect_stdout(said):
            failed = Checker(System("mktds")).run(files=[script])
        if failed:
            raise SystemExit(f"library_outlines: the library over MKTDS was not loaded:\n{said.getvalue()[-3000:]}")
        return output.read_text(encoding="utf-8").split("\n")[:-1]


def main():
    if len(sys.argv) < 2:
        sys.stderr.write(__doc__)
        return 2
    if sys.argv[1] == "--folders":
        print(" ".join(re.findall(r"^@ (\w+)", SPEC.read_text(encoding="utf-8"), re.M)))
        return 0
    site = Path(sys.argv[1])
    spec, wanted = SPEC.read_text(encoding="utf-8"), sys.argv[2:]
    known, system = {}, {}
    for library in libraries(spec, TEXTS):
        known[library.folder], system[library.folder] = library.texts == [SML], library.system
    if set(wanted) - set(known):
        raise SystemExit(f"library_outlines: no such library: {', '.join(sorted(set(wanted) - set(known)))}")
    wanted = wanted or list(known)
    systems = dict.fromkeys(system[f] for f in wanted if not known[f])
    for made in [Outlines(spec, TEXTS, site, s) for s in systems] + (
            [MktdsOutline(spec, site, mktds_rows())] if any(known[f] for f in wanted) else []):
        for library in made.libraries:
            if library.folder in wanted:
                pages = outline_parts.checked_split(made.page(library), library.folder)
                outline_parts.write(site, library.folder, pages)
                for file, page in made.source_pages(library).items() if known[library.folder] else ():
                    (site / library.folder / file).write_text(page, encoding="utf-8")
                print(f"{library.folder}: {sum(len(made.rows[made.paths[n]]) for n in library.files())} rows, {len(pages)} pages")
    return 0


if __name__ == "__main__":
    sys.exit(main())
