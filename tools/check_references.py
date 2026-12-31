#!/usr/bin/env python3
"""
tools/check_references.py -- cross-repository consistency of references to index entries.

[WHY] The book (foundations), the Obelisk site's hand-written pages, the author's site and the
set_theory_prover docs all mention index entries (e.g. "thm_omega_cardinal") and their
status ("machine-checked", "not proved").  The only source of these facts is the generated
report obeliskproofassistant.github.io/generated/theory_db.json.  This script reads that report
and flags text that disagrees with it, so no repository repeats the facts by hand.

Checks, for every file scanned:
  1. a name that looks like an entry name (def_/axm_/thm_/rul_/stm_ + snake_case, or
     Def/Axm/Thm/Rul + CamelCase, the form until 2026-12-05) exists in the report;
  2. a cross-reference uses the entry name alone;
  3. a claim word next to a name ("machine-checked", "verified", "proved", "not proved", ...)
     agrees with the entry's status (Verified or not);
  4. (book chapters only, foundations #8123) every index entry named in a chapter shows its
     exported statement there with \\pedestalstmt{Name}, unless the chapter says why not in a
     comment line "% no-pedestalstmt: Name -- reason".
  5. (the report itself, D1, docs/want/plans/archive/PLAN_7_QUOTED_SEQUENT.md) no slot of a sequent, hypothesis or
     conclusion, holds a letter stored @Fm in an entry's pedestal_ast_unicode: every slot holds an
     object of type Fm, so a letter there is stored @Fm.Expression.
  6. (the book and the hand-written pages of the two sites) a snake_case name of an entry or lemma (lem_) has a page on the
     site. A name that exists only in the code tells a reader nothing. The documents of this repository may name code.
  7. (the hand-written pages of the Obelisk site, with llms.txt and llms-full.txt) every path program/... exists here.

Usage:  python3 tools/check_references.py [--quiet]   exit 1 if anything is flagged
"""
import json
import os
import re
import sys
from pathlib import Path
from pedestal_pass import check_reports
from workspace_paths import REPO_DIR, workspace_dir

# [WHY] This checkout is read where it is (also a worktree); the other clones beside the main checkout.
WS = workspace_dir()
DB = os.path.join(WS, "obeliskproofassistant.github.io/generated/theory_db.json")

# [WHY] Entry names are lowercase snake_case (thm_omega_cardinal); the
# CamelCase form used until 2026-12-05 (ThmOmegaCardinal) is matched so that an old name is flagged.
NAME = r"(?:(?:Def|Axm|Thm|Rul)[A-Z][A-Za-z0-9]+|(?:def|axm|thm|rul|stm)_[a-z0-9]+(?:_[a-z0-9]+)*)"
NUM = r"[1-5]\.\d{2,}(?!\d)"
# a number and a name at most a few separator characters apart, either order
SEP = r"(?:[\s~,:()]|\\,|\\texttt\{|\\allowbreak\s*|\}|\{|\\_|-){0,6}"
NUM_NAME = re.compile(r"(?<![\d.])(" + NUM + r")" + SEP + r"(" + NAME + r")")
NAME_NUM = re.compile(r"(" + NAME + r")\}?\s*\(\s*(?:entry\s*)?(" + NUM + r")\s*[),;]")
BARE = re.compile(r"\b(" + NAME + r")\b")
POSITIVE = re.compile(r"machine[- ]checked|mechanically verified|statement[- ]exact|pedestal[- ]checked|is verified|proved in (?:the )?pedestal", re.I)
NEGATIVE = re.compile(r"not (?:yet )?proved|unproved|not machine[- ]checked|no pedestal proof", re.I)

# names that look like entry names but are not entries (LaTeX labels)
NOT_ENTRIES = {"DefEq"}


def code_identifiers():
    """Every Def/Axm/Thm/Rul-style identifier that occurs in set_theory_prover/program (SML
    structures such as ThmWithPrf, MKTD3 records, helper names).  A name in a document that is
    neither an index entry nor one of these points at nothing."""
    ids = set()
    root = os.path.join(REPO_DIR, "program")
    for dirpath, dirs, files in os.walk(root):
        for f in files:
            if f.endswith((".ML", ".mktd1", ".mktd3")):
                ids.update(BARE.findall(open(os.path.join(dirpath, f), encoding="utf-8", errors="replace").read()))
    # [WHY] Theorems declared in .mktd3 programs are code too.
    for dirpath, dirs, files in os.walk(os.path.join(REPO_DIR, "program/mktd3/examples")):
        for f in files:
            if f.endswith(".mktd3"):
                ids.update(BARE.findall(open(os.path.join(dirpath, f), encoding="utf-8", errors="replace").read()))
    for f in os.listdir(os.path.join(REPO_DIR, "examples")):
        if f.endswith(".mktd3"):
            ids.update(BARE.findall(open(os.path.join(REPO_DIR, "examples", f), encoding="utf-8", errors="replace").read()))
    return ids


PAGE_NAME = re.compile(r"\b((?:def|axm|thm|rul|stm|lem)_[a-z0-9]+(?:_[a-z0-9]+)*)\b")


def published_names():
    """The names that have a page: the file names of the pages of the systems with entry names of this form."""
    site = os.path.join(WS, "obeliskproofassistant.github.io")
    return {f[:-len(".html")] for system in ("MKTD1A", "MKTD1B", "MKTD2", "MKTD3")
            for _, _, files in os.walk(os.path.join(site, system)) for f in files if f.endswith(".html")}


def book_files():
    root = os.path.join(WS, "foundations")
    main = open(os.path.join(root, "001_foundations.tex"), encoding="utf-8").read()
    files = ["001_foundations.tex"]
    for line in main.splitlines():
        if line.lstrip().startswith("%"):
            continue
        for m in re.finditer(r"\\input\{([^}]+)\}", line):
            f = m.group(1)
            if not f.endswith(".tex"):
                f += ".tex"
            if os.path.isfile(os.path.join(root, f)):
                files.append(f)
    return [os.path.join(root, f) for f in files]


def library_folders():
    """The folders of the outlines of the libraries, which tools/library_outlines.py writes."""
    with open(os.path.join(REPO_DIR, "docs/reference/library_outlines.txt"), encoding="utf-8") as spec:
        return re.findall(r"^@ (\w+)", spec.read(), re.M)


def site_files(repo):
    root = os.path.join(WS, repo)
    out = []
    for dirpath, dirs, files in os.walk(root):
        dirs[:] = [d for d in dirs if d not in (".git", "frozen", "generated", "archive", "node_modules", "tickets")]
        # [WHY] Since 2026-12-09 the generated system pages are at the site root (NBGT/, BASE/, MKTD1A/,
        # MKTD2/, MKTD3/); like generated/ they are not hand-written and were flagged by the hundred. outlines/ holds copies of their outlines,
        # glossary/ and decisions/ pages written from docs/, which are checked there.
        if dirpath == root:
            dirs[:] = [d for d in dirs if d not in (*library_folders(), "outlines", "glossary", "decisions", "NBGT", "BASE", "MKTDS", "MKTD1A", "MKTD1B", "MKTD2", "MKTD3", "ZFCT", "ROCQ", "LEAN3", "LEAN4", "HoTT", "DIHoTT", "AnTT", "HiObTT", "CuAgda", "SimplexTT",
                                                   "ISABELLE",
                                                 "Metamath")]
        for f in files:
            # the changelog tells the history of the site, with the names of its time
            if f.endswith((".html", ".md")) and not f.startswith("CHANGELOG."):
                out.append(os.path.join(dirpath, f))
    return out


def stp_docs():
    root = REPO_DIR
    out = [os.path.join(root, f) for f in ("README.md", "FACTBOOK.md", "PROJECT.dev.md", "NOTATION.txt")]
    # [WHY] Not docs/generated/: programs write it from the code, and the site run does so after this check, so an unknown
    # name there only says that an entry was renamed since the last run.
    for d in ("docs/want", "docs/decided", "docs/reference", "docs/reference/syntaxes", "docs/reference/rules", "docs/reference/models", "docs/explain"):
        p = os.path.join(root, d)
        out += [os.path.join(p, f) for f in sorted(os.listdir(p)) if f.endswith((".md", ".tex", ".txt"))]
    return [f for f in out if os.path.isfile(f)]


def strip_comments(text, path):
    if path.endswith(".tex"):
        text = "\n".join(re.sub(r"(?<!\\)%.*", "", l) for l in text.splitlines())
        # \iffalse ... \fi blocks are hidden drafts; blank them but keep line numbers
        return re.sub(r"\\iffalse.*?\\fi\b", lambda m: "\n" * m.group(0).count("\n"), text, flags=re.S)
    if path.endswith(".html"):
        # comments and scripts are not text for readers; keep line numbers
        return re.sub(r"<!--.*?-->|<script.*?</script>", lambda m: "\n" * m.group(0).count("\n"), text, flags=re.S)
    return text


def check_file(path, byname, known, book_chapter=False, published=None):
    """published: the names with a page, for a text whose readers do not see the code (check 6)."""
    raw = open(path, encoding="utf-8", errors="replace").read()
    text = re.sub(r"\\allowbreak\s*", "", strip_comments(raw, path).replace("\\_", "_"))
    issues = []

    def line_of(pos):
        return text.count("\n", 0, pos) + 1

    for m in BARE.finditer(text):
        n = m.group(1)
        if n not in byname and n not in NOT_ENTRIES and n not in known:
            issues.append((line_of(m.start()), "unknown name " + n + " (not an entry, not in the code)"))
    if published is not None:
        for m in PAGE_NAME.finditer(text):
            n = m.group(1)
            if n not in published and n not in byname and (n in known or n.startswith("lem_")):
                issues.append((line_of(m.start()), "%s has no page on the site: it exists only in the code, if at all" % n))
    pairs = [(m.group(1), m.group(2), m.start()) for m in NUM_NAME.finditer(text)]
    pairs += [(m.group(2), m.group(1), m.start()) for m in NAME_NUM.finditer(text)]
    for num, n, pos in pairs:
        e = byname.get(n)
        if e:
            issues.append((line_of(pos), "refer to %s by name" % n))
    for m in BARE.finditer(text):
        e = byname.get(m.group(1))
        if not e:
            continue
        window = text[max(0, m.start() - 160): m.end() + 160]
        verified = e.get("status") == "Verified"
        if POSITIVE.search(window) and not verified and not NEGATIVE.search(window):
            issues.append((line_of(m.start()), "%s is '%s', but the text near it claims a pedestal proof" % (m.group(1), e.get("status"))))
        if NEGATIVE.search(window) and verified and not POSITIVE.search(window):
            issues.append((line_of(m.start()), "%s is Verified, but the text near it says it is not proved" % m.group(1)))
    if book_chapter:
        shown = set(re.findall(r"\\pedestalstmt\{(" + NAME + r")\}", text))
        exempt = set(re.findall(r"%\s*no-pedestalstmt:\s*(" + NAME + r")", raw))
        for m in BARE.finditer(text):
            n = m.group(1)
            if n in byname and n not in shown and n not in exempt:
                issues.append((line_of(m.start()), "%s is named but its statement is not shown "
                               "(add \\pedestalstmt{%s} or a '%% no-pedestalstmt: %s -- reason' line)" % (n, n, n)))
                shown.add(n)  # one report per name and file
    return sorted(set(issues))


PROGRAM_PATH = re.compile(r"(?<![\w/.-])program/[\w./-]*\w")


def missing_program_paths(path):
    """The paths program/... in a page that name no file or folder of this repository (check 7)."""
    text = strip_comments(open(path, encoding="utf-8", errors="replace").read(), path)
    return [(text.count("\n", 0, m.start()) + 1, m.group(0) + " does not exist")
            for m in PROGRAM_PATH.finditer(text) if not os.path.exists(os.path.join(REPO_DIR, m.group(0)))]


def hand_written_pages():
    """The files of check 7. docs/ of the site holds renderings of documents and the list of removed files."""
    site = os.path.join(WS, "obeliskproofassistant.github.io")
    return ([f for f in site_files("obeliskproofassistant.github.io") if not f.startswith(os.path.join(site, "docs", ""))]
            + [f for f in (os.path.join(site, n) for n in ("llms.txt", "llms-full.txt")) if os.path.isfile(f)])


def _match(s, i, step):
    """Index of the bracket matching the one at s[i]; step +1 scans right from '[', -1 left from ']'."""
    depth = 0
    while 0 <= i < len(s):
        if s[i] == "[":
            depth += step
        elif s[i] == "]":
            depth -= step
        if depth == 0:
            return i
        i += step
    return None


def _top_items(body):
    """The top-level comma-separated items of a bracket list body."""
    items, depth, start = [], 0, 0
    for i, c in enumerate(body):
        if c in "[(\u27e6":
            depth += 1
        elif c in "])\u27e7":
            depth -= 1
        elif c == "," and depth == 0:
            items.append(body[start:i])
            start = i + 1
    items.append(body[start:])
    return [x for x in items if x]


LETTER_AT_FM = re.compile(r"^\[[^\[\]@]+@Fm\]$")


def plain_slot_letters(ast):
    """Slots of the sequents in a pedestal_ast_unicode string that hold a letter stored @Fm (check 5)."""
    bad = []
    for m in re.finditer("\u22a2", ast):
        k = m.start()
        if k + 1 < len(ast) and ast[k + 1] == "[":
            j = _match(ast, k + 1, 1)
            if j is not None and LETTER_AT_FM.match(ast[k + 1:j + 1]):
                bad.append(ast[k + 1:j + 1])
        if k > 0 and ast[k - 1] == "]":
            j = _match(ast, k - 1, -1)
            if j is not None:
                bad += [x for x in _top_items(ast[j + 1:k - 1]) if LETTER_AT_FM.match(x)]
    return bad


def check_report_slots(es):
    issues = []
    for e in es:
        for slot in plain_slot_letters(e.get("pedestal_ast_unicode") or ""):
            issues.append("%s (%s): sequent slot %s is stored @Fm, not @Fm.Expression"
                          % (e.get("num"), e.get("name"), slot))
    return sorted(set(issues))


def main():
    quiet = "--quiet" in sys.argv
    # Names/statuses alone cannot detect an old formula with the same identifier.
    try:
        check_reports(Path(REPO_DIR), Path(DB).parent, certified=False)   # the certificate is that of the last full run (PROJECT.dev.md)
    except (OSError, ValueError) as exc:
        print("Report freshness: %s; run the pedestal gate and SML exporter." % exc)
        return 1
    d = json.load(open(DB, encoding="utf-8"))
    es = d["entries"] if isinstance(d, dict) and "entries" in d else d
    byname = {e["name"]: e for e in es}
    known = code_identifiers()
    published = published_names()
    groups = [
        ("foundations (book)", book_files()),
        ("obeliskproofassistant.github.io (hand-written pages)", site_files("obeliskproofassistant.github.io")),
        ("georgydunaev.github.io", site_files("georgydunaev.github.io")),
        ("set_theory_prover docs", stp_docs()),
    ]
    slots = check_report_slots(es)
    total = len(slots)
    print("%-55s %4d entries, %3d issues" % ("generated report (sequent slots, D1)", len(es), total))
    if not quiet:
        for msg in slots:
            print("  " + msg)
    lost = [(f, i) for f in hand_written_pages() for i in missing_program_paths(f)]
    total += len(lost)
    print("%-55s %3d issues" % ("paths program/... on hand-written pages", len(lost)))
    if not quiet:
        for f, (ln, msg) in lost:
            print("  %s:%d: %s" % (os.path.relpath(f, WS), ln, msg))
    for label, files in groups:
        book = label.startswith("foundations")
        public = not label.startswith("set_theory_prover")
        found = [(f, check_file(f, byname, known,
                                book and not f.endswith("001_foundations.tex"), published if public else None)) for f in files]
        found = [(f, i) for f, i in found if i]
        n = sum(len(i) for _, i in found)
        total += n
        print("%-55s %4d files, %3d issues" % (label, len(files), n))
        if not quiet:
            for f, iss in found:
                for ln, msg in iss:
                    print("  %s:%d: %s" % (os.path.relpath(f, WS), ln, msg))
    return 1 if total else 0


if __name__ == "__main__":
    sys.exit(main())
