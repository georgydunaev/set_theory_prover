#!/usr/bin/env python3
"""Every path in backquotes in a .md or .txt document names a file that exists (#8516), and so does every relative link
of a .md document, read from the folder of the document as a browser reads it (GitHub #126).

Looked at: a path with a folder and a known extension, in the hand-written documents of this
repository, the book and the site. It may be relative to the document, to one of the three
repositories, to the workspace, or to program/ or docs/ here. Not looked at: histories (CHANGELOG,
REMOVED_*), and the lines of docs/decided/, which name what a decision removed.

A path in a folder of NEIGHBOURS that this machine does not have cannot be looked at: it is listed
and counted, and is no failure.

Usage:  python3 tools/check_document_paths.py     exit 1 if a path does not exist
"""
import os
import re
import subprocess
import sys
from urllib.parse import unquote

from workspace_paths import REPO_DIR, sibling, workspace_dir

EXTENSIONS = "ML|md|txt|py|sh|tex|html|json|obt|mktd1|mktd3|v|thy|lean|css|js|tsv|pdf"
PATH = re.compile(r"`((?:[\w.\-]+/)+[\w.\-]+\.(?:" + EXTENSIONS + r"))(?::\d+(?:-\d+)?)?`")
LINK = re.compile(r"\]\(([^()\s#]+)(?:#[^()\s]*)?\)")
CODE = re.compile(r"`[^`]*`")
ADDRESS = re.compile(r"[a-z][a-z+.\-]*:|/")   # https:, mailto: and paths from the root of a server
SKIPPED = re.compile(r"(^|/)(REMOVED_|CHANGELOG)|^(archive|generated|docs/generated|docs/decided)/")
# Written by a build or a program, so absent in a fresh checkout; or not a path of ours.
NOT_IN_GIT = {"build/PEDESTAL_PASS.json", "generated/PEDESTAL_PASS.json"}
FOREIGN = {"antt/docs/kernel/theory.md", "../set.tex", "program/mktd1/library/order_secN.txt", "generated/latex/NAME.tex"}

# [WHY] Folders of the operator's workspace outside the three repositories. A cloud session has only the
# repositories, so a document that names a file there is not wrong. The names are written out: a missing folder
# that is not in this list is a mistake in the document.
NEIGHBOURS = {"georgydunaev.github.io", "mybot", "scripts", "testing", "thesis2027"}


def behind(repository):
    """How many commits of its remote main the clone lacks; None if that cannot be found out."""
    git = ["git", "-C", repository]
    try:
        subprocess.run([*git, "fetch", "-q", "origin", "main"], capture_output=True, check=True, timeout=60)
        return int(subprocess.run([*git, "rev-list", "--count", "HEAD..FETCH_HEAD"], capture_output=True, text=True, check=True).stdout)
    except (subprocess.SubprocessError, ValueError):
        return None


def main():
    repositories = [REPO_DIR, sibling("foundations"), sibling("obeliskproofassistant.github.io")]
    # [WHY] The site run works in the clones of <workspace>/testing/, which has no mybot or scripts beside them.
    bases = repositories + [workspace_dir(), os.path.dirname(workspace_dir()), os.path.join(REPO_DIR, "program"), os.path.join(REPO_DIR, "docs")]
    # [WHY] testing/ is there during a site run, but on a new machine the files in it are not written yet.
    absent = {"testing"} | {n for n in NEIGHBOURS
              if not any(os.path.isdir(os.path.join(b, n)) for b in (workspace_dir(), os.path.dirname(workspace_dir())))}
    wrong = unseen = documents = 0
    faulty = []    # the repositories with a wrong path
    for repository in repositories:
        before = wrong
        listed = subprocess.run(["git", "-C", repository, "ls-files", "*.md", "*.txt"],
                                capture_output=True, text=True, check=True).stdout.splitlines()
        for name in listed:
            document = os.path.join(repository, name)
            if SKIPPED.search(name) or os.path.islink(document) or not os.path.isfile(document):
                continue
            documents += 1
            with open(document, encoding="utf-8") as f:
                fenced = False
                for number, line in enumerate(f, 1):
                    fenced ^= line.lstrip().startswith("```")
                    if name.endswith(".md") and not fenced:
                        for link in LINK.findall(CODE.sub("`", line)):
                            if not ADDRESS.match(link) and not os.path.exists(os.path.join(os.path.dirname(document), unquote(link))):
                                wrong += 1
                                print(f"{os.path.basename(repository)}/{name}:{number}: a link to no file {link}")
                    for path in PATH.findall(line):
                        if path in NOT_IN_GIT | FOREIGN:
                            continue
                        if not any(os.path.exists(os.path.join(b, path)) for b in [os.path.dirname(document)] + bases):
                            place = f"{os.path.basename(repository)}/{name}:{number}"
                            if path.split("/")[0] in absent:
                                unseen += 1
                                print(f"{place}: not checked, its folder is not on this machine or is written by runs: {path}")
                            else:
                                wrong += 1
                                print(f"{place}: no file {path}")
        if wrong > before:
            faulty.append(repository)
    # [WHY] An old clone beside this one fails with mistakes that are repaired long ago. In December 2026 dozens of pull
    # requests called such a failure known, and one of them (#535) overlooked a real one beside it.
    for repository in faulty:
        if count := behind(repository):
            print(f"{os.path.basename(repository)}: this clone lacks {count} commits of its remote main. Merge or pull them, then check again.")
    print(f"{documents} documents, {wrong} wrong paths and links, {unseen} not checked")
    return 1 if wrong else 0


if __name__ == "__main__":
    sys.exit(main())
