#!/usr/bin/env python3
"""Every path in backquotes in a .md or .txt document names a file that exists (#8516).

Looked at: a path with a folder and a known extension, in the hand-written documents of this
repository, the book and the site. It may be relative to the document, to one of the three
repositories, to the workspace, or to program/ or docs/ here. Not looked at: histories (CHANGELOG,
REMOVED_*), and the lines of docs/decided/, which name what a decision removed.

Usage:  python3 tools/check_document_paths.py     exit 1 if a path does not exist
"""
import os
import re
import subprocess
import sys

from workspace_paths import REPO_DIR, sibling, workspace_dir

EXTENSIONS = "ML|md|txt|py|sh|tex|html|json|obt|mktd1|mktd3|v|thy|lean|css|js|tsv|pdf"
PATH = re.compile(r"`((?:[\w.\-]+/)+[\w.\-]+\.(?:" + EXTENSIONS + r"))(?::\d+(?:-\d+)?)?`")
SKIPPED = re.compile(r"(^|/)(REMOVED_|CHANGELOG)|^(archive|generated|docs/generated|docs/decided)/")
# Written by a build or a program, so absent in a fresh checkout; or not a path of ours.
NOT_IN_GIT = {"build/PEDESTAL_PASS.json"}
FOREIGN = {"antt/docs/kernel/theory.md", "../set.tex", "program/mktd1/library/order_secN.txt"}


def main():
    repositories = [REPO_DIR, sibling("foundations"), sibling("obeliskproofassistant.github.io")]
    # [WHY] The site run works in the clones of <workspace>/testing/, which has no mybot or scripts beside them.
    bases = repositories + [workspace_dir(), os.path.dirname(workspace_dir()), os.path.join(REPO_DIR, "program"), os.path.join(REPO_DIR, "docs")]
    wrong = documents = 0
    for repository in repositories:
        listed = subprocess.run(["git", "-C", repository, "ls-files", "*.md", "*.txt"],
                                capture_output=True, text=True, check=True).stdout.splitlines()
        for name in listed:
            document = os.path.join(repository, name)
            if SKIPPED.search(name) or os.path.islink(document) or not os.path.isfile(document):
                continue
            documents += 1
            with open(document, encoding="utf-8") as f:
                for number, line in enumerate(f, 1):
                    for path in PATH.findall(line):
                        if path in NOT_IN_GIT | FOREIGN:
                            continue
                        if not any(os.path.exists(os.path.join(b, path)) for b in [os.path.dirname(document)] + bases):
                            wrong += 1
                            print(f"{os.path.basename(repository)}/{name}:{number}: no file {path}")
    print(f"{documents} documents, {wrong} wrong paths")
    return 1 if wrong else 0


if __name__ == "__main__":
    sys.exit(main())
