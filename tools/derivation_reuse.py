#!/usr/bin/env python3
"""Rank the reused intermediate results of a derivation page (#8221).

A derivation page (obeliskproofassistant.github.io/MKTD1A/proofs/*_derivation.html)
prints each distinct sequent once and refers to earlier steps by number. A step used at several
premise positions is a candidate for a named lemma: naming it replaces each repeated copy of its
subtree in the proof term by a one-node citation. The saving is (uses - 1) * (tree size), where
the tree size counts a cited result as 1.

Usage: python3 tools/derivation_reuse.py PAGE.html [--top N]
"""
import html
import re
import sys
from functools import lru_cache

STEP = re.compile(r'<div class="step" id="step-(\d+)"><span [^>]*>\d+ </span><a [^>]*>([A-Za-z_0-9]+)</a>(.*?) : <code>(.*?)</code></div>', re.S)
LOCAL_REF = re.compile(r'href="#step-(\d+)"')
FOREIGN_REF = re.compile(r'href="[^"#]+_derivation\.html#')


def parse(path):
    text = open(path, encoding="utf-8").read()
    steps = {}
    for m in STEP.finditer(text):
        num, rule, refs, seq = int(m.group(1)), m.group(2), m.group(3), m.group(4)
        local = [int(r) for r in LOCAL_REF.findall(refs)]
        foreign = len(FOREIGN_REF.findall(refs))
        sequent = html.unescape(re.sub(r"<[^>]+>", "", seq))
        steps[num] = (rule, local, foreign, sequent)
    return steps


def rank(steps):
    uses = {n: 0 for n in steps}
    for _, local, _, _ in steps.values():
        for r in local:
            uses[r] = uses.get(r, 0) + 1

    sys.setrecursionlimit(100000)

    @lru_cache(maxsize=None)
    def size(n):
        _, local, foreign, _ = steps[n]
        return 1 + foreign + sum(size(r) for r in local if r in steps)

    rows = [((uses[n] - 1) * size(n), n, uses[n], size(n)) for n in steps if uses.get(n, 0) > 1]
    rows.sort(reverse=True)
    return rows, size


def main():
    args = sys.argv[1:]
    if not args:
        print(__doc__)
        return 2
    top = 15
    if "--top" in args:
        top = int(args[args.index("--top") + 1])
    steps = parse(args[0])
    rows, size = rank(steps)
    root = max(steps)
    print("%s: %d steps, proof tree %d nodes (citations count 1)" % (args[0], len(steps), size(root)))
    for saving, n, u, s in rows[:top]:
        rule, _, _, sequent = steps[n]
        print("  step %-6d used %4d x, subtree %9d, saves %10d  %s  %s" % (n, u, s, saving, rule, sequent[:110]))
    return 0


if __name__ == "__main__":
    sys.exit(main())
