#!/usr/bin/env python3
"""Rank the reused intermediate results of a derivation (#8221).

The data of a derivation (obeliskproofassistant.github.io/MKTD1A/proofs/NAME.json, written by
program/mktd1/site/derivations.ML) has each distinct sequent once; a premise is the number of a step or the name of a
result. A step used at several premise positions is a candidate for a named lemma: naming it replaces each repeated
copy of its subtree in the proof term by a one-node citation. The saving is (uses - 1) * (tree size), where
the tree size counts a cited result as 1.

Usage: python3 tools/derivation_reuse.py NAME.json [--top N]
"""
import json
import sys
from functools import lru_cache


def parse(path):
    with open(path, encoding="utf-8") as f:
        data = json.load(f)

    def text(pieces):
        return "".join(p if isinstance(p, str) else f"§{p}" for p in pieces)     # a string is its own characters

    steps = {}
    for number, step in enumerate(data["steps"], 1):
        premises = step.get("premises", [])
        local = [p for p in premises if isinstance(p, int)]
        theory, context, formula = step["sequent"]
        sequent = "(%s,%s⊢%s)" % (text(theory), f"Γ{context}" if isinstance(context, int) else text(context),
                                  text(formula))
        steps[number] = (step.get("rule") or step["alias"], local, len(premises) - len(local), sequent)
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
