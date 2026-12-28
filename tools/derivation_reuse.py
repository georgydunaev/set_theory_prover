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

    names, steps = [], {}
    count = {"context": 0, "formula": 0, "term": 0}

    def text(t):     # a string is its own characters, a number k the k-th name, as the page shows it
        return "".join(p if isinstance(p, str) else names[abs(p) - 1] for p in ([t] if isinstance(t, str) else t))

    for line in data["lines"]:
        if "sequent" not in line:
            sort = next(iter(line))
            count[sort] += 1
            names.append({"context": "Γ", "formula": "§", "term": "¶"}[sort] + str(count[sort]))
            continue
        premises = line.get("premises", [])
        local = [p for p in premises if isinstance(p, int)]
        theory, context, formula = map(text, line["sequent"])
        steps[len(steps) + 1] = (line.get("rule") or line["alias"], local, len(premises) - len(local),
                                 f"({theory},{context}⊢{formula})")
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
