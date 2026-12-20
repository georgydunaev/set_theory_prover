#!/usr/bin/env python3
"""Write examples/common_THEORY.mktd3: the definitions that the example files share, one file per theory.

  python3 tools/generate_common_nbg.py           # write the files
  python3 tools/generate_common_nbg.py --check   # exit 1 if a file differs from what would be written

[WHY] A .mktd3 file uses only files of its own theory, so a definition wanted in
several theories is written here once and generated for each. To change a definition or to add a
theory, change this script and run it; never edit the generated files.
"""
import os
import sys

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

# The theories, by the name an example file writes after `theory`.
THEORIES = ("NBG_Predicative", "MKTD3")

TEXT = r"""(* GENERATED FILE - DO NOT EDIT BY HAND: changes here are overwritten.
   Generator: tools/generate_common_nbg.py (change it, then run it; it writes this file for every theory).

   Classes shared by the example files of the theory @THEORY@:  use "common_@THEORY@.mktd3"; *)

theory @THEORY@;

(* The Russell class: the sets that are not elements of themselves. *)
class Russell = { x | x in x -> Bot };

class Nothing = { x | Bot };
class AllSets = { x | Top };

class Inter(A, B) = { x | x in A /\ x in B };
class Union(A, B) = { x | x in A \/ x in B };
class Diff(A, B) = { x | x in A /\ (x in B -> Bot) };

class Single(a) = { x | x = a };
class Couple(a, b) = { x | x = a \/ x = b };

(* T if x is in A, and U if not *)
class if_dep(x, A, T, U) = { z | (x in A /\ z in T) \/ ((x in A -> Bot) /\ z in U) };
"""


def main():
    stale = []
    for theory in THEORIES:
        path = os.path.join(REPO, "examples", f"common_{theory}.mktd3")
        text = TEXT.replace("@THEORY@", theory)
        if "--check" in sys.argv[1:]:
            current = open(path, encoding="ascii").read() if os.path.isfile(path) else None
            if current != text:
                stale.append(path)
        else:
            with open(path, "w", encoding="ascii") as f:
                f.write(text)
            print(f"wrote {path}")
    for path in stale:
        print(f"{path}: differs from its generator; run python3 tools/generate_common_nbg.py")
    return 1 if stale else 0


if __name__ == "__main__":
    sys.exit(main())
