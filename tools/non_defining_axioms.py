#!/usr/bin/env python3
"""The lists of the axioms that define no symbol: docs/reference/non_defining_axioms/SYSTEM.txt, one file per system.

    python3 tools/non_defining_axioms.py           # write the files
    python3 tools/non_defining_axioms.py --check   # exit 1 when a file is not current

They are written from docs/reference/defining_axioms.txt, where such an axiom has the line "AXIOM: none | what it states". Every other axiom
of these systems is linked from the symbol that it defines (decision systems/defining-axioms). A new axiom cannot be forgotten: the
render of the outline stops when it finds no symbol for it. tests/test_defining_axioms.py runs the check.
"""
import re
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]
SOURCE = "docs/reference/defining_axioms.txt"
FOLDER = "docs/reference/non_defining_axioms"


def lists(text):
    """system -> [(axiom, what it states)], from the text of SOURCE."""
    parts = re.split(r"^@ (\w+)$", text, flags=re.M)[1:]
    found = {}
    for system, part in zip(parts[::2], parts[1::2]):
        rows = found[system] = []
        for line in part.splitlines():
            m = re.fullmatch(r"([^#:]+):\s*none\b\s*(?:\|\s*(.*))?", line)
            if m:
                name, said = m[1].split(), m[2]
                if len(name) != 1 or name[0].endswith("*") or not said:
                    raise SystemExit(f"{SOURCE}: {system}: an axiom that defines no symbol has a line of its own, AXIOM: none | what it states: {line}")
                rows.append((name[0], said))
    return found


def files():
    """path -> text"""
    out = {}
    for system, rows in lists((REPO / SOURCE).read_text(encoding="utf-8")).items():
        head = (f"# {system}: the axioms that define no symbol ({len(rows)})\n"
                f"# Written by tools/non_defining_axioms.py from {SOURCE}; change that file, not this one.\n"
                "# Every other axiom is linked from the symbol that it defines, in the outline.\n\n")
        body = "".join(f"{name}\n    {said}\n" for name, said in rows) or "None: every axiom defines a symbol.\n"
        out[REPO / FOLDER / f"{system}.txt"] = head + body
    return out


def main():
    wanted, folder = files(), REPO / FOLDER
    there = set(folder.glob("*.txt"))
    stale = sorted([p for p, text in wanted.items() if p not in there or p.read_text(encoding="utf-8") != text] + list(there - set(wanted)))
    if "--check" in sys.argv[1:]:
        for path in stale:
            print(f"not current: {path.relative_to(REPO)}; run python3 tools/non_defining_axioms.py")
        return 1 if stale else 0
    folder.mkdir(parents=True, exist_ok=True)
    for path in stale:
        if path in wanted:
            path.write_text(wanted[path], encoding="utf-8")
        else:
            path.unlink()
    print(f"{len(wanted)} lists, {len(stale)} changed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
