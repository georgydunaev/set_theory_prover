"""Every Type block of a theory file has the sections Formation, Introduction, Elimination, Computation and Uniqueness, each once
and in this order. A section without a rule has a comment that says why there is none (operator, 2026-12-27)."""
import re
import unittest
from pathlib import Path

REPOSITORY = Path(__file__).resolve().parents[1]
SECTIONS = ["Formation", "Introduction", "Elimination", "Computation", "Uniqueness"]
WORD = re.compile(r"\b(%s)\b" % "|".join(SECTIONS))


def blocks(text):
    """(name, text) of each Type block; a comment keeps its place and hides its words."""
    code = re.sub(r"#[^\n]*", lambda m: "#" * len(m[0]), text)
    for m in re.finditer(r"(?m)^[ \t]*Type\s+(\S+)", code):
        end = re.search(r"\bEnd\b", code[m.end():])
        yield m[1], code[m.end():m.end() + end.start()], text[m.end():m.end() + end.start()]


def problems(text):
    found = []
    for name, code, _ in blocks(text):
        places = list(WORD.finditer(code))
        if [p[1] for p in places] != SECTIONS:
            found.append(f"{name}: the sections are {' '.join(p[1] for p in places)}")
            continue
        for p, following in zip(places, [*places[1:], None]):
            body = code[p.end():following.start() if following else len(code)]
            if not body.replace("#", "").strip() and body.count("#") < 20:
                found.append(f"{name}: {p[1]} has neither a rule nor a reason")
    return found


class TypeSections(unittest.TestCase):
    def test_finds_problems(self):
        good = "Type A\n  Formation A : type ;\n" + "".join(f"  {s}\n    # No rule: the reason is written here.\n" for s in SECTIONS[1:]) + "End ;\n"
        self.assertEqual(problems(good), [])
        self.assertEqual(len(problems(good.replace("  Computation\n", ""))), 1)
        self.assertEqual(len(problems(good.replace("Introduction", "X").replace("Elimination", "Introduction").replace("X", "Elimination"))), 1)
        self.assertEqual(len(problems(good.replace("# No rule: the reason is written here.\nEnd", "\nEnd"))), 1)

    def test_theory_files(self):
        bad = [f"{path.relative_to(REPOSITORY)}: {p}" for folder in ("program", "examples")
               for path in sorted((REPOSITORY / folder).rglob("*.obt")) if not path.is_symlink()
               for p in problems(path.read_text(encoding="utf-8"))]
        self.assertEqual(bad, [], "\n" + "\n".join(bad))


if __name__ == "__main__":
    unittest.main()
