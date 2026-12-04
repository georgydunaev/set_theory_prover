#!/usr/bin/env python3
"""Generate docs/EVIDENCE_REGISTER.txt: for every kernel rule, the evidence that it is checked
correctly (GitLab #8125, goal 2 of GOALS.txt).

Rows are taken from the kernels themselves, so a new rule gets a row without editing this file:
  MKTD1: every constructor of Thm.rule_extension (program/newchecker/07_theorems.ML);
  MKTD2: every constructor of the Term datatype (program/dependent_syntax.ML).
Four kinds of evidence (issue #8125):
  1 Lean   - a rule of the hand-written Lean 4 model (formal/lean/) with a soundness proof about
             the model; the gap between model and SML code is stated in formal/lean/README.md;
  2 Recheck - an independent checker re-checks the same proofs (slice aj: ODL checker);
  3 Self   - a statement about the rule proved inside Obelisk;
  4 Tests  - gate slices (tests/sml_slices/) that name the rule, found by search; and the
             library files whose checked proofs call it (MKTD1: program/types/*.ML, checked by
             verify_kernels.sh --full; MKTD2: verified_theorems.ML, checked at load, step 3).
Kinds 1-3 are listed by hand in the tables below; kind 4 is computed. A rule without evidence of
a kind says "none yet". The tables may name only existing rules (checked).

Usage (from set_theory_prover/):
  python3 tools/evidence_register.py          # write the report
  python3 tools/evidence_register.py --check  # fail if the report is stale or a table is wrong
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
THEOREMS = ROOT / "program" / "newchecker" / "07_theorems.ML"
SYNTAX = ROOT / "program" / "dependent_syntax.ML"
SLICES = ROOT / "tests" / "sml_slices"
LIB1 = ROOT / "program" / "types"
LIB2 = [ROOT / "program" / "verified_theorems.ML"]
OUT = ROOT / "docs" / "EVIDENCE_REGISTER.txt"

LEAN1 = "formal/lean/ObeliskModels/MKTD1/"
LEAN2 = "formal/lean/ObeliskModels/MKTD2/"

# Kind 1, MKTD1: kernel rule -> rule of the Lean model (Sequent.lean `Derives`, MK.lean `MKAx`).
LEAN_MKTD1 = {
    "Ident": "Sequent.lean Derives.ident", "InCtx": "Sequent.lean Derives.ident",
    "Weak": "Sequent.lean Derives.weak", "Weakening": "Sequent.lean Derives.weak",
    "Cut": "Sequent.lean Derives.cut",
    "ImplL": "Sequent.lean Derives.impL", "ImplR": "Sequent.lean Derives.impR",
    "AndR": "Sequent.lean Derives.andR", "And1L": "Sequent.lean Derives.andL",
    "And2L": "Sequent.lean Derives.andL",
    "Or1R": "Sequent.lean Derives.or", "Or2R": "Sequent.lean Derives.or",
    "OrL": "Sequent.lean Derives.orL",
    "NegL": "Sequent.lean Derives.negL", "NegR": "Sequent.lean Derives.negR",
    "ForaL": "Sequent.lean Derives.allL", "ForaR": "Sequent.lean Derives.allR",
    "ExisL": "Sequent.lean Derives.exL", "ExisR": "Sequent.lean Derives.exR",
    "A12": "Sequent.lean Derives.em",
    "Omnis": "Sequent.lean Derives.omnis", "Credo": "Sequent.lean Derives.credo",
    "ComprAx": "MK.lean MKAx.compr (object-level bodies only)",
    "LeftInSoundAx": "Sequent.lean Derives.eqSubst", "RightInSoundAx": "Sequent.lean Derives.eqSubst",
}
LEAN_MKTD1_RESULT = "soundness, consistent (Sequent.lean); mk_soundness, mk_consistent (MK.lean)"

# Kind 1, MKTD2: Term constructor -> constructor of the Lean model (Syntax.lean `Tm`).
LEAN_MKTD2 = {
    "Universe": "srt", "TProp": "srt", "TSet": "setT", "TClass": "classT", "TNat": "nat",
    "Var": "var", "Const": "const", "NatLit": "lit", "Succ": "succ", "Pi": "pi",
    "Sigma": "sigma", "Id": "id", "Lam": "lam", "App": "app", "Pair": "pair", "Fst": "fst",
    "Snd": "snd", "Refl": "refl", "Transport": "transp", "NatRec": "natrec", "Let": "letE",
}
LEAN_MKTD2_RESULT = "step?_sound, conv?_sound, infer_sound, check_sound (Check.lean)"

# Kind 2: rules whose proofs are re-checked by an independent checker.
RECHECK = {
    ("MKTD1", "A1"): "slice aj: the ODL K/S/MP checker re-checks the same finite proof trees",
    ("MKTD1", "A2"): "slice aj: the ODL K/S/MP checker re-checks the same finite proof trees",
    ("MKTD1", "MP"): "slice aj: the ODL K/S/MP checker re-checks the same finite proof trees",
}

# Kind 3: statements about the rule proved inside Obelisk.
SELF = {
    ("MKTD2", "Transport"): "ax_eq_subst, ax_eq_sym, ax_eq_trans are closed terms built with it "
                            "(VerifiedTheorems.derivedEqualityProofs, slice ae)",
}


def strip_sml_comments(src):
    """Remove (nested) SML comments, keeping string literals."""
    out, i, depth, n = [], 0, 0, len(src)
    while i < n:
        if src.startswith("(*", i):
            depth += 1
            i += 2
        elif depth and src.startswith("*)", i):
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif src[i] == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            out.append(src[i:j + 1])
            i = j + 1
        else:
            out.append(src[i])
            i += 1
    return "".join(out)


def call_patterns(name):
    """A call of a rule or constructor: the name (optionally Thm.) followed by an argument."""
    return [r"(?<![\w.])(?:Thm\.)?%s(?:\s+[\w(\"\[]|\s*\()" % re.escape(name), r"\bP%s_prf\b" % re.escape(name)]


def mktd1_rules():
    src = THEOREMS.read_text(encoding="utf-8")
    start = src.index("fun rule_extension")
    end = src.index("fun extensions_used", start)
    rows = []
    for m in re.finditer(r"\|?\s*P(\w+)_prf\b[^=]*=>\s*([^\n]*)", src[start:end]):
        name, rhs = m.group(1), m.group(2).strip()
        ext = re.search(r'SOME "([^"]+)"', rhs)
        if rhs.startswith("NONE"):
            where = "core"
        elif ext:
            where = "extension: " + ext.group(1)
        else:
            where = "core, or an unchecked postulate (decided per definition)"
        if name not in [r[0] for r in rows]:
            rows.append((name, where))
    return rows


def mktd2_constructors():
    src = strip_sml_comments(SYNTAX.read_text(encoding="utf-8"))
    start = src.index("datatype Term")
    end = src.index("and Decl", start) if "and Decl" in src[start:] else src.index("datatype Decl", start)
    names = re.findall(r"(?:^|\|)\s*([A-Z][A-Za-z]*)\b", src[start + len("datatype Term ="):end], re.M)
    out = []
    for n in names:
        if n not in out:
            out.append(n)
    return out


def slice_texts():
    return {p.stem: strip_sml_comments(p.read_text(encoding="utf-8", errors="replace"))
            for p in sorted(SLICES.glob("slice_*.ML"))}


def library_texts(paths):
    return {p.name: strip_sml_comments(p.read_text(encoding="utf-8", errors="replace")) for p in paths}


def files_naming(patterns, texts):
    return [n for n, t in texts.items() if any(re.search(p, t) for p in patterns)]


def slices_naming(patterns, texts):
    hits = []
    for stem, text in texts.items():
        if any(re.search(p, text) for p in patterns):
            hits.append(stem.split("_")[1])
    return hits


def render():
    texts = slice_texts()
    lib1 = library_texts(sorted(LIB1.glob("*.ML")))
    lib2 = library_texts(LIB2)
    m1 = mktd1_rules()
    m2 = mktd2_constructors()
    known1 = {n for n, _ in m1}
    known2 = set(m2)
    errors = []
    for n in LEAN_MKTD1:
        if n not in known1:
            errors.append("LEAN_MKTD1 names no MKTD1 rule: " + n)
    for n in LEAN_MKTD2:
        if n not in known2:
            errors.append("LEAN_MKTD2 names no MKTD2 constructor: " + n)
    for (sys_, n) in list(RECHECK) + list(SELF):
        if n not in (known1 if sys_ == "MKTD1" else known2):
            errors.append("RECHECK/SELF names no %s rule: %s" % (sys_, n))

    lines = [
        "GENERATED FILE - do not edit by hand.",
        "Generator: tools/evidence_register.py (GitLab #8125). Regenerate: python3 tools/evidence_register.py",
        "",
        "EVIDENCE THAT THE KERNELS CHECK CORRECTLY",
        "",
        "Absolute correctness cannot be shown; this register lists independent pieces of evidence, each",
        "with its limits. Kinds: Lean = a rule of the hand-written Lean 4 model (formal/lean/), whose",
        "soundness is proved about the model, not about the SML code (gaps: formal/lean/README.md);",
        "Recheck = an independent checker re-checks the same proofs; Self = a statement about the rule",
        "proved in Obelisk; Tests = gate slices (tests/sml_slices/slice_<x>.ML, tools/verify_kernels.sh)",
        "that name the rule, found by search (naming a rule is not the same as testing every case).",
        "By Goedel's second theorem no evidence of kind Self can include the consistency of Obelisk.",
        "",
        "MKTD1 Lean results: " + LEAN_MKTD1_RESULT + ".",
        "MKTD2 Lean results: " + LEAN_MKTD2_RESULT + ".",
        "",
    ]

    def block(title, rows):
        lines.append(title)
        lines.append("=" * len(title))
        counts = {"Lean": 0, "Recheck": 0, "Self": 0, "Tests": 0}
        nlib = 0
        for name, where, lean, rec, slf, tests, lib in rows:
            lines.append("%s  [%s]" % (name, where))
            lines.append("  Lean:    " + (lean or "none yet"))
            lines.append("  Recheck: " + (rec or "none yet"))
            lines.append("  Self:    " + (slf or "none yet"))
            lines.append("  Tests:   " + ("slices " + ", ".join(tests) if tests else "none yet"))
            lines.append("  Library: " + (", ".join(lib) if lib else "none"))
            nlib += 1 if lib else 0
            for k, v in (("Lean", lean), ("Recheck", rec), ("Self", slf), ("Tests", tests)):
                counts[k] += 1 if v else 0
        lines.append("")
        lines.append("Rows: %d; with Lean %d, Recheck %d, Self %d, Tests %d, Library %d." % (
            len(rows), counts["Lean"], counts["Recheck"], counts["Self"], counts["Tests"], nlib))
        lines.append("")

    rows1 = []
    for name, where in m1:
        pats = call_patterns(name)
        lean = LEAN1 + LEAN_MKTD1[name] if name in LEAN_MKTD1 else ""
        rows1.append((name, where, lean, RECHECK.get(("MKTD1", name), ""),
                      SELF.get(("MKTD1", name), ""), slices_naming(pats, texts),
                      files_naming(pats[:1], lib1)))
    block("MKTD1 kernel rules (Thm.rule_extension)", rows1)

    rows2 = []
    for name in m2:
        pats = [r"\b%s\b(?!\s*\.)" % name] if name in ("TProp", "TSet", "TClass", "TNat") \
            else call_patterns(name)[:1]
        lean = LEAN2 + "Syntax.lean Tm." + LEAN_MKTD2[name] if name in LEAN_MKTD2 else ""
        rows2.append((name, "term former", lean, RECHECK.get(("MKTD2", name), ""),
                      SELF.get(("MKTD2", name), ""), slices_naming(pats, texts),
                      files_naming(pats, lib2)))
    block("MKTD2 term formers and their typing rules (DependentSyntax.Term)", rows2)
    return "\n".join(lines) + "\n", errors


def main(argv):
    text, errors = render()
    if errors:
        print("\n".join(errors))
        return 1
    if "--check" in argv:
        if not OUT.exists() or OUT.read_text(encoding="utf-8") != text:
            print("docs/EVIDENCE_REGISTER.txt is stale; run python3 tools/evidence_register.py")
            return 1
        print("OK: evidence register up to date")
        return 0
    OUT.write_text(text, encoding="utf-8")
    print("Wrote " + str(OUT.relative_to(ROOT)))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
