#!/usr/bin/env python3
"""Generate docs/generated/EVIDENCE_REGISTER.txt: for every pedestal rule, the evidence that it is checked
correctly (GitLab #8125, goal 2 of GOALS.txt).

Rows are taken from the pedestals themselves, so a new rule gets a row without editing this file:
  MKTD1A: every constructor of Thm.rule_principle (program/mktd1/pedestal/07_theorems.ML), and the rows of axiom_table.ML there;
  MKTD3: every constructor of the Term datatype (program/mktd3/pedestal/dependent_syntax.ML).
Kinds of evidence (issue #8125):
  1 Lean   - a rule of the hand-written Lean 4 model (formal/lean/) with a soundness proof about
             the model; the gap between model and SML code is stated in formal/lean/README.md;
  2 Recheck - an independent checker re-checks the same proofs (slice aj: ODL checker; BASE: Rocq);
  3 Self   - a statement about the rule proved inside Obelisk;
  4 Tests  - test slices (tests/sml_slices/) that name the rule, found by search; and the
             library files whose checked proofs call it (MKTD1A: program/mktd1/library/*.ML, checked by
             verify_pedestals.sh --full; MKTD3: verified_theorems.ML, checked at load, step 3).
Kinds 1-3 are listed by hand in the tables below; kind 4 is computed. A rule without evidence of
a kind says "none yet". The tables may name only existing rules (checked).

Usage (from set_theory_prover/):
  python3 tools/evidence_register.py          # write the report
  python3 tools/evidence_register.py --check  # fail if the report is stale or a table is wrong
"""
import re
import sys
from pathlib import Path
if __package__:
    from .sml_escapes import tokens
else:
    from sml_escapes import tokens

ROOT = Path(__file__).resolve().parents[1]
THEOREMS = ROOT / "program" / "mktd1" / "pedestal" / "07_theorems.ML"
AXIOM_TABLE = ROOT / "program" / "mktd1" / "pedestal" / "axiom_table.ML"
SYNTAX = ROOT / "program" / "mktd3/pedestal/dependent_syntax.ML"
SLICES = ROOT / "tests" / "sml_slices"
LIB1 = ROOT / "program" / "mktd1" / "library"
LIB2 = sorted((ROOT / "program" / "mktd3" / "library").glob("*.ML"))
NBGT_PEDESTAL = ROOT / "program" / "nbgt" / "nbgt_pedestal.ML"
BASE_PEDESTAL = ROOT / "program" / "base" / "base_pedestal.ML"
PAPERS = ROOT / "docs" / "reference"
# [WHY] #8410: a rule is located in the papers only where a naming macro writes it, so that short
# names (MKTD3 "In", "Pi") are not found in ordinary words.
NAMING = r"\\(?:code|mathsf|proofctor|termctor|rulename|textsc|texttt|textsf|mathrm)\{"
SECTION = re.compile(r"\\(?:section|subsection)\*?\{((?:[^{}]|\{[^{}]*\})*)\}")
SOUNDNESS_TITLE = re.compile(r"sound|valid", re.I)
OUT = ROOT / "docs" / "generated" / "EVIDENCE_REGISTER.txt"

LEAN1 = "formal/lean/ObeliskModels/MKTD1A/"
LEAN2 = "formal/lean/ObeliskModels/MKTD3/"

# Kind 1, MKTD1A: pedestal rule -> rule of the Lean model (Sequent.lean `Derives`, MK.lean `MKAx`).
LEAN_MKTD1A = {
    "Ident": "Sequent.lean Derives.ident", "InCtx": "Sequent.lean Derives.ident",
    "Weak": "Sequent.lean Derives.weak", "Weakening": "Sequent.lean Derives.weak",
    "Cut": "Sequent.lean Derives.cut",
    "ImplL": "Sequent.lean Derives.impL", "ImplR": "Sequent.lean Derives.impR",
    "ConjR": "Sequent.lean Derives.andR (two members only)", "ConjL": "Sequent.lean Derives.andL (two members only)",
    "DisjR": "Sequent.lean Derives.or (two members only)", "DisjL": "Sequent.lean Derives.orL (two members only)",
    "NegL": "Sequent.lean Derives.negL", "NegR": "Sequent.lean Derives.negR",
    "ForaL": "Sequent.lean Derives.allL", "ForaR": "Sequent.lean Derives.allR",
    "ExisL": "Sequent.lean Derives.exL", "ExisR": "Sequent.lean Derives.exR",
    "A12": "Sequent.lean Derives.em",
    "Omnis": "Sequent.lean Derives.omnis", "Credo": "Sequent.lean Derives.credo",
    "ComprElimAx": "MK.lean MKAx.compr (object-level bodies only)",
    "ComprIntroAx": "MK.lean MKAx.compr (object-level bodies only)",
    "EqElemAx": "Sequent.lean Derives.eqSubst",
}
LEAN_MKTD1A_RESULT = "soundness, consistent (Sequent.lean); mk_soundness, mk_consistent (MK.lean)"

# Kind 1, MKTD3: Term constructor -> constructor of the Lean model (Syntax.lean `Tm`).
LEAN_MKTD3 = {
    "Universe": "srt", "TProp": "srt", "TSet": "setT", "TClass": "classT", "TNat": "nat",
    "Var": "var", "Const": "const", "NatLit": "lit", "Succ": "succ", "Pi": "pi",
    "Sigma": "sigma", "Id": "id", "Lam": "lam", "App": "app", "Pair": "pair", "Fst": "fst",
    "Snd": "snd", "Refl": "refl", "Transport": "transp", "NatRec": "natrec", "Let": "letE",
}
LEAN_MKTD3_RESULT = "step?_sound, conv?_sound, infer_sound, check_sound (Check.lean)"

# Kind 2: rules whose proofs are re-checked by an independent checker.
RECHECK = {
    ("MKTD1A", "A1"): "slice aj: the ODL K/S/MP checker re-checks the same finite proof trees",
    ("MKTD1A", "A2"): "slice aj: the ODL K/S/MP checker re-checks the same finite proof trees",
    ("MKTD1A", "MP"): "slice aj: the ODL K/S/MP checker re-checks the same finite proof trees",
}

# BASE: Rocq checks all theorems again (program/base/base_rocq.ML.dev.md), and so does a checker written as a theory file
# (program/obt/checkers/base_checker.obt.dev.md). The axioms and rules that they rest on;
# global_choice is used by none of them.
RECHECK.update({("BASE", n): "tools/check_base_in_rocq.py: Rocq checks the proofs of all theorems of BASE that use it"
                             "; tools/check_base_in_obt.py: so does a program written as a theory file"
                for n in ("weakening frege double_negation instantiation quantified_implication refl leibniz "
                          "extensionality comprehension_elim comprehension_intro set_exists replacement union_set "
                          "regularity tarski mp gen").split()})
RECHECK.update({("BASE", n): "tools/check_base_in_rocq.py: there an instance is the application of a function, "
                             "not a declared rule; tools/check_base_in_obt.py: a program written as a theory file checks each use" for n in ("inst_term", "inst_meta")})

# MKTD3: a checker written as a theory file checks the whole library again (program/obt/checkers/mktd3_checker.obt.dev.md).
# The library uses every term former but the sort of sets.
RECHECK_MKTD3 = "tools/check_mktd3_in_obt.py: a program written as a theory file checks all uses in the library"

# MKTD1A: a checker written as a theory file checks the library again, all theorems but the three about codes of formulas
# (program/obt/checkers/mktd1a_checker.obt.dev.md). The rules that its proofs use; the checker has other rules, and the proofs are translated.
for n in ("MP A3 A4 A8 A9 A11 A12 A13 BinderDef ComprElimAx ComprIntroAx ConjL ConjR Cut DisjL DisjR EpsChoiceAx EpsClassAx EpsIndAx EqElemAx ExisL ExisR "
          "ForaL ForaR HeredityAx Ident IfDef IffBwd IffFwd IffIntro ImplR InCtx NegL NegR OmegaSetAx PairSetAx PedestalDef PowSetAx SigmaAx "
          "SizeLimElimAx SizeLimIntroAx TarskiAx Thm Weak ZetaAx").split():
    before = RECHECK.get(("MKTD1A", n))
    RECHECK["MKTD1A", n] = (before + "; " if before else "") + \
        "tools/check_mktd1a_in_obt.py: a program written as a theory file checks the translated proofs of the library"

# NBGT: a checker written as a theory file checks its theorems again (program/obt/checkers/nbgt_checker.obt.dev.md). The axioms and rules that
# their proofs use.
RECHECK.update({("NBGT", n): "tools/check_nbgt_in_obt.py: a program written as a theory file checks the proofs of all theorems of NBGT that use it"
                for n in ("weakening frege double_negation instantiation quantified_implication refl leibniz mp gen extensionality upair_members "
                          "intersection complement pairing regularity tarski universe_contains").split()})

# Kind 3: statements about the rule proved inside Obelisk.
SELF = {
    ("MKTD3", "Transport"): "pst_eq_subst, pst_eq_sym, pst_eq_trans are closed terms built with it "
                            "(VerifiedTheorems.derivedEqualityProofs, slice ae)",
}


def paper(system, kind):
    """(path, text after begin{document}, comments removed) of a reference paper, or None."""
    path = PAPERS / kind / ("%s_%s.tex" % ("mktd1" if system == "MKTD1A" else system.lower(), "rules" if kind == "rules" else "model"))
    if not path.exists():
        return None
    text = re.sub(r"(?<!\\)%.*", "", path.read_text(encoding="utf-8"))
    return path, text[text.find("\\begin{document}") + 1:]


def sections_naming(name, pap):
    if pap is None:
        return []
    text = pap[1]
    forms = sorted({name, name.replace("_", "\\_")}, key=len, reverse=True)
    pat = re.compile(NAMING + "(?:" + "|".join(re.escape(f) for f in forms) + r")\}")
    # a title \texorpdfstring{TeX}{plain} is shown by its plain form
    heads = [(m.start(), " ".join(re.sub(r"\\texorpdfstring\{[^{}]*\}\{([^{}]*)\}", r"\1", m.group(1)).split()))
             for m in SECTION.finditer(text)]
    out = []
    for m in pat.finditer(text):
        title = next((h for s, h in reversed(heads) if s < m.start()), "introduction")
        if title not in out:
            out.append(title)
    return out


def paper_columns(name, system, axiom=False):
    rules, model = paper(system, "rules"), paper(system, "models")
    spec = sections_naming(name, rules)
    mod = sections_naming(name, model)
    # [WHY] an axiom is sound when it holds in the model, so any models-paper section naming it counts
    sound = mod if axiom else [s for s in mod if SOUNDNESS_TITLE.search(s)]
    return spec, mod, sound, rules is not None, model is not None


def list_names(src, start_marker):
    start = src.index(start_marker)
    end = src.find("\n    val ", start + len(start_marker))
    return re.findall(r'\(\s*"([a-z0-9_]+)",', src[start:end if end > 0 else len(src)])


def signature_rules(src):
    sig = re.search(r"^signature [A-Z_]+_PEDESTAL\b.*?^end", src, re.S | re.M).group(0)
    return [n for n in re.findall(r"\bval ([a-z_]+)", sig) if n not in ("concl", "axiom")]


def hilbert_rows(system, path):
    src = strip_sml_comments(path.read_text(encoding="utf-8"))
    rows = []
    for marker, kind in (("val logic_axioms", "axiom of logic"), ("val axioms", "axiom")):
        if marker in src:
            rows += [(n, kind) for n in list_names(src, marker)]
    rows += [(n, "rule") for n in signature_rules(src)]
    return rows


def strip_sml_comments(src):
    return "".join(text if kind != "comment" else " " for kind, text in tokens(src))


def call_patterns(name):
    """A call of a rule or constructor: the name (optionally Thm.) followed by an argument."""
    return [r"(?<![\w.])(?:Thm\.)?%s(?:\s+[\w(\"\[]|\s*\()" % re.escape(name), r"\bP%s_prf\b" % re.escape(name)]


AXIOM_ENTRY = {}   # MKTD1A: rule name of an axiom -> its name in the axiom table, which slice at tests


def mktd1_rules():
    src = THEOREMS.read_text(encoding="utf-8")
    start = src.index("fun rule_principle")
    end = src.index("fun principles_used", start)
    rows = []
    for m in re.finditer(r"\|?\s*P(\w+)_prf\b[^=]*=>\s*([^\n]*)", src[start:end]):
        name, rhs = m.group(1), m.group(2).strip()
        if name == "Axiom":   # one rule for the rows of the axiom table; each row is an axiom of the register
            if not AXIOM_ENTRY:
                for r in re.finditer(r'^ +row\d (?:core|\(beyond "([^"]+)"\)) \("(axm_\w+)", "(\w+)",', AXIOM_TABLE.read_text(encoding="utf-8"), re.M):
                    rows.append((r.group(3), "principle: " + r.group(1) if r.group(1) else "core"))
                    AXIOM_ENTRY[r.group(3)] = r.group(2)
            continue
        ext = re.search(r'SOME "([^"]+)"', rhs)
        if rhs.startswith("NONE"):
            where = "core"
        elif ext:
            where = "principle: " + ext.group(1)
        else:
            where = "core"
        if name not in [r[0] for r in rows]:
            rows.append((name, where))
    return rows


def table_slice(name):
    """{"at"} if slice at states the row of this axiom; the entry names stand there in strings, which source_code leaves out."""
    text = (SLICES / "slice_at_axiom_table.ML").read_text(encoding="utf-8")
    return {"at"} if '"%s"' % AXIOM_ENTRY.get(name, "") in text else set()


def mktd3_constructors():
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
    return {p.stem: source_code(p) for p in sorted(SLICES.glob("slice_*.ML"))}


def library_texts(paths):
    return {p.name: source_code(p) for p in paths}


def source_code(path):
    source = path.read_text(encoding="utf-8", errors="replace")
    return "".join(text if kind == "code" else " " for kind, text in tokens(source))


def dependent_syntax_names(code):
    """Direct DependentSyntax references and bare names under an explicit open."""
    names = set()
    scope = [False]
    opening = False
    for token in re.findall(r"[\w']+(?:\s*\.\s*[\w']+)*|[^\s]", code):
        if opening and token[0].isupper():
            if token == "DependentSyntax":
                scope[-1] = True
            continue
        opening = token == "open"
        if token in ("let", "local", "struct", "sig"):
            scope.append(scope[-1])
        elif token == "end" and len(scope) > 1:
            scope.pop()
        elif "." in token:
            parts = re.split(r"\s*\.\s*", token)
            if len(parts) == 2 and parts[0] == "DependentSyntax":
                names.add(parts[1])
        elif scope[-1] and token[0].isupper():
            names.add(token)
    return names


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
    m2 = mktd3_constructors()
    known1 = {n for n, _ in m1}
    known2 = set(m2)
    errors = []
    for n in LEAN_MKTD1A:
        if n not in known1:
            errors.append("LEAN_MKTD1A names no MKTD1A rule: " + n)
    for n in LEAN_MKTD3:
        if n not in known2:
            errors.append("LEAN_MKTD3 names no MKTD3 constructor: " + n)
    known = {"MKTD1A": known1, "MKTD3": known2, "BASE": {n for n, _ in hilbert_rows("BASE", BASE_PEDESTAL)},
             "NBGT": {n for n, _ in hilbert_rows("NBGT", NBGT_PEDESTAL)}}
    for (sys_, n) in list(RECHECK) + list(SELF):
        if n not in known[sys_]:
            errors.append("RECHECK/SELF names no %s rule: %s" % (sys_, n))

    lines = [
        "GENERATED FILE - do not edit by hand.",
        "Generator: tools/evidence_register.py (GitLab #8125). Regenerate: python3 tools/evidence_register.py",
        "",
        "EVIDENCE THAT THE PEDESTALS CHECK CORRECTLY",
        "",
        "Absolute correctness cannot be shown; this register lists independent pieces of evidence, each",
        "with its limits. Kinds: Lean = a rule of the hand-written Lean 4 model (formal/lean/), whose",
        "soundness is proved about the model, not about the SML code (gaps: formal/lean/README.md);",
        "Recheck = an independent checker re-checks the same proofs; Self = a statement about the rule",
        "proved in Obelisk. Tests lists source mentions in tests/sml_slices/slice_<x>.ML.",
        "For MKTD3 the search counts DependentSyntax-qualified names and bare names in scopes",
        "that explicitly open DependentSyntax. See tools/verify_pedestals.sh for the gate selection.",
        "By Goedel's second theorem no evidence of kind Self can include the consistency of Obelisk.",
        "",
        "MKTD1A Lean results: " + LEAN_MKTD1A_RESULT + ".",
        "MKTD3 Lean results: " + LEAN_MKTD3_RESULT + ".",
        "",
    ]

    def block(title, rows):
        lines.append(title)
        lines.append("=" * len(title))
        counts = {"Lean": 0, "Recheck": 0, "Self": 0, "Tests": 0}
        nlib = nspec = nmod = nsound = 0
        for row in rows:
            name, where, lean, rec, slf, tests, lib, (spec, mod, sound, has_r, has_m) = row
            lines.append("%s  [%s]" % (name, where))
            lines.append("  Spec:    " + ("; ".join(spec) if spec else ("not named in the rules paper" if has_r else "no rules paper")))
            lines.append("  Model:   " + ("; ".join(mod) if mod else ("not named in the models paper" if has_m else "no models paper")))
            lines.append("  Soundness: " + ("; ".join(sound) if sound else "not named individually"))
            nspec += 1 if spec else 0
            nmod += 1 if mod else 0
            nsound += 1 if sound else 0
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
        summary.append("%-6s %5d %9d %10d %13d %6d %6d" % (system_of[title], len(rows), nspec, nmod, nsound,
                                                        counts["Lean"], counts["Tests"]))

    summary = ["GAP SUMMARY (generated): rows = pedestal rules; Spec/Model = named in the reference rules/models",
               "paper; Soundness = named in a section of the models paper about soundness or validity (for an",
               "axiom of NBGT or BASE, or an MKTD1A constructor ending in Ax: named anywhere in the models",
               "paper, since it must hold in the model). A lower bound: an argument covering a group of",
               "rules at once (\"propositional rules hold by truth tables\") names none of them. A row",
               "\"not named\" is a place to read, not a proof that no argument exists.",
               "Named, not checked: read the section. Each system's rows follow.", "",
               "System  Rows  In rules  In models  In soundness  Lean  Tests"]
    system_of = {}
    summary_at = len(lines)

    for system, path in (("NBGT", NBGT_PEDESTAL), ("BASE", BASE_PEDESTAL)):
        title = "%s pedestal axioms and rules (%s)" % (system, path.relative_to(ROOT))
        system_of[title] = system
        block(title, [(n, kind, "", RECHECK.get((system, n), ""), "", slices_naming(call_patterns(n), texts), [],
                       paper_columns(n, system, kind.startswith("axiom"))) for n, kind in hilbert_rows(system, path)])

    rows1 = []
    for name, where in m1:
        pats = call_patterns(name)
        lean = LEAN1 + LEAN_MKTD1A[name] if name in LEAN_MKTD1A else ""
        rows1.append((name, where, lean, RECHECK.get(("MKTD1A", name), ""),
                      SELF.get(("MKTD1A", name), ""), sorted(set(slices_naming(pats, texts)) | table_slice(name)),
                      files_naming(pats[:1], lib1), paper_columns(name, "MKTD1A", name.endswith("Ax"))))
    system_of["MKTD1A pedestal rules (Thm.rule_principle)"] = "MKTD1A"
    block("MKTD1A pedestal rules (Thm.rule_principle)", rows1)

    slice_names = {stem.split("_")[1]: dependent_syntax_names(src) for stem, src in texts.items()}
    library_names = {file: dependent_syntax_names(src) for file, src in lib2.items()}
    rows2 = []
    for name in m2:
        lean = LEAN2 + "Syntax.lean Tm." + LEAN_MKTD3[name] if name in LEAN_MKTD3 else ""
        rows2.append((name, "term former", lean, "" if name == "TSet" else RECHECK_MKTD3,
                      SELF.get(("MKTD3", name), ""),
                      [key for key, names in slice_names.items() if name in names],
                      [key for key, names in library_names.items() if name in names],
                      paper_columns(name, "MKTD3")))
    system_of["MKTD3 term formers and their typing rules (DependentSyntax.Term)"] = "MKTD3"
    block("MKTD3 term formers and their typing rules (DependentSyntax.Term)", rows2)
    lines[summary_at:summary_at] = summary + [""]
    return "\n".join(lines) + "\n", errors


def main(argv):
    text, errors = render()
    if errors:
        print("\n".join(errors))
        return 1
    if "--check" in argv:
        if not OUT.exists() or OUT.read_text(encoding="utf-8") != text:
            print("docs/generated/EVIDENCE_REGISTER.txt is stale; run python3 tools/evidence_register.py")
            return 1
        print("OK: evidence register up to date")
        return 0
    OUT.write_text(text, encoding="utf-8")
    print("Wrote " + str(OUT.relative_to(ROOT)))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
