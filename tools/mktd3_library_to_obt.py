#!/usr/bin/env python3
"""Check the MKTD3 libraries without the MKTD3 pedestal: write each as a theory file and check that file by its own rules.

  python3 tools/mktd3_library_to_obt.py            # the records of VerifiedTheorems: build/MKTD3_LIBRARY.obt
  python3 tools/mktd3_library_to_obt.py --nbg      # the proof expressions stated in SML: build/MKTD3_NBG_LIBRARIES.obt
  python3 tools/mktd3_library_to_obt.py --theories # program/mktd3/theories/library.mktd3, checked by the pedestal: build/MKTD3_THEORIES.obt
  python3 tools/mktd3_library_to_obt.py --theories --write FILE   # the same file at FILE, without the check and the report,
                                                    # and the library as one .mktd3 file beside it: stage 1 of the site export
                                                    # (tools/export_site.sh)
  python3 tools/mktd3_library_to_obt.py --theories --only NAME...  # writes the file, but checks the proofs of these theorems
                                                    # alone, against the statements of the others; no report

The .obt files are untracked; the reports are docs/generated/MKTD3_LIBRARY_OBT.txt and MKTD3_NBG_LIBRARIES_OBT.txt.
A report lists the theorems that program/obt/obt_type_checker.ML proves from program/mktd3/theories/mktd3_types.obt,
and every other one with the reason. A theorem that the type checker rejects is a question, not yet an error of
the library: the translation and the type checker are incomplete.
It takes minutes; run it detached. The type checker never opens a cited theorem; it uses the statement only.
"""
import os
import re
import sys

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, REPO)
from tools import polyml  # noqa: E402
from tools.sml_utils import sml_string  # noqa: E402
from tools.theory_check import obt_verdicts  # noqa: E402



def program(path):
    return sml_string(os.path.join(polyml.PROGRAM_DIR, path))


def record_library(target):
    return f"""
    PolyML.use {program("mktd3/theories/library_to_obt.ML")};
    val {{ written, leftOut }} = LibraryToObt.translate
      {{ typesFile = {program("mktd3/theories/mktd3_types.obt")}, target = {sml_string(target)} }};
    """


def only(text, names):
    """The theory file `text` in which every theorem outside `names` is assumed. [WHY] The type checker uses only the
    statement of a cited theorem, so the verdicts on `names` are those of the complete check."""
    def assumed(m):
        return m.group(0) if m.group(1) in names else f"Axm {m.group(1)} :{m.group(2)} ;\n\n"
    return re.sub(r"^Thm (\S+) :(.*?)\n  := .*?;\n(?:\n|\Z)", assumed, text, flags=re.M | re.S)


def nbg_libraries(target):
    rows = ", ".join(f'("{value}", fn () => {structure}.{value})'
                     for _, structure, value in polyml.proof_expression_proofs())
    return f"""
    val read = List.map (fn (n, proof) => (n, SOME (Mktd3ToObt.library (n, proof ())) handle e => (TextIO.print (exnMessage e ^ "\\n"); NONE))) [{rows}];
    val (written, rejected) = Mktd3ToObt.write
      {{ decls = List.mapPartial #2 read, origin = "the proof expressions stated in SML by tools/mktd3_library_to_obt.py --nbg",
        typesFile = {program("mktd3/theories/mktd3_types.obt")}, target = {sml_string(target)} }};
    val leftOut = List.mapPartial (fn (n, NONE) => SOME (n, "ProofExpressions finds no formula for it") | _ => NONE) read @ rejected;
    """


def theories_library(target, bundle=None):
    write_bundle = "" if bundle is None else f"""
    val () = LibraryToObt.writeBundle {{ source = {program("mktd3/theories/library.mktd3")}, target = {sml_string(bundle)} }};"""
    return f"""
    PolyML.use {program("mktd3/theories/theory_reader.ML")};
    PolyML.use {program("mktd3/theories/pedestal_term_reader.ML")};
    PolyML.use {program("mktd3/theories/library_to_obt.ML")};
    val {{ written, leftOut }} = LibraryToObt.translateNbg
      {{ source = {program("mktd3/theories/library.mktd3")}, shown = "program/mktd3/theories/library.mktd3",
        typesFile = {program("mktd3/theories/mktd3_types.obt")}, target = {sml_string(target)} }};{write_bundle}
    """


def main():
    nbg = "--nbg" in sys.argv[1:]
    theories = "--theories" in sys.argv[1:]
    name = "MKTD3_NBG_LIBRARIES" if nbg else "MKTD3_THEORIES" if theories else "MKTD3_LIBRARY"
    title = ("The proof expressions stated in SML" if nbg else
             "The MKTD3 library from program/mktd3/theories/library.mktd3" if theories else "The MKTD3 library")
    write_only = "--write" in sys.argv[1:]
    target = (os.path.abspath(sys.argv[sys.argv.index("--write") + 1]) if write_only
              else os.path.join(REPO, "build", name + ".obt"))
    report = os.path.join(REPO, "docs", "generated", name + "_OBT.txt")
    os.makedirs(os.path.dirname(target), exist_ok=True)
    rc, out, err = polyml.run_polyml(f"""
    PolyML.use {program("site/record_reads.ML")};
    {polyml.build_nbg_load_preamble()}
    PolyML.use {program("mktd3/theories/term_to_obt.ML")};
    PolyML.use {program("mktd3/theories/mktd3_to_obt.ML")};
    {nbg_libraries(target) if nbg else theories_library(target, os.path.splitext(target)[0] + '.mktd3' if write_only else None) if theories else record_library(target)}
    val _ = List.app (fn (n, m) => print ("OBT_LEFT_OUT=" ^ String.toString (n ^ "|" ^ m) ^ "\\n")) leftOut;
    val _ = print ("OBT_WRITTEN=" ^ Int.toString written ^ "\\n");
    """, timeout=300)
    lines = out.splitlines()
    if rc != 0 or not any(line.startswith("OBT_WRITTEN=") for line in lines):
        sys.exit(f"the library was not translated:\n{out[-3000:]}\n{err}")
    left_out = [line.split("=", 1)[1].split("|", 1) for line in lines if line.startswith("OBT_LEFT_OUT=")]
    if write_only:
        print(f"{target}: written {next(line for line in lines if line.startswith('OBT_WRITTEN='))[12:]}, not written {len(left_out)}")
        return
    if "--only" in sys.argv[1:]:
        chosen = sys.argv[sys.argv.index("--only") + 1:]
        with open(target, encoding="utf-8") as f:
            part = only(f.read(), chosen)
        target = os.path.join(REPO, "build", name + "_ONLY.obt")
        with open(target, "w", encoding="utf-8") as f:
            f.write(part)
        problem = {b["block"]: b["problem"] or "PASS" for b in obt_verdicts(target, timeout=600) or []}
        # A block that is not a chosen theorem is an abbreviation or a definition: a rejected one is reported too.
        found = {n: problem.get(n, "no verdict") for n in chosen}
        found.update({n: why for n, why in problem.items() if why != "PASS"})
        for n, why in found.items():
            print(f"{n}: {why}")
        sys.exit(1 if any(why != "PASS" for why in found.values()) or left_out else 0)
    blocks = obt_verdicts(target, timeout=1500)
    if blocks is None:
        sys.exit("the check did not end")
    proved = [b["block"] for b in blocks if b["kind"] == "theorem" and b["part"] != "abbrevPrf" and not b["problem"]]
    abbreviations = [f'{b["part"]} {b["block"]}' for b in blocks if b["part"].startswith("abbrev") and not b["problem"]]
    rejected = [(f'{b["kind"]} {b["block"]}', b["problem"]) for b in blocks if b["problem"]]

    with open(target, encoding="utf-8") as f:
        assumed = re.findall(r"^(# A theorem of the MKTD3 library.*\n)?Axm (\S+) :", f.read(), re.M)
    axioms = [name for note, name in assumed if not note]
    cited = [name for note, name in assumed if note]

    def names(title, rows):
        return [f"{title} ({len(rows)})", ""] + [f"  {name}" for name in rows] + [""]

    def listed(title, rows):
        return [f"{title} ({len(rows)})", ""] + [f"  {name}: {' '.join(why.split())[:200]}" for name, why in rows] + [""]

    with open(report, "w", encoding="utf-8") as f:
        f.write("\n".join(
            ["GENERATED FILE - DO NOT EDIT BY HAND. Generator: tools/mktd3_library_to_obt.py",
             f"{title}, checked without the MKTD3 pedestal by program/obt/obt_type_checker.ML from the rules in",
             "program/mktd3/theories/mktd3_types.obt and the definitions of the library, and from what it assumes:", ""]
            + names("Axioms", axioms)
            + (names("Theorems of the library, assumed here and proved in program/mktd3/theories/", cited) if cited else [])
            + listed("Not written as a theory file", left_out) + listed("Written, not accepted", rejected)
            + names("Abbreviations, accepted", abbreviations) + names("Proved", proved)))
    print(f"{report}: proved {len(proved)}, abbreviations {len(abbreviations)}, not accepted {len(rejected)}, "
          f"not written {len(left_out)}")


if __name__ == "__main__":
    main()
