#!/usr/bin/env python3
"""Check the MKTD3 libraries without the MKTD3 kernel: write each as a theory file and check that file by its own rules.

  python3 tools/mktd3_library_to_obt.py            # the records of VerifiedTheorems: build/MKTD3_LIBRARY.obt
  python3 tools/mktd3_library_to_obt.py --nbg      # the proofs of program/mktd3/nbg/nbg_*.ML: build/MKTD3_NBG_LIBRARIES.obt
  python3 tools/mktd3_library_to_obt.py --theories # program/mktd3/theories/library.mktd3, checked by the kernel: build/MKTD3_THEORIES.obt
  python3 tools/mktd3_library_to_obt.py --theories --write FILE   # the same file at FILE, without the check and the report:
                                                    # the site export writes generated/MKTD3.obt so (tools/export_site.sh)

The .obt files are untracked; the reports are docs/generated/MKTD3_LIBRARY_OBT.txt and MKTD3_NBG_LIBRARIES_OBT.txt.
A report lists the theorems that program/obt/obt_checker.ML proves from program/mktd3/theories/mktd3_types.obt,
and every other one with the reason. A theorem that the checker rejects is a question, not yet an error of
the library: the translation and the checker are incomplete.
It takes minutes; run it detached. The checker never opens a cited theorem; it uses the statement only.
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


def nbg_proofs():
    """(structure, value) of every proof in program/mktd3/nbg: a library states each as `val NAME : Expr =`."""
    folder = os.path.join(polyml.PROGRAM_DIR, "mktd3", "nbg")
    for name in sorted(os.listdir(folder)):
        if name.startswith("nbg_") and name.endswith(".ML"):
            with open(os.path.join(folder, name), encoding="utf-8") as f:
                text = f.read()
            structure = re.search(r"^structure (\w+)", text, re.M)
            for value in re.findall(r"^  val (proof\w+)\s*:\s*(?:ProofExpressions\.)?Expr\b", text, re.M):
                yield structure.group(1), value


def record_library(target):
    return f"""
    PolyML.use {program("mktd3/theories/library_to_obt.ML")};
    val {{ written, leftOut }} = LibraryToObt.translate
      {{ typesFile = {program("mktd3/theories/mktd3_types.obt")}, target = {sml_string(target)} }};
    """


def nbg_libraries(target):
    # a value that another library opens is listed once
    proofs = {value: structure for structure, value in nbg_proofs()}
    rows = ", ".join(f'("{value}", fn () => {structure}.{value})' for value, structure in proofs.items())
    return f"""
    val read = List.map (fn (n, proof) => (n, SOME (Mktd3ToObt.library (n, proof ())) handle e => (TextIO.print (exnMessage e ^ "\\n"); NONE))) [{rows}];
    val (written, rejected) = Mktd3ToObt.write
      {{ decls = List.mapPartial #2 read, origin = "program/mktd3/nbg/nbg_*.ML by tools/mktd3_library_to_obt.py --nbg",
        typesFile = {program("mktd3/theories/mktd3_types.obt")}, target = {sml_string(target)} }};
    val leftOut = List.mapPartial (fn (n, NONE) => SOME (n, "ProofExpressions finds no formula for it") | _ => NONE) read @ rejected;
    """


def theories_library(target):
    return f"""
    PolyML.use {program("mktd3/theories/theory_reader.ML")};
    PolyML.use {program("mktd3/theories/kernel_term_reader.ML")};
    PolyML.use {program("mktd3/theories/library_to_obt.ML")};
    val {{ written, leftOut }} = LibraryToObt.translateNbg
      {{ source = {program("mktd3/theories/library.mktd3")}, shown = "program/mktd3/theories/library.mktd3",
        typesFile = {program("mktd3/theories/mktd3_types.obt")}, target = {sml_string(target)} }};
    """
def main():
    nbg = "--nbg" in sys.argv[1:]
    theories = "--theories" in sys.argv[1:]
    name = "MKTD3_NBG_LIBRARIES" if nbg else "MKTD3_THEORIES" if theories else "MKTD3_LIBRARY"
    title = ("The proofs of program/mktd3/nbg/nbg_*.ML" if nbg else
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
    {nbg_libraries(target) if nbg else theories_library(target) if theories else record_library(target)}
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
    blocks = obt_verdicts(target, timeout=1500)
    if blocks is None:
        sys.exit("the check did not end")
    proved = [b["block"] for b in blocks if b["kind"] == "theorem" and b["part"] != "abbrevPrf" and not b["problem"]]
    abbreviations = [f'{b["part"]} {b["block"]}' for b in blocks if b["part"].startswith("abbrev") and not b["problem"]]
    rejected = [(f'{b["kind"]} {b["block"]}', b["problem"]) for b in blocks if b["problem"]]

    def listed(title, rows):
        return [f"{title} ({len(rows)})", ""] + [f"  {name}: {' '.join(why.split())[:200]}" for name, why in rows] + [""]

    with open(report, "w", encoding="utf-8") as f:
        f.write("\n".join(
            ["GENERATED FILE - DO NOT EDIT BY HAND. Generator: tools/mktd3_library_to_obt.py",
             f"{title}, checked without the MKTD3 kernel by program/obt/obt_checker.ML from the rules in",
             "program/mktd3/theories/mktd3_types.obt and the definitions and axioms of the library.", ""]
            + listed("Not written as a theory file", left_out) + listed("Written, not accepted", rejected)
            + [f"Abbreviations, accepted ({len(abbreviations)})", ""] + [f"  {a}" for a in abbreviations] + [""]
            + [f"Proved ({len(proved)})", ""] + [f"  {name}" for name in proved]) + "\n")
    print(f"{report}: proved {len(proved)}, abbreviations {len(abbreviations)}, not accepted {len(rejected)}, "
          f"not written {len(left_out)}")


if __name__ == "__main__":
    main()
