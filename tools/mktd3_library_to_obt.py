#!/usr/bin/env python3
"""Check the MKTD3 library without the MKTD3 kernel: write it as a theory file and check that file by its own rules.

  python3 tools/mktd3_library_to_obt.py    # writes build/MKTD3_LIBRARY.obt (untracked) and docs/generated/MKTD3_LIBRARY_OBT.txt

The report lists the theorems that program/obt/obt_checker.ML proves from program/mktd3/theories/mktd3_types.obt,
and every other one with the reason. A theorem that the checker rejects is a question, not yet an error of
the library: the translation and the checker are incomplete.
It takes minutes; run it detached. The checker never opens a cited theorem; it uses the statement only.
"""
import os
import sys

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, REPO)
import obelisk_cli as cli  # noqa: E402

TARGET = os.path.join(REPO, "build", "MKTD3_LIBRARY.obt")
REPORT = os.path.join(REPO, "docs", "generated", "MKTD3_LIBRARY_OBT.txt")


def program(path):
    return cli.sml_string(os.path.join(cli.PROGRAM_DIR, path))


def main():
    os.makedirs(os.path.dirname(TARGET), exist_ok=True)
    rc, out, err = cli.run_polyml(f"""
    {cli.build_nbg_load_preamble()}
    PolyML.use {program("mktd3/theories/term_to_obt.ML")};
    PolyML.use {program("mktd3/theories/nbg_to_obt.ML")};
    PolyML.use {program("mktd3/theories/library_to_obt.ML")};
    val {{ written, leftOut }} = LibraryToObt.translate
      {{ typesFile = {program("mktd3/theories/mktd3_types.obt")}, target = {cli.sml_string(TARGET)} }};
    val _ = List.app (fn (n, m) => print ("OBT_LEFT_OUT=" ^ String.toString (n ^ "|" ^ m) ^ "\\n")) leftOut;
    val _ = print ("OBT_WRITTEN=" ^ Int.toString written ^ "\\n");
    """, timeout=300)
    lines = out.splitlines()
    if rc != 0 or not any(line.startswith("OBT_WRITTEN=") for line in lines):
        sys.exit(f"the library was not translated:\n{out[-3000:]}\n{err}")
    left_out = [line.split("=", 1)[1].split("|", 1) for line in lines if line.startswith("OBT_LEFT_OUT=")]
    blocks = cli.obt_verdicts(TARGET, timeout=1500)
    if blocks is None:
        sys.exit("the check did not end")
    proved = [b["block"] for b in blocks if b["kind"] == "theorem" and not b["problem"]]
    rejected = [(f'{b["kind"]} {b["block"]}', b["problem"]) for b in blocks if b["problem"]]

    def listed(title, rows):
        return [f"{title} ({len(rows)})", ""] + [f"  {name}: {' '.join(why.split())[:200]}" for name, why in rows] + [""]

    with open(REPORT, "w", encoding="utf-8") as f:
        f.write("\n".join(
            ["GENERATED FILE - DO NOT EDIT BY HAND. Generator: tools/mktd3_library_to_obt.py",
             "The MKTD3 library, checked without the MKTD3 kernel by program/obt/obt_checker.ML from the rules in",
             "program/mktd3/theories/mktd3_types.obt and the definitions and axioms of the library.", ""]
            + listed("Not written as a theory file", left_out) + listed("Written, not accepted", rejected)
            + [f"Proved ({len(proved)})", ""] + [f"  {name}" for name in proved]) + "\n")
    print(f"{REPORT}: proved {len(proved)}, not accepted {len(rejected)}, not written {len(left_out)}")


if __name__ == "__main__":
    main()
