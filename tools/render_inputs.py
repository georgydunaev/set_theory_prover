#!/usr/bin/env python3
"""Which systems must be rendered again? A system whose inputs and whose published pages are as they were
after its last render is skipped by tools/export_site.sh --changed.

    render_inputs.py current SYSTEM GEN          exit 0 when the published pages of SYSTEM are current
    render_inputs.py record  SYSTEM GEN READ     after publishing: remember inputs and pages; READ is the list
                                                 of files that the render opened (program/site/record_reads.ML)
    render_inputs.py stamp   GEN                 BUILD.json names HEAD, when MKTD1A (which writes it) was skipped

Inputs are ALL tracked files except the excluded ones, so a file that nobody thought of causes a needless render and never
an old page. `record` refuses when the render did open an excluded file: the exclusion is then wrong.
The memory is build/render/<SYSTEM>.json; without it the system is rendered.
"""
import hashlib
import json
from datetime import datetime, timezone
import os
from pathlib import Path
import subprocess
import sys

REPO = Path(__file__).resolve().parents[1]
MINIMAL = ("ZFCT", "MKTD1B", "NBGT", "MKTDS", "BASE", "ROCQ", "LEAN3", "LEAN4", "HoTT", "DIHoTT", "AnTT", "HiObTT", "CuAgda", "SimplexTT",
           "ISABELLE",
           "Metamath")
# the folder of MKTD1A is program/mktd1/ (decision mktd1/two-outlines)
OWN = {s: f"program/{'mktd1' if s == 'MKTD1A' else s.lower()}/" for s in (*MINIMAL, "MKTD1A", "MKTD2", "MKTD3")}
# No system reads these: tests, reports, plans, texts, the PDFs' sources.
NOBODY = ("tests/", "texts/", "docs/generated/", "docs/want/", "docs/explain/", "docs/reference/rules/",
          "docs/reference/syntaxes/", "docs/reference/models/", "examples/", "program/bridge/",
          "FACTBOOK.md", "AGENTS.md", "PROJECT.dev.md", "README.md", "GOALS", "program/experiments/")
# The MKTD1A generator writes the pages of the decisions and the glossary of all systems.
ONLY_MKTD1A = ("docs/decided/", "docs/reference/glossary")
# MKTD2 is MKTD3's pedestal and library with a classification; MKTD3.obt is written by the bridge's and the NBG compiler's code, and
# the pages of MKTD3 repeat the table of axioms of the report.
# MKTDS proves theorems of BASE again from their recorded proofs.
READS_ALSO = {"MKTD2": ("program/mktd3/",), "MKTD3": ("program/mktd2/", "program/bridge/", "docs/generated/MKTD3_AXIOM_FOOTPRINT.txt"),
              "MKTDS": ("program/base/",)}
# Every page may link to MKTD1A's outline rows (shared/html/shared_theorems.ML).
EVERYBODY = ("program/mktd1/outline.txt",)
# The addresses of MKTD1A's entries come from its published report (tools/publish_pages.py).
REPORT = "theory_db.json"


def excluded(system, path):
    if path in EVERYBODY or path.startswith((OWN[system], *READS_ALSO.get(system, ()))):
        return False
    if system != "MKTD1A" and path.startswith(ONLY_MKTD1A):
        return True
    return path.startswith((*NOBODY, *(d for s, d in OWN.items() if s != system))) or path.endswith(".dev.md")


def digest(items):
    h = hashlib.sha256()
    for item in items:
        data = item if isinstance(item, bytes) else str(item).encode()
        h.update(len(data).to_bytes(8, "big") + data)
    return h.hexdigest()


def inputs(system, gen):
    """The tracked files as they are in the working tree, with their content."""
    names = subprocess.check_output(["git", "-C", str(REPO), "ls-files", "-z"]).decode().split("\0")
    parts = []
    for name in sorted(n for n in names if n and not excluded(system, n)):
        path = REPO / name
        parts += [name, path.read_bytes() if path.is_file() else b"missing"]
    if system in ("MKTD2", "MKTD3"):
        report = gen / REPORT
        rows = json.loads(report.read_text()).get("entries", []) if report.exists() else []
        parts += [json.dumps([row["name"], row["num"]]) for row in rows]
    return digest(parts)


def pages(system, gen):
    """The published files of the system: its folder and its data files in GEN."""
    folder = gen.parent / system
    files = [p for p in folder.rglob("*") if p.is_file()] + list(gen.glob(f"{system}[_.]*"))
    if system == "MKTD1A":
        files += [p for p in (gen / REPORT,) if p.exists()]
    parts = []
    for path in sorted(files):
        parts += [os.path.relpath(path, gen), path.read_bytes()]
    return digest(parts) if files else "none"


def memory(system):
    return REPO / "build/render" / f"{system}.json"


def main():
    command, *args = sys.argv[1:]
    if command == "stamp":
        path = Path(args[0]) / "BUILD.json"
        commit, epoch = subprocess.check_output(
            ["git", "-C", str(REPO), "log", "-1", "--format=%H %ct", "HEAD"], text=True).split()
        when = datetime.fromtimestamp(int(epoch), timezone.utc)
        build = json.loads(path.read_text())
        build.update(commit=commit[:7], datetime_iso=when.strftime("%Y-%m-%dT%H:%M:%SZ"),
                     datetime_display=when.strftime("%Y-%m-%d %H:%M:%S UTC"), date_ymd=when.strftime("%Y-%m-%d"))
        path.write_text(json.dumps(build, indent=2) + "\n")
        return 0
    system, gen = args[0], Path(args[1]).resolve()
    if command == "current":
        try:
            known = json.loads(memory(system).read_text())
        except (OSError, ValueError):
            return 1
        if system == "MKTD1A" and not (gen / "BUILD.json").exists():
            return 1
        return 0 if known == {"inputs": inputs(system, gen), "pages": pages(system, gen)} else 1
    if command == "record":
        memory(system).unlink(missing_ok=True)
        read = Path(args[2]).read_text().splitlines()
        inside = {os.path.relpath(os.path.realpath(p), REPO) for p in read if not p.startswith("SYSTEM ")}
        wrong = sorted(p for p in inside if not p.startswith("..") and excluded(system, p))
        if not read or wrong:
            print(f"render_inputs: {system} reads excluded files, so it is rendered every time: "
                  f"{', '.join(wrong[:5]) or 'no reads recorded'}", file=sys.stderr)
            return 1
        memory(system).parent.mkdir(parents=True, exist_ok=True)
        memory(system).write_text(json.dumps({"inputs": inputs(system, gen), "pages": pages(system, gen)}) + "\n")
        return 0
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main())
