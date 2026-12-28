#!/usr/bin/env python3
"""Which systems must be rendered again? A system is skipped by tools/export_site.sh --changed while every file that its
last render read, and each of its published pages, is as it was.

    render_inputs.py current SYSTEM GEN                exit 0 when the published pages of SYSTEM are current
    render_inputs.py record  SYSTEM GEN BEGUN TRACE... after publishing: remember what the render read and its pages. The
                                                       TRACEs are written by strace; BEGUN is a file made when it began
    render_inputs.py stamp   GEN                       BUILD.json names HEAD, when MKTD1A (which writes it) was skipped

The traces are read as those of the gate (tools/step_memory.py), so what a Python helper of the generators opens counts
too, and nobody has to say which files belong to which system. Without a trace the system is rendered every time.
The memory is the folder pages/ in that of the gate; it holds for every clone, because it is compared by content.
"""
import json
from datetime import datetime, timezone
import os
from pathlib import Path
import subprocess
import sys

import step_memory

REPO = Path(__file__).resolve().parents[1]
# The script that starts every render; the shell that reads it is outside the traces.
STARTED_BY = "tools/export_site.sh"
# The addresses of MKTD1A's entries come from its published report (tools/publish_pages.py).
REPORT = "theory_db.json"


def addresses(system, gen):
    """[WHY] The report also holds what changes with every commit, so only the rows that a link needs are compared."""
    report = gen / REPORT
    if system not in ("MKTD2", "MKTD3") or not report.exists():
        return ""
    rows = json.loads(report.read_text()).get("entries", [])
    return step_memory.digest(json.dumps([[row["name"], row["num"]] for row in rows]).encode())


def pages(system, gen):
    """The published files of the system: its folder and its data files in GEN."""
    folder = gen.parent / system
    files = [p for p in folder.rglob("*") if p.is_file()] + list(gen.glob(f"{system}[_.]*"))
    if system == "MKTD1A":
        files += [p for p in (gen / REPORT,) if p.exists()]
    lines = [f"{os.path.relpath(path, gen)} {step_memory.digest(path.read_bytes())}\n" for path in sorted(files)]
    return step_memory.digest("".join(lines).encode()) if lines else "none"


def memory(system):
    return step_memory.memory() / "pages" / f"{system}.json"


def is_current(system, gen):
    try:
        known = json.loads(memory(system).read_text())
    except (OSError, ValueError):
        return False
    if system == "MKTD1A" and not (gen / "BUILD.json").exists():
        return False
    return (step_memory.holds(known, system, step_memory.Tree(), {}, step_memory.versions())
            and known["addresses"] == addresses(system, gen) and known["pages"] == pages(system, gen))


def record(system, gen, begun, traces):
    """Returns why the render cannot be remembered, or nothing."""
    memory(system).unlink(missing_ok=True)
    if not all(trace.is_file() for trace in traces):
        return "strace did not record what it read"
    opened = {str(REPO / STARTED_BY): False}
    for trace in traces:
        for path, written in step_memory.reads(trace, system)[0][system].items():
            # [WHY] The published pages are compared as a whole (`pages`, `addresses`).
            if not Path(path).is_relative_to(gen.parent) or Path(path).is_relative_to(REPO):
                opened[path] = opened.get(path, False) or written
    files, folders = step_memory.used(opened, step_memory.Tree())
    start = begun.stat().st_mtime_ns
    edited = sorted(n for n in files if not (REPO / n).is_file() or (REPO / n).stat().st_mtime_ns > start)
    if edited:
        return f"changed while it was rendered: {', '.join(edited[:5])}"
    step_memory.write(memory(system), json.dumps(
        {"commit": step_memory.head(), "tools": step_memory.versions(), "text": "", "files": files, "folders": folders,
         "addresses": addresses(system, gen), "pages": pages(system, gen)}) + "\n")
    return None


def stamp(gen):
    path = gen / "BUILD.json"
    commit, epoch = subprocess.check_output(
        ["git", "-C", str(REPO), "log", "-1", "--format=%H %ct", "HEAD"], text=True).split()
    when = datetime.fromtimestamp(int(epoch), timezone.utc)
    build = json.loads(path.read_text())
    build.update(commit=commit[:7], datetime_iso=when.strftime("%Y-%m-%dT%H:%M:%SZ"),
                 datetime_display=when.strftime("%Y-%m-%d %H:%M:%S UTC"), date_ymd=when.strftime("%Y-%m-%d"))
    path.write_text(json.dumps(build, indent=2) + "\n")


def main():
    command, *args = sys.argv[1:] or [""]
    if command == "stamp":
        stamp(Path(args[0]))
    elif command == "current":
        return 0 if is_current(args[0], Path(args[1]).resolve()) else 1
    elif command == "record":
        problem = record(args[0], Path(args[1]).resolve(), Path(args[2]), [Path(a) for a in args[3:]])
        if problem:
            print(f"render_inputs: {args[0]} is rendered every time: {problem}", file=sys.stderr)
            return 1
    else:
        print(__doc__, file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
