#!/usr/bin/env python3
"""The zip file with everything: the four public repositories as they are on their branch main, without their history.
A press on the obelisk picture of the website downloads it (operator, 2026-12-30).

    python3 tools/snapshot.py ZIP            # clones the repositories from GitHub and writes the file ZIP

.github/workflows/snapshot.yml runs this once a month and attaches the file to a release of this repository.

[WHY] A release and not a file of the website: git keeps each version of a file for ever, and the website's repository is
already larger than the 1 GB that GitHub recommends. Files of a release are not part of the repository.
[WHY] The name of the file never changes, so the address .../releases/latest/download/obelisk.zip always gives the newest.
[WHY] The repositories are cloned anew and by their public address, so that nothing local or private gets into the file.
"""
from datetime import datetime, timezone
import io
from pathlib import Path, PurePosixPath
import posixpath
import subprocess
import sys
import tarfile
import tempfile
import zipfile

# Folder in the zip file, address, what it is. The tools expect the folders side by side under these names.
REPOSITORIES = [
    ("set_theory_prover", "https://github.com/georgydunaev/set_theory_prover",
     "the proof assistant Obelisk: programs, theory files, documents"),
    ("foundations", "https://github.com/georgydunaev/foundations",
     "the book on class-theoretic foundations of mathematics, in LaTeX"),
    ("theory_chain", "https://github.com/georgydunaev/theory_chain", "the project Theory chain"),
    ("obeliskproofassistant.github.io", "https://github.com/obeliskproofassistant/obeliskproofassistant.github.io",
     "the website, with all generated pages and PDFs"),
]
LEFT_OUT = {("set_theory_prover", "memories")}    # working notes of the AI agents, of no use to a reader

README = """Obelisk: everything in one file
Snapshot of {date}

{parts}

Where to begin
- The website without internet: in the folder obeliskproofassistant.github.io run
      python3 -m http.server
  and open http://localhost:8000 in a browser. (A page opened directly as a file cannot load its formulas and proofs.)
- The book as a PDF: obeliskproofassistant.github.io/foundations.pdf
- The proof assistant: set_theory_prover/README.md, and for work on the code set_theory_prover/PROJECT.dev.md

Not in this file: the history of the repositories (it is at the addresses above) and set_theory_prover/memories/,
the working notes of the AI agents. The website's pages can be older than the programs, because they are generated
from time to time.

The newest snapshot: https://github.com/georgydunaev/set_theory_prover/releases/latest
"""


def git(folder, *arguments):
    return subprocess.run(["git", "-C", str(folder), *arguments], check=True, stdout=subprocess.PIPE).stdout


def add_repository(archive, clone, name, top):
    """Write the files of the commit HEAD of clone to top/name/."""
    with tarfile.open(fileobj=io.BytesIO(git(clone, "archive", "--format=tar", "HEAD"))) as files:
        members = {member.name: member for member in files if not member.isdir()}
        for path, member in members.items():
            if (name, PurePosixPath(path).parts[0]) in LEFT_OUT:
                continue
            # [WHY] Windows unpacks a symbolic link as a small text file, so the file it leads to is written instead.
            source = member
            while source.issym():
                source = members[posixpath.normpath(posixpath.join(posixpath.dirname(source.name), source.linkname))]
            entry = zipfile.ZipInfo(f"{top}/{name}/{path}", datetime.fromtimestamp(member.mtime, timezone.utc).timetuple()[:6])
            entry.external_attr = (0o100000 | source.mode & 0o777) << 16
            entry.compress_type = zipfile.ZIP_DEFLATED
            archive.writestr(entry, files.extractfile(source).read(), compresslevel=9)


def write_snapshot(target, repositories, now):
    top = f"obelisk-{now:%Y-%m-%d}"
    parts = []
    with tempfile.TemporaryDirectory() as work, zipfile.ZipFile(target, "w") as archive:
        for name, address, subject in repositories:
            clone = Path(work) / name
            subprocess.run(["git", "clone", "--quiet", "--depth", "1", "--branch", "main", address, str(clone)], check=True)
            commit, day = git(clone, "log", "-1", "--format=%H %cs").decode().split()
            parts.append(f"{name}/\n    {subject}\n    {address}\n    commit {commit} of {day}")
            add_repository(archive, clone, name, top)
        archive.writestr(zipfile.ZipInfo(f"{top}/README.txt", now.timetuple()[:6]),
                         README.format(date=f"{now:%Y-%m-%d}", parts="\n\n".join(parts)))
    with zipfile.ZipFile(target) as archive:
        broken = archive.testzip()
        if broken:
            sys.exit(f"{target}: {broken} is damaged")
        print(f"{target}: {len(archive.namelist())} files, {Path(target).stat().st_size / 1e6:.0f} MB")


if __name__ == "__main__":
    if len(sys.argv) != 2 or sys.argv[1].startswith("-"):
        sys.exit(__doc__)
    write_snapshot(sys.argv[1], REPOSITORIES, datetime.now(timezone.utc))
