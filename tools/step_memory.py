#!/usr/bin/env python3
"""The steps of tools/verify_pedestals.sh that need not run again: every file they read is as it was when they passed.

    step_memory.py plan   TMP                 before the steps: TMP/unchanged lists the steps to skip
    step_memory.py record TMP MODE [REASON]   after them: remembers each step that passed, with what it read, and
                                              writes the times of the run to the list of operations
    step_memory.py operation MODE NAME SECONDS PASS|FAIL      one more line for that list (tools/export_site.sh)

A step is a step of the gate ("4b") or a test file ("test_codec"). What it read is in TMP/trace, written by strace: the
contents of the files that it or a program it started opened, and the names in the folders that it listed. Files of the
repositories beside this one count too; files that git ignores, and those that the step wrote, do not.

[WHY] The memory is compared by content, so it may be shared by all clones and branches. In the cloud each thread has a
new clone; the memory is then in the folder that the project's threads share (SHARED). A step that the memory does not
know runs. A test for a file that does not exist is not seen; the scheduled full run is there for that.
"""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

REPO = Path(__file__).resolve().parents[1]
SHARED = Path("/mnt/project-files")
KEPT = 5    # passes remembered for each step, so that two branches do not forget each other's
# [WHY] Python lists these folders to find modules, and unittest to find one test. A step to which a new name there
# matters is a step_always of the gate.
SEARCHED = ("", "tests", "tools")


def memory():
    """The folder of the memory: $OBELISK_GATE_MEMORY, else the shared folder of a cloud project, else build/."""
    named = os.environ.get("OBELISK_GATE_MEMORY")
    if named:
        return Path(named)
    return (SHARED if SHARED.is_dir() and os.access(SHARED, os.W_OK) else REPO / "build") / "gate-memory"


def digest(data):
    return hashlib.sha256(data).hexdigest()[:20]


class Tree:
    """The files that git knows or would add, here and in the repositories beside this one, by their path from REPO."""

    def __init__(self):
        self.known = {}      # repository folder ("." or "../foundations") -> its files
        self.contents = {}

    def names(self, root):
        if root not in self.known:
            folder = REPO / root
            listed = subprocess.run(["git", "-C", str(folder), "ls-files", "-z", "--cached", "--others", "--exclude-standard"],
                                    capture_output=True).stdout if (folder / ".git").exists() else b""
            self.known[root] = {os.path.normpath(os.path.join(root, os.fsdecode(n))) for n in listed.split(b"\0") if n}
        return self.known[root]

    def root(self, name):
        parts = name.split("/")
        return "/".join(parts[:2]) if parts[0] == ".." else "."

    def has(self, name):
        return name in self.names(self.root(name))

    def content(self, name):
        if name not in self.contents:
            path = REPO / name
            self.contents[name] = digest(path.read_bytes()) if path.is_file() else "missing"
        return self.contents[name]

    def folder(self, name):
        """The names directly in a folder."""
        key = name + "/"
        if key not in self.contents:
            inside = "" if name == "." else key
            children = {n[len(inside):].split("/")[0] for n in self.names(self.root(name)) if n.startswith(inside)}
            self.contents[key] = digest("\0".join(sorted(children)).encode())
        return self.contents[key]


def blocks():
    """The text of each step in the gate, from the step before it, because its programs are written there."""
    text = (REPO / "tools/verify_pedestals.sh").read_text(encoding="utf-8")
    starts = [(m.start(), m.group(1)) for m in re.finditer(r'^ *(?:slice|step(?:_always)?) "(\w+)\. ', text, re.M)]
    ends = [s for s, _ in starts[1:]] + [len(text)]
    return {name: digest(text[starts[max(0, i - 1)][0]:ends[i]].encode()) for i, (_, name) in enumerate(starts)}


def versions():
    found = []
    for program in (["poly", "-v"], [sys.executable, "-V"]):
        try:
            found.append(subprocess.run(program, capture_output=True, text=True).stdout.strip())
        except OSError:
            found.append("none")
    return found


def passes(step):
    try:
        return json.loads((memory() / f"{step}.json").read_text())
    except (OSError, ValueError):
        return []


def holds(one, step, tree, texts, tools):
    return (one["tools"] == tools and one["text"] == texts.get(step, "")
            and all(tree.content(n) == h for n, h in one["files"].items())
            and all(tree.folder(n) == h for n, h in one["folders"].items()))


def write(path, text):
    # [WHY] Threads write the same file at the same time: a reader sees the old or the new one, never a half.
    path.parent.mkdir(parents=True, exist_ok=True)
    handle, name = tempfile.mkstemp(dir=path.parent, prefix=".new.")
    with os.fdopen(handle, "w", encoding="utf-8") as out:
        out.write(text)
    os.replace(name, path)


def plan(tmp):
    tree, texts, tools = Tree(), blocks(), versions()
    steps = [p.stem for p in memory().glob("*.json")]
    unchanged = [s for s in steps if any(holds(one, s, tree, texts, tools) for one in passes(s))]
    (tmp / "unchanged").write_text("".join(s + "\n" for s in sorted(unchanged)))
    # [WHY] A file that is edited while the gate runs must not be remembered with its new content.
    (tmp / "before.json").write_text(json.dumps({n: tree.content(n) for n in tree.names(".")}))


def reads(trace, whole=None):
    """(what each step opened: path -> was it written, the steps that passed); WHOLE: the trace is one step of this name."""
    label, opened, passed, early, half = {}, {}, set(), {}, {}
    if whole:
        opened[whole] = {}
    call = re.compile(r'openat\([^"]*"((?:[^"\\]|\\.)*)"(?:\.\.\.)?, ([A-Z_|]+)')
    child = re.compile(r"(?:clone3?|v?fork)(?:\(| resumed).* = (\d+)")
    result = re.compile(r" = \d+<(/.*)>$")

    def one(pid, text):
        step = label.get(pid)
        born = child.search(text)
        if born:
            new = born.group(1)
            label[new] = step
            for line in early.pop(new, ()):
                one(new, line)
            return
        found = call.search(text)
        if found and found.group(1).startswith("/obelisk-gate-mark/"):
            verb, name = found.group(1).split("/")[2:4]
            if verb == "begin":
                label[pid] = name
                opened.setdefault(name, {})
            else:
                passed.add(name)
                label[pid] = None    # what the gate does between two steps belongs to neither
            return
        if found:
            half[pid] = found.group(2)
        done = result.search(text)
        if done and pid in half and step:
            path = os.path.normpath(done.group(1))
            opened[step][path] = opened[step].get(path, False) or "O_WRONLY" in half[pid] or "O_RDWR" in half[pid]

    first = None
    with open(trace, encoding="utf-8", errors="replace") as lines:
        for line in lines:
            pid, _, text = line.rstrip("\n").partition(" ")
            text = text.lstrip()
            if first is None:
                first, label[pid] = pid, whole
            if text.startswith("+++"):
                label.pop(pid, None)    # the number may be given to another process
            elif pid in label or pid == first:
                one(pid, text)
            else:                       # a child can appear before its parent's clone has returned
                early.setdefault(pid, []).append(text)
    return opened, passed


def source(name):
    """[WHY] Python opens the compiled module instead of its source, when it has one; what it depends on is the source."""
    return re.sub(r"(^|/)__pycache__/([^/.]+)\.[^/]*\.pyc$", r"\1\2.py", name)


def used(opened, tree):
    """(files, folders) with their digests, of what one step opened: what git ignores or the step wrote is left out."""
    files, folders = {}, {}
    for path, written in opened.items():
        name = source(os.path.relpath(path, REPO))
        if written or name.startswith("../.."):
            continue
        if os.path.isdir(path):
            if name != ".." and not name.startswith("build/") and tree.names(tree.root(name)) and ".git" not in name.split("/") \
                    and (name if name != "." else "") not in SEARCHED:
                folders[name] = tree.folder(name)
        elif tree.has(name):
            files[name] = tree.content(name)
    return files, folders


def record(tmp, mode, reason):
    now = datetime.now(timezone.utc)
    commit = head()
    operations(tmp, mode, reason, now, commit)
    if not (tmp / "trace").is_file():
        return
    before = json.loads((tmp / "before.json").read_text())
    tree, texts, tools = Tree(), blocks(), versions()
    opened, passed = reads(tmp / "trace")
    for step in sorted(passed):
        files, folders = used(opened[step], tree)
        steady = all(name.startswith("..") or before.get(name) == content for name, content in files.items())
        if not files or not steady:
            continue
        new = {"commit": commit, "date": now.isoformat(timespec="seconds"), "tools": tools, "text": texts.get(step, ""),
               "files": files, "folders": folders}
        old = [p for p in passes(step) if any(p[k] != new[k] for k in ("tools", "text", "files", "folders"))]
        write(memory() / f"{step}.json", json.dumps([new, *old[:KEPT - 1]]) + "\n")


def operations_folder():
    """One file for each run: [WHY] the shared folder cannot append for two writers."""
    return memory().parent / "operations"


def head():
    return subprocess.run(["git", "-C", str(REPO), "rev-parse", "--short", "HEAD"], capture_output=True, text=True).stdout.strip()


def operations(tmp, mode, reason, now, commit):
    """One line for each step and test: date, commit, mode, name, seconds, result (tools/cost_page.py)."""
    rows = [line.split("\t") for line in (tmp / "progress.log").read_text().splitlines() if line.count("\t") == 2]
    for file in sorted(tmp.glob("*.result")):
        seconds, verdict = file.read_text().split()
        rows.append([file.stem, seconds, "PASS" if verdict == "ok" else "FAIL"])
    start = [now.isoformat(timespec="seconds"), commit, mode + (f" ({reason})" if reason else "")]
    text = "".join("\t".join([*start, *(" ".join(cell.split()) for cell in row)]) + "\n" for row in rows)
    write(operations_folder() / f"{now:%Y%m%d-%H%M%S}-{tmp.name}.tsv", text)


def main():
    command, tmp, *rest = sys.argv[1:]
    if command == "plan":
        plan(Path(tmp))
    elif command == "record":
        record(Path(tmp), rest[0], rest[1] if len(rest) > 1 else "")
    elif command == "operation":
        now = datetime.now(timezone.utc)
        write(operations_folder() / f"{now:%Y%m%d-%H%M%S-%f}.tsv",
              "\t".join([now.isoformat(timespec="seconds"), head(), tmp, *rest]) + "\n")
    else:
        print(__doc__, file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
