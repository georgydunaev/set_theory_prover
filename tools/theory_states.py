"""Saved states of the type checker of theory files: what it knows after the files that a file uses, so that it reads them once.

A state is a file of Poly/ML in build/obt_states/. It holds the loaded type checker and, in `obtKept`, the used texts with the theory
after each of them (ObtFiles.Kept). tools/theory_check.py makes and uses it; nobody has to look after it.

[WHY] A verdict that is made with a state must be the one that a check without it gives. So:
- a state is used only for the same type checker, the same program that runs it and the same version of Poly/ML (`Files.system`);
- ObtFiles.useFiles compares the texts in the state with those of now, and takes over only what stands after equal texts. The hashes
  beside the state only choose the best one; a wrong choice costs time and no correctness;
- the checksum is compared before each use, so a damaged or altered file is thrown away. It is no signature, as for the verdicts
  (decision systems/signed-verdicts): whoever changes both files on purpose can deceive the checker;
- `./obelisk compile --fresh` and the complete check of the texts use no state.
"""
import hashlib
import json
import os
import secrets
import sys
import time

from tools import theory_files

STORE = os.path.join(theory_files.REPO, "build", "obt_states")
KEPT = 8            # states; 20 to 100 MB each
WORTH = 500_000     # characters of used texts, about one second of checking; below it a state saves nothing


def digest(data):
    return hashlib.sha256(data).hexdigest()


def system(files):
    return digest(b"".join(len(part).to_bytes(8, "big") + part for part in files.system))


def listed():
    """(the path without its ending, its description) of each state, the last used first"""
    found = []
    try:
        names = os.listdir(STORE)
    except OSError:
        return []
    for name in names:
        if name.endswith(".json"):
            path = os.path.join(STORE, name)
            try:
                with open(path, encoding="utf-8") as f:
                    about = json.load(f)
                found.append((os.path.getmtime(path), path[:-5], about))
            except (OSError, ValueError):    # another process has removed it, or it is damaged
                continue
    return [(path, about) for _, path, about in sorted(found, key=lambda s: s[0], reverse=True)]


def forget(path):
    for end in (".json", ".state"):
        try:
            os.unlink(path + end)
        except OSError:
            pass


def size(files, used):
    return sum(len(files.seen_by_users(p)) for p in used)


def best(files, used):
    """(the state that knows most of the files `used`, in their order; how many it knows), or (None, 0)."""
    wanted, mine = [files.seen_digest(p) for p in used], system(files)
    choice = (None, 0)
    for path, about in listed():
        if about["system"] == mine:
            n = next((i for i, (a, b) in enumerate(zip(wanted, about["used"])) if a != b), min(len(wanted), len(about["used"])))
            if n > choice[1]:
                choice = (path, n, about["sha256"])
    if choice[0] is None or size(files, used[:choice[1]]) < WORTH:
        return None, 0
    path, n, expected = choice
    try:
        with open(path + ".state", "rb") as f:
            same = hashlib.file_digest(f, "sha256").hexdigest() == expected
        os.utime(path + ".json")
    except OSError:
        same = False
    if not same:
        sys.stderr.write(f"The saved state {os.path.relpath(path, theory_files.REPO)} is damaged or was altered; it is deleted and not used.\n")
        forget(path)
        return best(files, used)
    return path, n


def new():
    os.makedirs(STORE, exist_ok=True)
    return os.path.join(STORE, secrets.token_hex(8))


def add(files, path, used):
    """Describes the state that Poly/ML has written at `path`, and removes the states that are not needed any more."""
    with open(path + ".state", "rb") as f:
        checksum = hashlib.file_digest(f, "sha256").hexdigest()
    about = {"system": system(files), "used": [files.seen_digest(p) for p in used], "sha256": checksum}
    with open(path + ".part", "w", encoding="utf-8") as f:
        json.dump(about, f)
    os.replace(path + ".part", path + ".json")
    others = [(p, a) for p, a in listed() if p != path]
    old = [p for p, a in others if a["system"] != about["system"] or a["used"] == about["used"][:len(a["used"])]]
    for p in old + [p for p, _ in others if p not in old][KEPT - 1:]:
        forget(p)
    for name in os.listdir(STORE):    # what a stopped process has left
        path = os.path.join(STORE, name)
        if not name.endswith(".json") and not os.path.exists(os.path.splitext(path)[0] + ".json") and time.time() - os.path.getmtime(path) > 3600:
            os.unlink(path)
