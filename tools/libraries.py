#!/usr/bin/env python3
"""Check the libraries of a system, only those that a change can affect.

    python3 tools/libraries.py check SYSTEM [FILE...]   checks the libraries that have not passed as they are now; those
                                                        named, always. FILE: mktds/mktds_deduction.ML or mktds_deduction
    python3 tools/libraries.py try SYSTEM FILE...       checks these and what they use, and not the libraries that use them: quick, for
                                                        work on a proof, and no replacement for check
    python3 tools/libraries.py run SYSTEM FILE.ML...    the same, then loads all libraries, what follows them, and these files (tests)
    python3 tools/libraries.py list SYSTEM              each library with those that it uses, and whether it has passed

SYSTEM is mktds or mktd1. A library is a file of program/ that names at its beginning the libraries that it needs,
`use "mktds/mktds_deduction.ML";` (program/shared/libs/libraries.ML). A library is checked by loading it: each theorem is made by the pedestal.

A library that passed is remembered under a hash (its key) of all that decides it: its text without comments, the other
files that it names, what the libraries that it uses give it, the files loaded before all libraries, this program and
Poly/ML. So a changed library and all that use it, also through others, are checked again, each once, and nothing else.
To load them without what they use, states of Poly/ML are kept in build/libraries/ with the keys of the libraries in them.
OBELISK_LIBRARIES_AGAIN=1 neither trusts the memory nor loads a state: the runs of the gate that skip nothing set it.

[WHY] What a .mktd1 or .mktds file gives is its text without the proofs: a user sees only the statements, so a new
proof of an old statement does not make the users run again. A library in Standard ML gives functions too, and no hash of
its theorems shows that a function still does the same; there every change counts.
[WHY] One use in .mktds files does need the proof: a scheme that uses a scheme runs its proof again (MKTDSSchemes.instance).
"""
import fcntl
import functools
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

REPO = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO))
from tools import step_memory                          # noqa: E402
from tools.program_inventory import strip_comments     # noqa: E402
from tools.sml_utils import sml_string                 # noqa: E402

SYSTEMS = {
    # top: the file that uses every library; before: loaded before all libraries; after: what TOP loads and is no library;
    # minheap: megabytes that Poly/ML takes at once ([WHY] a small heap is collected again and again: 35 s for the first 36 libraries, not 26);
    # save: a state is saved after so many seconds of work; kept: so many states
    "mktds": {"top": "mktds/mktds_all.ML", "before": "shared/libs/000_use_all_libs.ML", "minheap": 1200, "save": 3, "kept": 12,       # 16 MB each
              "reader": "mktds/mktds_theory_files.ML"},
    # [WHY] OBELISK_CHECK_UPTO=nothing: all.ML then stops before the library. def_generators_apply.ML looks at every
    # definition, and the entries at every theorem, so they come after all libraries, with the command run.
    "mktd1": {"top": "mktd1/library/foundations.ML", "before": "mktd1/main/all.ML", "save": 40, "kept": 5,             # 350 MB each
              "reader": "mktd1/theories/mktd1_reader.ML",
              "after": ["mktd1/library/def_generators_apply.ML", "mktd1/library/entries.ML", "mktd1/library/entry_proofs.ML",
                        "mktd1/library/demo_examples.ML"],
              "environment": {"OBELISK_CHECK_UPTO": "nothing", "OBELISK_ALL_CONGRUENCE": "1"}, "then": "val () = CheckSelection.passedUpto := false;"},
}
# A library that looks into the proofs of others depends on them, not on the statements alone.
READS_PROOFS = re.compile(r"\b(PThm_prf|axioms_used|defs_used|principles_used|scheme_proof|file_with_proofs)\b")
TEXTS = (".mktd1", ".mktds")          # libraries that are no Standard ML
PROVED = ("lemma", "theorem", "scheme")


class Wrong(Exception):
    """A fault that needs no Poly/ML to be seen."""


def digest(*parts):
    h = hashlib.sha256()
    for part in parts:
        data = part if isinstance(part, bytes) else str(part).encode()
        h.update(b"%d:" % len(data) + data)
    return h.hexdigest()[:24]


def parts(text):
    """(piece of the text, the word that begins its declaration if the piece belongs to the proof, else None). A proof ends with the `;`
    after its `qed`: a .mktds file names the last step between them."""
    kind, depth, begins, ended = None, 0, True, False
    for piece in re.split(r"""("[^"\n]*"|(?<![\w'-])(?:proof|qed)(?![\w'-])|;)""", text):
        if begins and piece.strip():
            kind, begins = piece.split()[0], False
        inside = ended and piece != ";"
        if depth or (piece == "proof" and kind in PROVED and not ended):
            inside = True
            depth += {"proof": 1, "qed": -1}.get(piece, 0)
            ended = depth == 0
        elif piece == ";":
            begins, ended = True, False
        yield piece, kind if inside else None


def statements(text):
    """A .mktd1 or .mktds file without the proofs of its lemmas, theorems and schemes."""
    return "".join(piece for piece, proof in parts(text) if not proof)


def without_strings(text):
    return re.sub(r'"[^"\n]*"', '""', text)


def reads_proofs(file, code):
    if file.endswith(".mktds"):
        return bool(re.search(r"=\s*scheme\b", without_strings("".join(piece for piece, proof in parts(code) if proof == "scheme"))))
    return bool(READS_PROOFS.search(code))


class System:
    def __init__(self, name, program=REPO / "program", settings=None):
        self.name, self.program, self.settings = name, Path(program), settings or SYSTEMS[name]
        self.top, self.before = self.settings["top"], self.settings["before"]
        self.after = self.settings.get("after", [])
        self.code = functools.lru_cache(None)(self.read)
        self.order = []             # every library after those that it uses
        self.uses = {}
        self.visit(self.top, [])
        self.order.remove(self.top)
        del self.uses[self.top]
        self.declared()
        poly = shutil.which("poly")
        if not poly:
            raise Wrong("Poly/ML is missing: nothing was checked")
        # [WHY] A new library is a new line in TOP, and changes nothing for the others.
        top_text = re.sub(self.USE, "", self.code(self.top), flags=re.M)
        common = digest(subprocess.run([poly, "-v"], capture_output=True).stdout, Path(poly).read_bytes(), Path(__file__).read_bytes(),
                        json.dumps(self.settings), top_text, *self.texts(self.before))
        self.keys, self.gives, self.full = {}, {}, {}     # what decides that it passes; what its users see; all that it is made of
        for f in self.order:
            texts, uses = list(self.texts(f)), sorted(self.uses[f])
            self.full[f] = digest(common, *texts, *(self.full[u] for u in uses))
            seen = self.full if reads_proofs(f, self.code(f)) else self.gives
            self.keys[f] = digest(common, "key", *texts, *(seen[u] for u in uses))
            self.gives[f] = digest(common, f, statements(self.code(f)), *(self.gives[u] for u in uses)) if f.endswith(TEXTS) else self.keys[f]

    # `use "x.ML";` at the beginning of a line; foundations.ML says CheckSelection.useIfNeeded or readTheoryIfNeeded
    USE = r'^(?:val _ = CheckSelection\.(?:use|readTheory)IfNeeded|use)\s+"([^"]+)"'

    def read(self, file):
        text = (self.program / file).read_text(encoding="utf-8")
        if file.endswith(TEXTS):
            return re.sub(r'("[^"]*")|#[^\n]*', lambda m: m.group(1) or "", text)
        return strip_comments(text)

    def visit(self, file, path):
        if file in path:
            raise Wrong("circular use: " + " uses ".join([*path[path.index(file):], file]))
        if file in self.uses:
            return
        if not (self.program / file).is_file():
            raise Wrong(f"{path[-1]} uses {file}, which does not exist")
        # in a .mktds file only a library stands in a string after the word use
        used = [u for u in re.findall(r'\buse\s+"([^"]+)"' if file.endswith(".mktds") else self.USE, self.code(file), re.M) if u not in self.after]
        # [WHY] A text file needs its reader and does not say so. Without this line a changed reader was loaded after the
        # .mktd1 files that had passed before.
        if file.endswith(TEXTS) and "reader" in self.settings:
            used = [self.settings["reader"], *used]
        for u in used:
            self.visit(u, [*path, file])
        self.uses[file] = used
        self.order.append(file)

    def named(self, file):
        """The files, other than libraries, that a file names in a string, such as library.mktds; and those that they name."""
        found, todo = [], [file]
        while todo:
            for n in re.findall(r'"([\w./-]+\.\w+)"', self.code(todo.pop())):
                if n not in self.uses and n not in found and n != self.top and n not in self.after and (self.program / n).is_file():
                    found.append(n)
                    if n.endswith(".ML"):
                        todo.append(n)
        return found

    def texts(self, file):
        for f in [file, *self.named(file)]:
            yield f
            yield self.code(f) if f.endswith((".ML", *TEXTS)) else (self.program / f).read_bytes()

    def closure(self, files):
        """The files and all that they use."""
        found = set()
        for f in reversed(self.order):
            if f in files or f in found:
                found.update([f], self.uses[f])
        return found

    def declared(self):
        """[WHY] A library that forgets a `use` would pass or fail by what happens to be loaded before it."""
        home = {}      # structures, and the theorems of text files: Standard ML names one in a string that holds nothing else
        symbols, faults = {}, []       # symbols: what .mktds files find by its name alone
        for f in self.order:
            for part in [f, *(n for n in self.named(f) if n.endswith(".ML"))]:
                code = self.code(part)
                kind = "lemma|definition|rule" if part.endswith(".mktd1") else "scheme|theorem" if part.endswith(".mktds") else "structure|signature|functor"
                for s in re.findall(rf"^(?:{kind})\s+([\w']+)", code, re.M):
                    if home.setdefault((s, part.endswith(TEXTS)), f) != f and part.endswith(".mktds"):
                        faults.append(f"{home[s, True]} and {f} both have a theorem or scheme {s}")
                # a definition of MKTDS: in Standard ML ("name", ["a", ...], body) or ("name", [], body), after define_form or define_term
                for s in (re.findall(r"^definition\s+([\w']+)", code, re.M) if part.endswith(".mktds") else
                          re.findall(r"""\("([A-Za-z][\w']{2,})",\s*\[["\]]""", code) if re.search(r"\bdefine_(?:form|term)\b", code) else []):
                    symbols.setdefault(s, f)
                if part.endswith(".ML"):
                    for s in re.findall(r"""\bMKTDSTheoryFiles\.give\s*\("([\w']+)",""", code):
                        home.setdefault((s, True), f)
        for f in self.order:
            if f.endswith(".mktds"):
                text = without_strings(self.code(f))
                seen = self.closure([f])
                named = [(home.get((s, True)), s) for s in re.findall(r"=\s*(?:scheme|theorem)\s+([\w']+)", text)]
                named += [(symbols.get(s), s) for s in re.findall(r"[A-Za-z][\w']*", text)]
                faults += [f"{f} names {s} and does not use {there}" for there, s in sorted({n for n in named if n[0] and n[0] not in seen})]
                continue
            code, seen = self.code(f), self.closure([f])
            own = set(re.findall(r"\b(?:structure|signature|functor)\s+([\w']+)", code))
            # [WHY] In MKTDS other tables have the same names in strings, such as the rules of a coded theory; so only a string after one of these functions counts.
            string = r'\b(?:theorem|scheme|scheme_proof)\s+"(\w+)"' if self.name == "mktds" else r'"(\w+)"'
            theorems = {(w, True) for w in re.findall(r"[A-Za-z][\w']*" if f.endswith(".mktd1") else string, code)}
            words = set() if f.endswith(".mktd1") else set(re.findall(r"[A-Za-z][\w']*", re.sub(r'"(?:[^"\\]|\\.)*"', '""', code)))
            faults += [f"{f} names {n[0]} and does not use {home[n]}"
                       for n in sorted((theorems | {(w, False) for w in words - own}) & set(home)) if home[n] not in seen]
        if faults:
            raise Wrong("\n".join(faults))

    def find(self, name):
        hits = [f for f in self.order if name in (f, Path(f).stem, Path(f).name, "program/" + f)]
        if len(hits) != 1:
            raise Wrong(f"{name} is no library of {self.name}; a new one gets its line in {self.top}")
        return hits[0]


class Checker:
    def __init__(self, system, memory=None, build=REPO / "build/libraries"):
        self.system, self.build = system, Path(build)
        self.memory = Path(memory or step_memory.memory() / "libraries")
        self.again = bool(os.environ.get("OBELISK_LIBRARIES_AGAIN"))

    def passed(self, file):
        return not self.again and (self.memory / f"{self.system.keys[file]}.json").is_file()

    def states(self):
        found = []
        for info in self.build.glob(f"{self.system.name}.*.json"):
            state = info.with_suffix(".state")
            if state.is_file():
                found.append((state, json.loads(info.read_text())))
        return sorted(found, key=lambda s: s[0].stat().st_mtime, reverse=True)

    def seconds(self, file):
        """How long the library took when it passed."""
        try:
            return json.loads((self.memory / f"{self.system.keys[file]}.json").read_text())["seconds"] + 0.01
        except (OSError, ValueError):
            return 1

    def best_state(self, needed, stale):
        """The state that saves the most time; its libraries are unchanged, and none is to be checked now.
        [WHY] It may hold libraries that are not needed. Should a library use one of them without saying so, then `check` can miss a
        change, but `run`, which the gate calls, cannot: each state with that library also holds the other one, as it was."""
        fit = [s for s in self.states() if not self.again
               and all(f not in stale and self.system.full.get(f) == k for f, k in s[1].items())]
        return max(fit, key=lambda s: sum(self.seconds(f) for f in s[1] if f in needed), default=(None, {}))

    def work(self, forced=(), files=(), only=False):
        """(loads, stale): what to load, in order; the libraries to check come last, so that a state without them is saved.
        only: the forced libraries and what they use, and no other."""
        s = self.system
        within = s.closure(forced) if only else s.order
        stale = {f for f in within if f in forced or not self.passed(f)}
        needed = set(s.order) if files else s.closure(stale)
        state, inside = self.best_state(needed, stale)
        left = [f for f in s.order if f in needed and f not in inside]
        # A user of a forced library that has passed itself is no part of the check, but may be needed for the files.
        behind = {f for f in left if s.closure([f]) & stale}
        return state, inside, [f for f in left if f not in behind] + [f for f in left if f in behind], stale

    def run(self, forced=(), files=(), timeout=1800, only=False):
        self.build.mkdir(parents=True, exist_ok=True)
        with open(self.build / "lock", "w") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            return self.locked(forced, files, timeout, only)

    def locked(self, forced, files, timeout, only=False):
        s = self.system
        state, inside, loads, stale = self.work(forced, files, only)
        names = [Path(f).stem for f in s.order if f in stale]
        if only:
            open_users = [f for f in s.order if f not in s.closure(forced) and s.closure([f]) & set(forced) and not self.passed(f)]
            print(f"{s.name}: a try, no replacement for `check`: it leaves out {len(open_users)} libraries that use these and have not passed as they are now"
                  f"; to load and check: {' '.join(names)}", flush=True)
        else:
            print(f"{s.name}: {len(s.order) - len(stale)} of {len(s.order)} libraries are unchanged since they passed; to check: "
                  + (" ".join(names[:12]) or "none") + (f" and {len(names) - 12} more" if len(names) > 12 else ""), flush=True)
        if not loads and not files:
            return 0
        if state:
            os.utime(state)
        for old in self.build.glob(f"{s.name}.new.*"):
            old.unlink()
        new = self.build / f"{s.name}.new"
        report, script, log = (Path(f"{new}.{e}") for e in ("report", "ML", "log"))
        border = next((i for i, f in enumerate(loads) if f in stale), len(loads))     # save before the first library to check
        save = float(s.settings.get("save", 3))
        script.write_text(
            (f"val () = PolyML.SaveState.loadState {sml_string(str(state))};" if state else
             f"val () = PolyML.print_depth 0;\nval () = PolyML.use {sml_string(s.before)};\n"
             "val use = Libraries.load;\n" + s.settings.get("then", "")) + f"""
local
  val report = TextIO.openOut {sml_string(str(report))}
  fun tell line = (TextIO.output (report, line ^ "\\n"); TextIO.flushOut report)
  val unsaved = ref Time.zeroTime
  fun save i = (PolyML.shareCommonData PolyML.rootFunction;
                PolyML.SaveState.saveState ({sml_string(str(new))} ^ "." ^ Int.toString i ^ ".state");
                tell ("saved " ^ Int.toString i); unsaved := Time.zeroTime)
  fun load (file, (i, keep)) =
    let val start = Time.now ()
        val () = if keep andalso Time.toReal (!unsaved) > {save / 4} then save i else ()
        val () = Libraries.load file
        val spent = Time.- (Time.now (), start)
    in tell ("passed " ^ file ^ " " ^ Time.fmt 1 spent); unsaved := Time.+ (!unsaved, spent);
       if Time.toReal (!unsaved) >= {save} then save (i + 1) else () end
in
  val () = (List.app load [{", ".join(f"({sml_string(f)}, ({i}, {'true' if i == border else 'false'}))" for i, f in enumerate(loads))}];
            if Time.toReal (!unsaved) > {save / 4} then save {len(loads)} else ();
            List.app PolyML.use [{", ".join(sml_string(str(f)) for f in files)}];
            tell "end"; TextIO.closeOut report; OS.Process.exit OS.Process.success)
    handle e => (print ("\\nstopped: " ^ exnMessage e ^ "\\n"); OS.Process.exit OS.Process.failure)
end;
""")
        report.write_text("")
        env = {k: v for k, v in os.environ.items() if not k.startswith("OBELISK_")} | s.settings.get("environment", {})
        with open(log, "w") as out:
            try:
                code = subprocess.run(["poly", "-q", "--error-exit", "--minheap", str(s.settings.get("minheap", 100)), "--maxheap", "3300", "--use", str(script)], cwd=s.program, env=env,
                                      stdin=subprocess.DEVNULL, stdout=out, stderr=subprocess.STDOUT, timeout=timeout).returncode
            except subprocess.TimeoutExpired:
                code = f"none after {timeout} s"
        lines = [line.split() for line in report.read_text().splitlines()]
        done = {line[1]: line[2] for line in lines if line[0] == "passed"}
        # [WHY] A file that was edited meanwhile must not be remembered with its new text.
        if System(s.name, s.program, s.settings).full != s.full:
            print("the libraries changed during the check: start it again")
            return 1
        for f in loads:
            if f in done:
                step_memory.write(self.memory / f"{s.keys[f]}.json", json.dumps({"library": f, "seconds": float(done[f])}) + "\n")
        for line in lines:
            if line[0] == "saved":
                content = [*inside, *loads[:int(line[1])]]
                name = self.build / f"{s.name}.{digest(*sorted(s.full[f] for f in content))}"
                os.replace(f"{new}.{line[1]}.state", f"{name}.state")
                step_memory.write(Path(f"{name}.json"), json.dumps({f: s.full[f] for f in content}))
        for state, _ in self.states()[s.settings.get("kept", 12):]:
            state.unlink()
            state.with_suffix(".json").unlink()
        for f in loads:
            if f in done and (f in stale or float(done[f]) >= 1):
                print(f"  {done[f]:>6} s  {'passed' if f in stale else 'loaded'}  {f}")
        text = log.read_text(errors="replace")
        if code == 0 and ["end"] in lines:
            if files:
                print(text)
            return 0
        failed = next((f for f in loads if f not in done), "the files after the libraries")
        print(f"FAILED (exit {code}): {failed}\n" + "\n".join(text.splitlines()[-25:]))
        return 1


def main(arguments):
    if len(arguments) < 2 or arguments[0] not in ("check", "try", "run", "list") or arguments[1] not in SYSTEMS \
            or (arguments[0] in ("run", "try")) > (len(arguments) > 2):
        print(__doc__, file=sys.stderr)
        return 2
    command, name, *rest = arguments
    try:
        system = System(name)
        checker = Checker(system)
        if command == "list":
            for f in system.order:
                print(f"{'passed ' if checker.passed(f) else 'changed'}  {f}" + "".join(f"\n             use {u}" for u in system.uses[f]))
            return 0
        if command == "run":
            return checker.run(files=[*system.after, *(Path(f).resolve() for f in rest)])
        return checker.run(forced=[system.find(f) for f in rest], only=command == "try")
    except Wrong as fault:
        print(f"FAILED: {fault}")
        return 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
