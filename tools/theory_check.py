"""The verdicts of the type checker program/obt/obt_type_checker.ML on theory files (.obt)."""
import os
import sys
import tempfile
import time
from typing import List, Optional

from tools import theory_files, theory_states
from tools.polyml import PROGRAM_DIR, run_polyml
from tools.sml_utils import sml_string


def loading(files: theory_files.Files, state: Optional[str], folder: str) -> str:
    """Loads the type checker, and `obtKept`, what it knows of used files: from a saved state, else from the sources, and then it is nothing."""
    if state:
        return f"val _ = PolyML.SaveState.loadState {sml_string(state + '.state')};\n"
    copies = []
    for source, text in zip(theory_files.CHECKER, files.checker):
        copies.append(os.path.join(folder, os.path.basename(source)))
        with open(copies[-1], "wb") as f:
            f.write(text)
    return "".join(f"PolyML.use {sml_string(copy)};\n" for copy in copies) + "val obtKept : ObtFiles.Kept ref = ref [];\n"


def vector(folder: str, texts: List[str]) -> str:
    """Declares `text`, the texts by their numbers. Each is read from a file when it is asked for: a string of Standard ML would be longer and
    slower to compile, and all texts of many files together may not fit into the memory."""
    paths = [os.path.join(folder, f"{i}.obt") for i in range(len(texts))]
    for path, text in zip(paths, texts):
        with open(path, "wb") as f:
            f.write(text.encode())
    return f"""
        val paths = Vector.fromList [{", ".join(map(sml_string, paths))}];
        fun text i = let val file = TextIO.openIn (Vector.sub (paths, i)) in TextIO.inputAll file before TextIO.closeIn file end;"""


def obt_check(files: theory_files.Files, paths: List[str], timeout: int, heap: int = 1500, stored: bool = False,
              save: bool = False) -> List[str]:
    """Checks theory files, each after those it uses (program/obt/obt_files.ML), in one process, and puts the verdicts in
    files.checked; the files whose check did not end, in the order in which they were tried.
    stored: a saved state may be used (tools/theory_states.py); save: one is saved for the file that uses the most others, if it is worth it.
    [WHY] Files that begin with the same used files share the check of their statements: 121 files of texts/ need 24 s for it
    alone when each starts anew. The limits hold for the whole process, so they are no wider for a file here than on its own."""
    paths = sorted(paths, key=files.closure)
    closures = [files.closure(path) for path in paths]
    # [WHY] The used files are read exactly as Files.key hashes them: without proofs, and only what `path` names.
    given = [files.given(path) for path in paths]
    numbers = {text: i for i, text in enumerate(dict.fromkeys(text for texts in given for text in texts))}
    most = max(range(len(paths)), key=lambda i: len(closures[i]))
    used = given[most]
    state, known = theory_states.best(files, used) if stored else (None, 0)
    new = theory_states.new() if save and theory_states.size(used[known:]) >= theory_states.WORTH else None
    # [WHY] It is saved before the file is checked: then the next try is quick also when that check does not end.
    keep = f"""if number <> {most} then () else
          (obtKept := kept; PolyML.shareCommonData PolyML.rootFunction; PolyML.SaveState.saveState {sml_string(new + ".state")};
           TextIO.output (output, "SAVED=\\n"); TextIO.flushOut output) handle _ => ()""" if new else "()"
    with tempfile.TemporaryDirectory() as tmp:
        texts = [*numbers, *(files.texts[path] for path in map(os.path.realpath, paths))]
        verdicts = os.path.join(tmp, "verdicts")
        with open(verdicts, "wb"):
            pass
        jobs = [f"({i}, {[numbers[text] for text in texts_given]}, {len(numbers) + i})" for i, texts_given in enumerate(given)]
        # [WHY] The verdicts go to a file, which holds those of the finished files also when the time or the memory ends.
        rc, out, err = run_polyml(f"""
        {loading(files, state, tmp)}
        {vector(tmp, texts)}
        val output = TextIO.openOut {sml_string(verdicts)};
        val started = ref (Time.now ());
        fun report (number, verdicts) =
          (List.app (fn {{ block, part, kind, problem }} =>
             TextIO.output (output, "VERDICT=" ^ String.toString (kind ^ "|" ^ block ^ "|" ^ part ^ "|" ^ getOpt (problem, "")) ^ "\\n")) verdicts;
           TextIO.output (output, "DONE=" ^ Int.toString number ^ "|" ^ Time.toString (Time.now () - !started) ^ "\\n");
           TextIO.flushOut output; started := Time.now ());
        fun keep (number, kept) = {keep};
        val _ = ObtFiles.checkEach {{ fill = ObtFill.fill, saved = !obtKept, keep = keep, report = report }} (List.map (fn (i, used, own) => (i, List.map text used, text own)) [{", ".join(jobs)}]);
        """, timeout=timeout, heap=heap)
        with open(verdicts, encoding="utf-8") as f:
            lines = f.read().split("\n")[:-1]    # what stands after the last line end was not written completely
    if new and "SAVED=" in lines:
        theory_states.add(files, new, used)
    if state and not lines and rc not in (0, 124):    # Poly/ML could not open the state
        theory_states.forget(state)
        return obt_check(files, paths, timeout, heap, stored, save)
    blocks: List[dict] = []
    again = []
    for line in lines:
        word, value = line.split("=", 1)
        if word == "VERDICT":
            kind, block, part, problem = value.split("|", 3)
            blocks.append({"block": block, "part": part, "kind": kind, "problem": problem or None})
        elif word == "DONE":
            number, seconds = value.split("|")
            path = paths[int(number)]
            if any(files.left_out[os.path.realpath(path)] & theory_files.words(b["problem"]) for b in blocks if b["problem"]):
                again.append(path)    # the type checker misses a statement that was left out
            else:
                files.checked[path], files.seconds[path] = blocks, float(seconds)
                theory_files.remember(files.key(path), blocks)
            blocks = []
    if again:
        for path in again:
            files.give_all(os.path.realpath(path))
        obt_check(files, again, timeout, heap, stored, save)
    left = [path for path in paths if path not in files.checked]
    if left and len(paths) == 1:    # of several files, each that is left is tried again
        sys.stderr.write(f"[COMPILE ERROR] the check did not end:\n{out[-3000:]}\n{err}\n")
    return left


def check_together(files: theory_files.Files, paths: List[str], timeout: int, heap: int = 1500, **options: bool) -> List[str]:
    """Checks what it can of the files in one process; the files to give it next.
    [WHY] The file at which the process stopped is left to a process of its own, with all of the time and the memory. If none was
    checked, the type checker may not even load, so the others are left too."""
    left = obt_check(files, paths, timeout, heap, **options)
    alone = left if len(left) == len(paths) else left[:1]
    files.alone.update(alone)
    return left[len(alone):]


def unchecked(files: theory_files.Files, path: str, fresh: bool, recheck: bool = False) -> List[str]:
    """The file and the files it uses, as far as they need a check and may share a process; options as in obt_verdicts."""
    order = files.closure(path)
    return [p for p in order if p not in files.alone and files.verdicts(p, fresh or recheck and p == order[-1]) is None]


def obt_verdicts(abs_path: str, timeout: int = 110, heap: int = 1500, fresh: bool = False,
                 files: Optional[theory_files.Files] = None, recheck: bool = True) -> Optional[List[dict]]:
    """The verdict on each block of a theory file; None if a check did not end. The files it uses are
    checked first, unless their verdicts are remembered; `recheck`: the file itself is checked, even if its verdict is
    remembered; `fresh`: only the verdicts of checks made with `files` count, and no saved state."""
    files = files or theory_files.Files(stored=not fresh)
    states = {"stored": files.stored and not fresh, "save": files.stored and not fresh and recheck}

    def refused(message):
        return [{"block": "file", "part": "use", "kind": "file", "problem": message}]
    try:
        order = files.closure(abs_path)
        together = unchecked(files, abs_path, fresh, recheck)
        while len(together) > 1:
            together = check_together(files, together, timeout, heap, **states)
        for path in order:
            blocks = files.verdicts(path, fresh or recheck and path == order[-1])
            if blocks is None and path not in files.checked:
                start = time.monotonic()
                if obt_check(files, [path], timeout, heap, **states):
                    files.checked[path], files.seconds[path] = None, time.monotonic() - start
                blocks = files.checked[path]
            if blocks is None:
                sys.stderr.write(f"'{path}' was not checked\n")
                return None
            failed = [b for b in blocks if b["problem"]]
            if failed and path != order[-1]:
                return refused(f"it uses {os.path.relpath(path, os.path.dirname(order[-1]))}, where {failed[0]['block']} is rejected: {failed[0]['problem']}")
        return blocks
    except theory_files.UseError as e:
        return refused(str(e))


def obt_warnings(abs_path: str, files: theory_files.Files, timeout: int = 110, heap: int = 1500) -> List[dict]:
    """The warnings of program/obt/obt_warnings.ML on a theory file that the type checker accepts; `files` has read it.
    [WHY] They are no verdict: if they cannot be made, stderr says so and the verdict stays."""
    order = files.closure(abs_path)
    state, _ = theory_states.best(files, files.given(abs_path)) if files.stored else (None, 0)
    with tempfile.TemporaryDirectory() as tmp:
        rc, out, err = run_polyml(f"""
        {loading(files, state, tmp)}
        {vector(tmp, [*files.given(abs_path), files.texts[order[-1]]])}
        PolyML.use {sml_string(os.path.join(PROGRAM_DIR, "obt", "obt_warnings.ML"))};
        val _ = List.app (fn {{ block, problem }} => print ("OBT_WARNING=" ^ block ^ "|" ^ problem ^ "\\n"))
          (ObtWarnings.warnings (ObtFiles.useFiles [!obtKept] (List.tabulate ({len(order) - 1}, text)), text {len(order) - 1}));
        """, timeout=timeout, heap=heap)
    if rc not in (0, 124) and state:
        theory_states.forget(state)
        return obt_warnings(abs_path, files, timeout, heap)
    if rc != 0:
        sys.stderr.write(f"'{abs_path}' was not searched for missing cases and rules that disagree:\n{out[-1000:]}\n{err}\n")
        return []
    found = [line.split("=", 1)[1].split("|", 1) for line in out.splitlines() if line.startswith("OBT_WARNING=")]
    return [{"block": block, "problem": problem} for block, problem in found]


def obt_termination(abs_path: str, files: theory_files.Files, timeout: int = 110, heap: int = 1500) -> Optional[List[dict]]:
    """For each function of a theory file that the type checker accepts, the answer of the termination checker
    program/obt/obt_termination.ML: terminates, not known (with the reason) or assumed. None if it could not run."""
    texts = [sml_string(files.texts[p]) for p in files.closure(abs_path)]
    loads = "\n".join(f"PolyML.use {sml_string(os.path.join(PROGRAM_DIR, 'obt', name))};"
                      for name in ("obt_type_checker.ML", "obt_files.ML", "obt_termination.ML"))
    rc, out, err = run_polyml(f"""
    {loads}
    val _ = List.app (fn (f, answer) => print ("OBT_TERMINATION=" ^ f ^ "|" ^
        (case answer of ObtTermination.Ends => "terminates|" | ObtTermination.Assumed => "assumed|"
                      | ObtTermination.NotKnown reason => "not known|" ^ reason) ^ "\\n"))
      (ObtTermination.check ([{", ".join(texts[:-1])}], {texts[-1]}));
    print "OBT_TERMINATION_DONE\\n";
    """, timeout=timeout, heap=heap)
    if rc != 0 or "OBT_TERMINATION_DONE" not in out.splitlines():
        sys.stderr.write(f"the termination checker did not finish on '{abs_path}':\n{out[-1000:]}\n{err}\n")
        return None
    found = [line.split("=", 1)[1].split("|", 2) for line in out.splitlines() if line.startswith("OBT_TERMINATION=")]
    return [{"function": name, "answer": answer, "reason": reason} for name, answer, reason in found]
