"""The verdicts of the type checker program/obt/obt_type_checker.ML on theory files (.obt)."""
import os
import sys
import tempfile
import time
from typing import List, Optional

from tools import theory_files
from tools.polyml import PROGRAM_DIR, run_polyml
from tools.sml_utils import sml_string


def obt_check(files: theory_files.Files, paths: List[str], timeout: int, heap: int = 1500) -> List[str]:
    """Checks theory files, each after those it uses (program/obt/obt_files.ML), in one process, and puts the verdicts in
    files.checked; the files whose check did not end, in the order in which they were tried.
    [WHY] Files that begin with the same used files share the check of their statements: 121 files of texts/ need 24 s for it
    alone when each starts anew. The limits hold for the whole process, so they are no wider for a file here than on its own."""
    paths = sorted(paths, key=files.closure)
    closures = [files.closure(path) for path in paths]
    # [WHY] A used file is read without its proofs, exactly as Files.key hashes it.
    numbers = {path: i for i, path in enumerate(dict.fromkeys(p for closure in closures for p in closure[:-1]))}
    own = {path: len(numbers) + i for i, path in enumerate(paths)}
    with tempfile.TemporaryDirectory() as tmp:
        def written(name, text):
            with open(os.path.join(tmp, name), "wb") as f:
                f.write(text)
            return sml_string(f.name)
        loads = [f"PolyML.use {written(os.path.basename(name), text)};" for name, text in zip(theory_files.CHECKER, files.checker)]
        texts = [written(f"{i}.obt", text.encode()) for i, text in enumerate(
            [*map(files.seen_by_users, numbers), *(files.texts[path] for path in map(os.path.realpath, paths))])]
        jobs = [f"({i}, {[numbers[p] for p in closure[:-1]]}, {own[paths[i]]})" for i, closure in enumerate(closures)]
        # [WHY] The verdicts go to a file, which holds those of the finished files also when the time or the memory ends.
        rc, out, err = run_polyml(f"""
        {" ".join(loads)}
        val texts = Vector.fromList (List.map (fn path => let val file = TextIO.openIn path in TextIO.inputAll file before TextIO.closeIn file end)
          [{", ".join(texts)}]);
        fun text i = Vector.sub (texts, i);
        val output = TextIO.openOut {written("verdicts", b"")};
        val started = ref (Time.now ());
        fun report (number, verdicts) =
          (List.app (fn {{ block, part, kind, problem }} =>
             TextIO.output (output, "VERDICT=" ^ String.toString (kind ^ "|" ^ block ^ "|" ^ part ^ "|" ^ getOpt (problem, "")) ^ "\\n")) verdicts;
           TextIO.output (output, "DONE=" ^ Int.toString number ^ "|" ^ Time.toString (Time.now () - !started) ^ "\\n");
           TextIO.flushOut output; started := Time.now ());
        val _ = ObtFiles.checkEach ObtFill.fill report (List.map (fn (i, used, own) => (i, List.map text used, text own)) [{", ".join(jobs)}]);
        """, timeout=timeout, heap=heap)
        with open(os.path.join(tmp, "verdicts"), encoding="utf-8") as f:
            lines = f.read().split("\n")[:-1]    # what stands after the last line end was not written completely
    blocks: List[dict] = []
    for line in lines:
        word, value = line.split("=", 1)
        if word == "VERDICT":
            kind, block, part, problem = value.split("|", 3)
            blocks.append({"block": block, "part": part, "kind": kind, "problem": problem or None})
        else:
            number, seconds = value.split("|")
            path = paths[int(number)]
            files.checked[path], files.seconds[path] = blocks, float(seconds)
            theory_files.remember(files.key(path), blocks)
            blocks = []
    left = [path for path in paths if path not in files.checked]
    if left and len(paths) == 1:    # of several files, each that is left is tried again
        sys.stderr.write(f"[COMPILE ERROR] the check did not end:\n{out[-3000:]}\n{err}\n")
    return left


def check_together(files: theory_files.Files, paths: List[str], timeout: int, heap: int = 1500) -> List[str]:
    """Checks what it can of the files in one process; the files to give it next.
    [WHY] The file at which the process stopped is left to a process of its own, with all of the time and the memory. If none was
    checked, the type checker may not even load, so the others are left too."""
    left = obt_check(files, paths, timeout, heap)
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
    remembered; `fresh`: only the verdicts of checks made with `files` count."""
    files = files or theory_files.Files()

    def refused(message):
        return [{"block": "file", "part": "use", "kind": "file", "problem": message}]
    try:
        order = files.closure(abs_path)
        together = unchecked(files, abs_path, fresh, recheck)
        while len(together) > 1:
            together = check_together(files, together, timeout, heap)
        for path in order:
            blocks = files.verdicts(path, fresh or recheck and path == order[-1])
            if blocks is None and path not in files.checked:
                start = time.monotonic()
                if obt_check(files, [path], timeout, heap):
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
    texts = [sml_string(files.texts[p]) for p in files.closure(abs_path)]
    loads = "\n".join(f"PolyML.use {sml_string(os.path.join(PROGRAM_DIR, 'obt', name))};"
                      for name in ("obt_type_checker.ML", "obt_files.ML", "obt_warnings.ML"))
    rc, out, err = run_polyml(f"""
    {loads}
    val _ = List.app (fn {{ block, problem }} => print ("OBT_WARNING=" ^ block ^ "|" ^ problem ^ "\\n"))
      (ObtWarnings.warnings ([{", ".join(texts[:-1])}], {texts[-1]}));
    """, timeout=timeout, heap=heap)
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
