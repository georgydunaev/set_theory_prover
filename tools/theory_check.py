"""The verdicts of the type checker program/obt/obt_type_checker.ML on theory files (.obt)."""
import os
import sys
import tempfile
from typing import List, Optional

from tools import theory_files
from tools.polyml import PROGRAM_DIR, run_polyml
from tools.sml_utils import sml_string


def obt_check(texts: List[str], timeout: int, heap: int = 1500) -> Optional[List[dict]]:
    """The verdicts of program/obt/obt_files.ML on the last of the texts, after those it uses; None if the check did not end."""
    with tempfile.TemporaryDirectory() as tmp:
        paths = []
        for i, text in enumerate(texts):
            paths.append(os.path.join(tmp, f"{i}.obt"))
            with open(paths[-1], "w", encoding="utf-8") as f:
                f.write(text)
        rc, out, err = run_polyml(f"""
        PolyML.use {sml_string(os.path.join(PROGRAM_DIR, "obt/obt_type_checker.ML"))};
        PolyML.use {sml_string(os.path.join(PROGRAM_DIR, "obt/obt_files.ML"))};
        val verdicts =
          let fun text path = let val file = TextIO.openIn path in TextIO.inputAll file before TextIO.closeIn file end
          in ObtFiles.check (List.map text [{", ".join(sml_string(p) for p in paths[:-1])}], text {sml_string(paths[-1])}) end
          handle ObtTypeChecker.ObtError m => [{{ block = "file", part = "syntax", kind = "file", problem = SOME m }}];
        val _ = List.app (fn {{ block, part, kind, problem }} =>
          print ("OBT_VERDICT=" ^ String.toString (kind ^ "|" ^ block ^ "|" ^ part ^ "|" ^ getOpt (problem, "")) ^ "\\n")) verdicts;
        print "OBT_DONE\\n";
        """, timeout=timeout, heap=heap)
    lines = out.splitlines()
    if rc != 0 or "OBT_DONE" not in lines:
        sys.stderr.write(f"[COMPILE ERROR] the check did not end:\n{out[-3000:]}\n{err}\n")
        return None
    blocks = []
    for line in lines:
        if line.startswith("OBT_VERDICT="):
            kind, block, part, problem = line.split("=", 1)[1].split("|", 3)
            blocks.append({"block": block, "part": part, "kind": kind, "problem": problem or None})
    return blocks


def obt_verdicts(abs_path: str, timeout: int = 110, heap: int = 1500, fresh: bool = False,
                 files: Optional[theory_files.Files] = None, recheck: bool = True) -> Optional[List[dict]]:
    """The verdict on each block of a theory file; None if a check did not end. The files it uses are
    checked first, unless their verdicts are remembered; `recheck`: the file itself is checked in any case;
    `fresh`: only the verdicts that `files` has seen checked count."""
    files = files or theory_files.Files()

    def refused(message):
        return [{"block": "file", "part": "use", "kind": "file", "problem": message}]
    try:
        order = files.closure(abs_path)
        for path in order:
            key = files.key(path)
            again = key not in files.checked if fresh else recheck and path == order[-1]
            blocks = None if again else theory_files.remembered(key)
            if blocks is None:
                blocks = obt_check([files.texts[p] for p in files.closure(path)], timeout, heap)
                if blocks is None:
                    sys.stderr.write(f"'{path}' was not checked\n")
                    return None
                theory_files.remember(key, blocks)
                files.checked.add(key)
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
