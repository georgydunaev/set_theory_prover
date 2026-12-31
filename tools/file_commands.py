#!/usr/bin/env python3
"""./obelisk: commands on one source file, and the checks of what has changed. What they report about a file comes from
the type checker that reads it.

  ./obelisk check                     without a file: the checks that the changes since main need (tools/check_changes.py)
  ./obelisk check FILE.mktd1|FILE.mktd3|FILE.obt|FILE.odl|FILE.ML [--json]
  ./obelisk session [FILE.mktd1]      write a proof in the language of MKTD1A step by step, each step checked at once
  ./obelisk compile ...               the same check, or with ODL or -o a program; see ./obelisk compile --help
  ./obelisk run FILE.obt              run its main
  ./obelisk extract FILE.obt [NAME] [-o FILE.sml]
  ./obelisk termination FILE.obt [--json]   which functions certainly end
  ./obelisk view FILE.obt [--html PAGE]
  ./obelisk obt FILE.mktd3 -o FILE.obt
  ./obelisk inspect|interpret|extract FILE.odl NAME

[WHY] (operator, 2026-12-21) No command here takes the name of a theorem, lists theorems or describes one:
such texts were written by hand and were taken for results of the type checker.
"""
import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from typing import Optional, Tuple

REPO_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, REPO_DIR)
from tools import error_messages, kept_programs, mktd1_session, theory_files  # noqa: E402
from tools.polyml import PROGRAM_DIR, build_nbg_load_preamble, find_poly_binary, poly_version, run_polyml  # noqa: E402
from tools.sml_utils import sml_string, sml_text  # noqa: E402
from tools.theory_check import obt_termination, obt_verdicts, obt_warnings  # noqa: E402



def resolve_file_path(file_path: str) -> Optional[str]:
    return os.path.abspath(file_path) if os.path.isfile(file_path) else None


def count(n: int, thing: str) -> str:
    return f"{n} {thing}" + ("" if n == 1 else "s")


def run_odl(source, mode, arguments, **options):
    runner = ["bash", os.path.join(REPO_DIR, "tools", "run_odl.sh"), "--" + mode, source, *arguments]
    return subprocess.run(runner, env=dict(os.environ, POLY_BIN=os.path.abspath(find_poly_binary())), **options)


def check_odl(source, as_json):
    try:
        result = run_odl(source, "check", [], capture_output=True, text=True, timeout=100)
    except subprocess.TimeoutExpired:
        print("ODL checking exceeded the time limit of 100 seconds", file=sys.stderr)
        return 124
    except (OSError, RuntimeError) as error:
        print(f"ODL check: {error}", file=sys.stderr)
        return 1
    lines = result.stdout.splitlines()
    if result.returncode or not lines or lines[-1] != "ODL_COMPILE_PASS":
        print(f"ODL check failed for {source}: {result.stderr or result.stdout}", file=sys.stderr)
        return 1
    declarations = []
    for line in lines[:-1]:
        if not line.startswith("ODL_DECL=") or "|" not in line:
            print("Incomplete ODL declaration report", file=sys.stderr)
            return 1
        name, ty = line[len("ODL_DECL="):].split("|", 1)
        declarations.append({"name": name, "type": ty})
    if as_json:
        print(json.dumps({"file": source, "status": "PASS", "checker": "DependentTypeChecker",
                          "count": len(declarations), "declarations": declarations}, indent=2))
    else:
        print(f"[PASS] Checked '{source}' ({len(declarations)} declarations).")
    return 0


def native_program(work: str, source: str) -> str:
    """Compile the SML file `source` of the directory `work`, which defines main, to an executable there."""
    compiler = shutil.which(os.environ.get("POLYC_BIN") or "polyc")
    if compiler is None:
        raise FileNotFoundError("native compilation requires polyc (or POLYC_BIN)")
    linker = os.environ.get("CXX") or "gcc"
    if shutil.which(linker) is None:
        raise FileNotFoundError(f"native compilation requires a C compiler: polyc links with {linker}")
    subprocess.run([os.path.abspath(compiler), "-o", "program", source], cwd=work, check=True)
    return os.path.join(work, "program")


def poly_compiler():
    """What decides an executable of `native_program` besides its text."""
    compiler, linker = shutil.which(os.environ.get("POLYC_BIN") or "polyc"), os.environ.get("CXX") or "gcc"
    return [poly_version(), theory_files.content(compiler) if compiler else b"", linker, linker_version(linker)]


def linker_version(linker):
    return subprocess.run([linker, "--version"], capture_output=True, text=True, check=False).stdout if shutil.which(linker) else ""


def cmd_odl_entry(target, entry, operation, arguments=(), output=None):
    source = resolve_file_path(target)
    if not source or not source.endswith(".odl"):
        print(f"Expected an existing .odl source file: {target}", file=sys.stderr)
        return 2
    mode = "extract-sml" if operation == "extract" else operation
    names = [] if entry is None else [entry]
    try:
        if output is None:
            return run_odl(source, mode, names + list(arguments)).returncode
        destination = os.path.abspath(output)
        if os.path.exists(destination) and os.path.samefile(source, destination):
            print("Output would overwrite the ODL source", file=sys.stderr)
            return 2
        # The artifact is installed only after its last writer succeeds.
        with tempfile.TemporaryDirectory(dir=os.path.dirname(destination)) as work:
            artifact = os.path.join(work, "entry.sml")
            with open(artifact, "wb") as stream:
                status = run_odl(source, mode, names, stdout=stream).returncode
            if status:
                return status
            if mode == "compile-program":
                artifact = native_program(work, "entry.sml")
            os.replace(artifact, destination)
        return 0
    except (OSError, RuntimeError, subprocess.CalledProcessError) as error:
        print(f"ODL {operation}: {error}", file=sys.stderr)
        return 1


def cmd_odl_compile(target, entry=None, language="sml", output=None):
    """Compile an ODL module, or what one entry needs, with program/mktd3/compiler/compiler_driver.ML."""
    extension = os.path.splitext(output)[1] if output else ".sml"
    if extension == ".cml":
        language = "cakeml"
    elif extension not in (".sml", ".ML"):
        if entry is None or language != "sml":
            print("An executable needs an entry name and the target sml", file=sys.stderr)
            return 2
        return cmd_odl_entry(target, entry, "compile-program", output=output)
    return cmd_odl_entry(target, entry, "compile-" + language, output=output)


def cmd_termination(target: str, as_json: bool) -> int:
    """For each function of a theory file, whether computing it certainly ends (program/obt/obt_termination.ML).
    [WHY] `not known` is no failure, so the exit code is 0; it is 1 only when there is no answer."""
    abs_path, files = os.path.abspath(target), theory_files.Files()
    blocks = obt_verdicts(abs_path, files=files)
    if blocks is None:
        return 1
    failed = [b for b in blocks if b["problem"]]
    if failed:
        print(f"obelisk termination: the type checker rejects {count(len(failed), 'block')} of '{target}'; termination is not checked", file=sys.stderr)
        return 1
    answers = obt_termination(abs_path, files)
    if answers is None:
        return 1
    missing = {w["block"]: w["problem"] for w in obt_warnings(abs_path, files) if w["problem"].startswith("no computation rule fits")}
    for a in answers:
        a["missing_case"] = missing.get(a["function"])
    if as_json:
        print(json.dumps({"file": abs_path, "checker": "ObtTermination", "functions": answers}, indent=2))
        return 0
    def number(answer):
        return sum(a["answer"] == answer for a in answers)
    print(f"'{target}': {number('terminates')} terminate, {number('not known')} not known, {number('assumed')} assumed (no computation rule)")
    roots = [a["function"] for a in answers if a["answer"] == "not known" and not a["reason"].startswith("it uses ")]
    if roots:
        print(f"  not known by themselves, not through a function they use: {', '.join(roots)}")
    for a in answers:
        notes = [n for n in (a["reason"], a["missing_case"]) if n]
        print(f"  {a['answer']:<10} {a['function']}" + (f": {'; '.join(notes)}" if notes else ""))
    return 0


def check_obt(path: str, as_json: bool = False, fresh: bool = False) -> int:
    """Check a theory file by its own rules. fresh: with all files that it uses, and with nothing that earlier checks have saved."""
    abs_path, files = os.path.abspath(path), theory_files.Files(stored=not fresh)
    blocks = obt_verdicts(abs_path, files=files, fresh=fresh)
    if blocks is None:
        return 1
    failed = [b for b in blocks if b["problem"]]
    status = "FAIL" if failed else "PASS"
    # [WHY] A proof may use the rules of the used files too, so an axiom there must be shown here.
    used = [] if any(b["kind"] == "file" for b in blocks) else files.rules_of_used(abs_path)
    refused = {b["block"] for b in failed}
    own = {"file": abs_path, "axioms": [b["block"] for b in blocks if b["kind"] == "rule" and b["part"] == "Axiom" and not b["problem"]],
           "constants": [] if any(b["kind"] == "file" for b in blocks) else
           [c for c in theory_files.assumed_constants(files.texts[os.path.realpath(abs_path)]) if c not in refused]}
    assumptions = [{"name": name, "kind": kind, "file": f["file"]} for f in [own] + used
                   for kind, names in (("axiom", f["axioms"]), ("constant", f["constants"])) for name in names]
    warnings = [] if failed else obt_warnings(abs_path, files)
    if as_json:
        print(json.dumps({"file": abs_path, "status": status, "checker": "ObtTypeChecker", "blocks": blocks, "used": used,
                          "assumptions": assumptions, "warnings": warnings}, indent=2))
    else:
        def accepted(kind):
            return sum(b["kind"] == kind and not b["problem"] for b in blocks)
        # [WHY] The rules of the types are the theory itself, which the second line names. An axiom or a constant without a
        # computation rule can be anything, also False, so the verdict says it at once (GitHub #347).
        kinds = [(kind, [a["name"] for a in assumptions if a["kind"] == kind]) for kind in ("constant", "axiom")]
        names = "; ".join(count(len(found), kind) + (f" ({', '.join(found)})" if len(found) <= 5 else "") for kind, found in kinds if found)
        print(f"[{status}] '{path}': {count(accepted('theorem'), 'theorem')} proved, {count(len(failed), 'block')} rejected"
              + (f", with {count(len(assumptions), 'assumption')}: {names}" if assumptions else ""))
        # [WHY] (operator, 2026-12-21) What matters is the theory in which something is proved, not how many rules it has:
        # the files whose rules a proof here may use, with their axioms by name.
        def shown(name, f):
            kinds = [f"{kind}: {', '.join(names)}" for kind, names in (("axioms", f["axioms"]), ("assumed constants", f["constants"])) if names]
            return name + (f" ({'; '.join(kinds)})" if kinds else "")
        theory = [shown(name, f) for name, f, has_rules in
                  [("this file", own, accepted("rule"))]
                  + [(os.path.relpath(u["file"], os.path.dirname(abs_path)), u, u["rules"]) for u in used] if has_rules]
        print(f"  theory: the rules of {', '.join(theory)}" if theory else "  theory: no rules are declared")
        marks = {"theorem": "proved", "definition": "defined", "rule": "rule"}
        for b in blocks:
            mark = "rejected" if b["problem"] else marks[b["kind"]]
            print(f"  {mark:<9} {b['block']}" + (f" {b['part']}" if b["kind"] == "rule" else "")
                  + (f": {b['problem']}" if b["problem"] else ""))
        for w in warnings:
            print(f"  warning   {w['block']}: {w['problem']}")
    return 1 if failed else 0


# what decides the extracted program, besides the theory files
EXTRACTOR = ["obt/" + name for name in ("obt_type_checker.ML", "obt_files.ML", "obt_runtime.ML", "obt_extract.ML", "obt_extract_typed.ML", "obt_warnings.ML", "obt_left_sides.ML")]


def cmd_extract_obt(target: str, name: Optional[str], output: Optional[str], quiet: bool = False, entry: Optional[str] = None, load: bool = True, note: bool = False, fresh: bool = False) -> int:
    """Write a theory file that the type checker accepts as an SML program (program/obt/obt_extract.ML), to the file
    `output` or to standard output; with NAME, compute the closed term NAME with it and print the value, and the program
    only to `output`. With NAME or the function `entry`, the program holds only the definitions that it needs. load: Poly/ML
    compiles the program once, which shows that it is one; needless when the caller compiles it, and it takes longer than the extraction.
    The program of `entry`, which is main, has SML types if it can (program/obt/obt_extract_typed.ML); note: if not, say why.
    If the caller compiles the program (not load), its text is kept (tools/kept_programs.py); fresh: not taken from there, and everything is checked anew."""
    abs_path = resolve_file_path(target)
    if not abs_path:
        print(f"obelisk extract: no such file: {target}", file=sys.stderr)
        return 2
    if output is None:
        with tempfile.TemporaryDirectory() as work:
            program = os.path.join(work, "extracted.sml")
            rc = cmd_extract_obt(target, name, program, quiet=True, entry=entry)
            if rc == 0 and name is None:
                with open(program, encoding="utf-8") as f:
                    sys.stdout.write(f.read())
        return rc
    out_path = os.path.abspath(output)
    if os.path.exists(out_path) and os.path.samefile(abs_path, out_path):
        print("Output would overwrite the OBT source", file=sys.stderr)
        return 2
    files = theory_files.Files(stored=not fresh)
    blocks = obt_verdicts(abs_path, files=files, fresh=fresh)
    if blocks is None:
        return 1
    failed = [b for b in blocks if b["problem"]]
    if failed:
        print(f"obelisk extract: the type checker rejects {len(failed)} blocks of '{abs_path}'; nothing is extracted", file=sys.stderr)
        return 1
    used = [files.texts[p] for p in files.closure(abs_path)]
    key = None if load or fresh else kept_programs.key("text", entry or "", *(theory_files.content(os.path.join(PROGRAM_DIR, part)) for part in EXTRACTOR),
                                                       theory_files.content(__file__), theory_files.content(theory_files.DRIVER), poly_version(), *used)
    kept = kept_programs.read(key) if key else None
    if kept is not None:
        kept = json.loads(kept)
        for kind, message in kept["messages"]:
            if note or kind != "note":
                print(f"{kind}: {message}", file=sys.stderr)
        with open(out_path, "w", encoding="utf-8") as f:
            f.write(kept["program"])
        return 0
    texts = ", ".join(map(sml_string, used))
    messages = [("warning", f"{w['block']}: {w['problem']}") for w in obt_warnings(abs_path, files)]
    for kind, message in messages:
        print(f"{kind}: {message}", file=sys.stderr)
    terms = f'[({sml_string(name)}, ObtTypeChecker.Sym ({sml_string(name)}, []))]' if name else "[]"
    entries = f"[{sml_string(name or entry)}]" if name or entry else "[]"
    universal = f"ObtExtract.{f'programOf {entries}' if name or entry else 'program'} \"Extracted\" blocks {terms}"
    code = f"""case ObtExtractTyped.written "Extracted" blocks of ObtExtractTyped.Program p => p
                     | ObtExtractTyped.NoTypes why => (print ("OBT_NO_TYPES=" ^ why ^ "\\n"); {universal})""" if entry else universal
    values = f"""
    PolyML.use {sml_string(out_path)};
    val _ = List.app (fn (l, v) => print ("OBT_VALUE=" ^ l ^ " = " ^ ObtRuntime.show (v ()) ^ "\\n")) Extracted.values
      handle ObtRuntime.Stuck m => print ("OBT_STUCK=" ^ m ^ "\\n");
    """ if load or name else ""
    loads = "\n".join(f"PolyML.use {sml_string(os.path.join(PROGRAM_DIR, part))};" for part in EXTRACTOR)
    rc, out, err = run_polyml(f"""
    {loads}
    val _ =
      let val blocks = List.concat (ObtFiles.readAll [{texts}])
          val code = {code}
      in case ObtLeftSides.problems {entries} blocks of
             [] => let val out = TextIO.openOut {sml_string(out_path)}
                   in TextIO.output (out, code); TextIO.closeOut out; print "OBT_EXTRACTED\\n" end
           | found => List.app (fn {{ function, problem }} => print ("OBT_EXTRACT_ERROR=" ^ function ^ ": " ^ problem ^ "\\n")) found end
      handle ObtExtract.ExtractError m => print ("OBT_EXTRACT_ERROR=" ^ m ^ "\\n");
    {values}""", timeout=110)
    lines = out.splitlines()
    refused = [line.split("=", 1)[1] for line in lines if line.startswith("OBT_EXTRACT_ERROR=")]
    for problem in refused:
        print(f"obelisk extract: {problem}", file=sys.stderr)
    if refused:
        return 1
    for line in lines:
        if line.startswith("OBT_STUCK="):
            print(f"obelisk extract: the computation is stuck: {line.split('=', 1)[1]}", file=sys.stderr)
            return 1
    if rc != 0 or "OBT_EXTRACTED" not in lines:
        sys.stderr.write(f"obelisk extract: failed on '{abs_path}':\n{out}\n{err}\n")
        return 1
    slower = [("note", f"the program is several times slower than one with SML types: {line.split('=', 1)[1]}") for line in lines
              if line.startswith("OBT_NO_TYPES=") and not line.endswith("there is no function main")]
    for kind, message in slower if note else []:
        print(f"{kind}: {message}", file=sys.stderr)
    if key:
        with open(out_path, encoding="utf-8") as f:
            kept_programs.write(key, json.dumps({"messages": messages + slower, "program": f.read()}).encode())
    if not quiet:
        print(f"[PASS] wrote {out_path}")
    for line in lines:
        if line.startswith("OBT_VALUE="):
            print(line.split("=", 1)[1])
    return 0


def extract_main(command: str, target: str, program: str, fresh: bool = False) -> int:
    """Write the theory file as the SML program `program`; an error if it has no function main."""
    rc = cmd_extract_obt(target, None, program, quiet=True, entry="main", load=False, note=command == "compile", fresh=fresh)
    if rc != 0:
        return rc
    with open(program, encoding="utf-8") as f:
        if " s_main (a" not in f.read():
            print(f"obelisk {command}: '{target}' has no function main with computation rules", file=sys.stderr)
            return 1
    return 0


def program_with_runtime(text: str) -> Tuple[str, str]:
    """An extracted program after its runtime, for Poly/ML, and the expression that runs its `main`."""
    if "open ObtTypedRuntime\n" in text:
        # [WHY] The platform file is the half of the runtime that CakeML needs in other words; the rest is one file for both.
        parts, console, stuck = ["experiments/cakeml/obt_platform_sml.ML", "obt/obt_typed_runtime.ML"], "ObtTypedRuntime", "ObtStuck"
    else:
        parts, console, stuck = ["obt/obt_runtime.ML", "obt/obt_console.ML"], "ObtConsole", "ObtRuntime"
    runtime = ""
    for part in parts:
        with open(os.path.join(PROGRAM_DIR, part), encoding="utf-8") as f:
            runtime += f.read() + ";\n"
    return runtime + text + ";\n", f"""{console}.run Extracted.s_main
  handle {stuck}.Stuck m =>
    (TextIO.flushOut TextIO.stdOut; TextIO.output (TextIO.stdErr, "the computation is stuck: " ^ m ^ "\\n"); OS.Process.exit OS.Process.failure)"""


def cakeml_program():
    """program/experiments/cakeml/cakeml_program.py. [WHY] Imported here and not above: it imports this file."""
    sys.path.insert(0, os.path.join(PROGRAM_DIR, "experiments", "cakeml"))
    import cakeml_program
    return cakeml_program


def cmd_compile_obt(target: str, output: str, language: str = "sml", fresh: bool = False) -> int:
    """Compile a theory file that the type checker accepts to an executable: what `obelisk run` does. By Poly/ML (`sml`): it
    needs the shared library of Poly/ML at run time, not the repository. By CakeML: it needs neither.
    The same program is not compiled again (tools/kept_programs.py), unless `fresh`."""
    destination = os.path.abspath(output)
    if output.endswith((".obt", ".sml", ".ML")) or os.path.isdir(destination):
        print("obelisk compile: -o names an executable; `obelisk extract FILE.obt -o FILE.sml` writes the SML program", file=sys.stderr)
        return 2
    try:
        cakeml = cakeml_program() if language == "cakeml" else None
        if cakeml:
            cakeml.find_compiler()      # before the theory file is checked, which can take longer
        with tempfile.TemporaryDirectory(dir=os.path.dirname(destination)) as work:
            program = os.path.join(work, "extracted.sml")
            rc = extract_main("compile", target, program, fresh)
            if rc != 0:
                return rc
            if cakeml:
                with open(program, encoding="utf-8") as f:
                    text = cakeml.with_runtime(f.read())
                kept_programs.executable(None if fresh else kept_programs.key("cakeml", text, *cakeml.compiler()), destination,
                                         lambda: cakeml.compile_cakeml(text, destination))
                print(f"[PASS] wrote {destination}")
                return 0
            with open(program, encoding="utf-8") as f:
                text, call = program_with_runtime(f.read())
            text = f"{text}fun main () = {call};\n"

            def make():
                with open(os.path.join(work, "program.sml"), "w", encoding="utf-8") as out:
                    out.write(text)
                os.replace(native_program(work, "program.sml"), destination)
            kept_programs.executable(None if fresh else kept_programs.key("sml", text, *poly_compiler()), destination, make)
    except (OSError, RuntimeError, subprocess.CalledProcessError) as error:
        print(f"obelisk compile: {error}", file=sys.stderr)
        return 1
    print(f"[PASS] wrote {destination}")
    return 0


def cmd_run_obt(target: str) -> int:
    """Run `main` of a theory file that the type checker accepts, with the terminal as its input and output
    (program/obt/obt_console.ML)."""
    with tempfile.TemporaryDirectory() as tmp:
        program = os.path.join(tmp, "program.sml")
        rc = extract_main("run", target, program)
        if rc != 0:
            return rc
        with open(program, encoding="utf-8") as f:
            text, call = program_with_runtime(f.read())
        with open(program, "w", encoding="utf-8") as f:
            f.write(text)
        script = os.path.join(tmp, "run.ML")
        with open(script, "w", encoding="utf-8") as f:
            f.write(f"""
PolyML.print_depth 0;
PolyML.use {sml_string(program)};
val _ = {call};
val _ = OS.Process.exit OS.Process.success;
""")
        try:
            return subprocess.run([find_poly_binary(), "-q", "--error-exit", "--maxheap", "1500", "--script", script]).returncode
        except KeyboardInterrupt:
            print()
            return 130


def cmd_obt(source: str, target: str) -> int:
    """Write a .mktd3 file as a theory file (program/mktd3/theories/mktd3_to_obt.ML), and check the result by its own rules."""
    if not source.endswith(".mktd3") or not target.endswith(".obt"):
        print("obelisk obt: expected FILE.mktd3 -o FILE.obt", file=sys.stderr)
        return 2
    path = os.path.abspath(source)
    shown = os.path.relpath(path, REPO_DIR)
    shown = os.path.basename(path) if shown.startswith("..") else shown
    rc, out, err = run_polyml(f"""
    {build_nbg_load_preamble()}
    PolyML.use {sml_string(os.path.join(PROGRAM_DIR, "mktd3/theories/term_to_obt.ML"))};
    PolyML.use {sml_string(os.path.join(PROGRAM_DIR, "mktd3/theories/mktd3_to_obt.ML"))};
    val (written, problems) = Mktd3ToObt.translate
      {{ source = {sml_string(path)}, shown = {sml_string(shown)},
        typesFile = {sml_string(os.path.join(PROGRAM_DIR, "mktd3/theories/mktd3_types.obt"))},
        target = {sml_string(os.path.abspath(target))} }};
    val _ = print ("OBT_WRITTEN=" ^ Int.toString written ^ "\\n");
    val _ = List.app (fn (n, m) => print ("OBT_LEFT_OUT=" ^ String.toString (n ^ ": " ^ m) ^ "\\n")) problems;
    """, timeout=110)
    lines = out.splitlines()
    written = [line.split("=", 1)[1] for line in lines if line.startswith("OBT_WRITTEN=")]
    if rc != 0 or not written:
        sys.stderr.write(f"[ERROR] '{source}' was not translated:\n{out[-3000:]}\n{err}\n")
        return 1
    left_out = [line.split("=", 1)[1] for line in lines if line.startswith("OBT_LEFT_OUT=")]
    print(f"wrote {target}: {written[0]} theorems, {len(left_out)} left out")
    for line in left_out:
        print(f"  left out {line[:200]}")
    blocks = obt_verdicts(os.path.abspath(target))
    failed = [b for b in blocks or [] if b["problem"]]
    if blocks is None or failed:
        for b in failed:
            print(f"  rejected {b['block']}: {b['problem']}")
        print(f"[FAIL] {target} is rejected by the type checker")
        return 1
    print(f"[PASS] the type checker accepts {target}")
    return 0


def check_mktd1(file_path: str, as_json: bool) -> int:
    """Check a file in the language of the MKTD1A library, with that library loaded (tools/mktd1_check.sh)."""
    abs_path = os.path.abspath(file_path)
    result = subprocess.run(["bash", os.path.join(REPO_DIR, "tools", "mktd1_check.sh"), abs_path], stdout=subprocess.PIPE, encoding="utf-8", errors="replace")
    lines = [line[len("[mktd1] "):] for line in result.stdout.splitlines() if line.startswith("[mktd1] ")]
    theorems = [dict(zip(("name", "formula"), line[len("PASS "):].split(": ", 1))) for line in lines if line.startswith("PASS ")]
    refused = next((i for i, line in enumerate(lines) if line.startswith("FAIL: ")), None)
    if result.returncode != 0 or refused is not None:
        message = "\n".join(lines[refused:])[len("FAIL: "):] if refused is not None else result.stdout.strip() or "the check did not end"
        with open(abs_path, encoding="utf-8") as f:
            refusal = error_messages.explain_mktd1(message, abs_path, f.read())
        if as_json:
            print(json.dumps({"file": abs_path, "status": "FAIL", "checker": "MKTD1A pedestal", "line": refusal.line, "message": message,
                              "known": dict(refusal.known), "to_show": refusal.to_show}, indent=2))
        else:
            sys.stderr.write(error_messages.shown(file_path, refusal) + "\n")
        return 1
    if as_json:
        print(json.dumps({"file": abs_path, "status": "PASS", "checker": "MKTD1A pedestal", "count": len(theorems), "theorems": theorems}, indent=2))
        return 0
    print(f"[PASS] '{file_path}': the MKTD1A pedestal accepts {count(len(theorems), 'theorem')}")
    for t in theorems:
        print(f"  {t['name']}: {t['formula']}")
    return 0


def cmd_compile(
    file_path: str,
    as_json: bool = False,
    strict: bool = False,
    fresh: bool = False,
) -> int:
    resolved = resolve_file_path(file_path)
    if not resolved:
        sys.stderr.write(f"[ERROR] File not found: {file_path}\n")
        return 1
    abs_path = resolved
    if strict and not abs_path.endswith(".mktd3"):
        print("--strict applies to .mktd3 sources", file=sys.stderr)
        return 2
    if fresh and not abs_path.endswith(".obt"):
        print("--fresh applies to .obt sources", file=sys.stderr)
        return 2

    if abs_path.endswith(".mktd3"):
        preamble = build_nbg_load_preamble()
        # [WHY] #8231: --strict also asks the MKTD2 question for each theorem the MKTD3 pedestal
        # accepted (ProofExpressionToPedestal.strictDeclarations).
        strict_snippet = """
        val _ = List.app (fn (name, verdict) => print ("STRICT_ENTRY=" ^ name ^ "|" ^ verdict ^ "\\n"))
                         (ProofExpressionToPedestal.strictDeclarations declarations);
        """ if strict else ""
        sml_code = f"""
        {preamble}
        open ProofExpressions;
        open ProofExpressionReader;
        val declarations = extractCheckedTheorems {sml_string(abs_path)}
          handle TypeError m => (print ("SURFACE_REFUSED=" ^ String.toString m ^ "\\n"); OS.Process.exit OS.Process.failure);
        val _ = List.app (fn (th: CheckedTheorem) =>
          if List.null (freeVarsType (#formula th)) then ()
          else raise Fail ("Theorem statement contains free class variables: " ^ #name th)
        ) declarations;
        val _ = List.app (fn (name, result) =>
          case result of NONE => ()
            | SOME msg => raise Fail ("MKTD3 pedestal rejected " ^ name ^ ": " ^ msg)
        ) (ProofExpressionToPedestal.elaborateDeclarations declarations);
        val _ = print ("SURFACE_COMPILE_SUCCESS=" ^ Int.toString (List.length declarations) ^ "\\n");
        val _ = List.app (fn ({{ name, theoryName, formula, proofSize, normalizedSize, ... }}: CheckedTheorem) =>
          print ("VERIFIED_ENTRY=" ^ name ^ "|" ^ theoryName ^ "|" ^ Int.toString proofSize ^ "|" ^
                 Int.toString normalizedSize ^ "|" ^ typeToString formula ^ "\\n")
        ) declarations;
        {strict_snippet}
        """
        rc, out, err = run_polyml(sml_code)
        if rc != 0:
            for line in out.splitlines():
                if line.startswith("SURFACE_REFUSED="):
                    with open(abs_path, encoding="utf-8") as f:
                        refusal = error_messages.explain_mktd3(sml_text(line.split("=", 1)[1]), f.read())
                    sys.stderr.write(error_messages.shown(file_path, refusal) + "\n")
                    return 1
                if line.startswith("SURFACE_CLOSEDNESS_FAILURE="):
                    sys.stderr.write(f"[COMPILE ERROR] {line.split('=', 1)[1]}\n")
                    return 1
                if line.startswith("SURFACE_COMPILE_FAILURE="):
                    sys.stderr.write(f"[COMPILE ERROR] {line.split('=', 1)[1]}\n")
                    return 1
            sys.stderr.write(f"[COMPILE ERROR] Failed to compile '{file_path}':\n{out}\n{err}\n")
            return 1

        entries = []
        for line in out.splitlines():
            if line.startswith("VERIFIED_ENTRY="):
                payload = line.split("=", 1)[1]
                name, entry_theory, rsize, nsize, fm = payload.split("|", 4)
                entries.append({
                    "name": name,
                    "theory": entry_theory,
                    "proof_size": int(rsize),
                    "normalized_size": int(nsize),
                    "formula": fm,
                })
        verdicts = dict(line.split("=", 1)[1].split("|", 1) for line in out.splitlines()
                        if line.startswith("STRICT_ENTRY="))
        if strict:
            for e in entries:
                e["mktd2"] = verdicts.get(e["name"], "unchecked")
        not_strict = [e for e in entries if strict and not e["mktd2"].startswith("MKTD2")]
        if as_json:
            print(json.dumps({
                "file": abs_path,
                "status": "FAIL" if not_strict else "PASS",
                "checker": "DependentTypeChecker" + (" + strict pass (MKTD2)" if strict else ""),
                "count": len(entries),
                "theorems": entries,
            }, indent=2))
            return 1 if not_strict else 0
        if strict:
            print(f"[{'FAIL' if not_strict else 'PASS'}] MKTD2 check of '{file_path}' "
                  f"({len(entries) - len(not_strict)} of {len(entries)} theorems are MKTD2 theorems):")
            for e in entries:
                print(f"  {'ok' if e['mktd2'].startswith('MKTD2') else 'x '} {e['name']:<28} : {e['mktd2']}")
            return 1 if not_strict else 0
        print(f"[PASS] '{file_path}': the MKTD3 pedestal accepts {count(len(entries), 'theorem')}")
        for e in entries:
            print(f"  {e['name']:<28} in {e['theory']}: {e['formula']}")
        return 0

    if abs_path.endswith(".mktd1"):
        return check_mktd1(file_path, as_json)

    if abs_path.endswith(".obt"):
        return check_obt(file_path, as_json, fresh)

    if abs_path.endswith(".odl"):
        return check_odl(abs_path, as_json)

    if abs_path.endswith(".ML"):
        rc, out, err = run_polyml(f'PolyML.use {sml_string(abs_path)};')
        if rc != 0:
            sys.stderr.write(f"[SML ERROR] Failed to run '{file_path}' in Poly/ML:\n{out}\n{err}\n")
            return 1
        if as_json:
            print(json.dumps({"file": abs_path, "status": "PASS", "kind": "sml_execution"}, indent=2))
        else:
            print(f"[PASS] '{file_path}' ran to its end in Poly/ML; what that shows depends on the file")
        return 0

    sys.stderr.write(f"[ERROR] Unsupported file extension for '{file_path}' (expected .mktd1, .mktd3, .obt, .odl, or .ML)\n")
    return 1


def argument_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(prog="obelisk", description="Commands on one source file; check without a file checks what has changed.")
    sub = parser.add_subparsers(dest="command", required=True)

    def check_options(p):
        p.add_argument("--strict", action="store_true", help="also check each theorem of a .mktd3 file against the rules of MKTD2")
        p.add_argument("--json", action="store_true", help="print JSON")
        p.add_argument("--fresh", action="store_true", help="check a .obt file and all that it uses anew, with nothing that earlier checks have saved")

    p = sub.add_parser("check", help="check a .mktd1, .mktd3, .obt or .odl file, or run a .ML file; without a file, check what has changed since main (--list, --base COMMIT)")
    p.add_argument("target")
    check_options(p)

    p = sub.add_parser("session", help="write MKTD1A proofs step by step: each step is checked at once, and the answer says what is known and what is left to show")
    p.add_argument("file", nargs="?", metavar="FILE.mktd1", help="go on with this file, and save to it")

    p = sub.add_parser("compile", help="check a file; an ODL file, or -o with a .obt file, also gives a program")
    p.add_argument("target")
    p.add_argument("entry", nargs="?", help="ODL definition to compile; without it the whole module")
    p.add_argument("--entry", dest="named_entry", help="the same")
    p.add_argument("-o", "--output", help="ODL: a source file (.sml, .ML, .cml) or, with an entry, an executable; .obt: the executable that runs main")
    p.add_argument("--target", dest="language", choices=["sml", "cakeml"], default="sml",
                   help="ODL: the language generated; .obt with -o: the compiler, Poly/ML (sml) or CakeML")
    check_options(p)

    p = sub.add_parser("run", help="run main of a .obt file in the terminal")
    p.add_argument("target")
    p = sub.add_parser("termination", help="termination checker: which functions of a .obt file certainly end")
    p.add_argument("target")
    p.add_argument("--json", action="store_true", help="print the answers as JSON")
    p = sub.add_parser("signatures", help="print the declarations of a .obt file without rules of computation, bodies and proofs")
    p.add_argument("target")
    sub.add_parser("view", help="show a .obt file with colours, in the terminal or as an HTML page")
    p = sub.add_parser("obt", help="write a .mktd3 file as a .obt file, and check it")
    p.add_argument("source", metavar="FILE.mktd3")
    p.add_argument("-o", "--output", required=True, metavar="FILE.obt")

    p = sub.add_parser("inspect", help="show the type and the checked normal form of an ODL declaration")
    p.add_argument("target")
    p.add_argument("entry")
    p = sub.add_parser("interpret", help="compute a numeric ODL declaration")
    p.add_argument("target")
    p.add_argument("entry")
    p.add_argument("arguments", nargs="*", help="natural numbers in decimal")
    p = sub.add_parser("extract", help="write a checked .obt file, or a numeric ODL declaration, as Standard ML")
    p.add_argument("target")
    p.add_argument("entry", nargs="?", help="ODL: the declaration; .obt: a closed term to compute")
    p.add_argument("-o", "--output", help="the file for the program; default: standard output, but for a term of a .obt file only its value is printed")
    return parser


def main(argv=None) -> int:
    argv = sys.argv[1:] if argv is None else argv
    # [WHY] The viewer reads its own options, so they are written once, in tools/view_obt.py.
    if argv[:1] == ["view"]:
        return subprocess.call([sys.executable, os.path.join(REPO_DIR, "tools", "view_obt.py")] + argv[1:])
    # The same for the checks of the changes, in tools/check_changes.py: no file is named.
    if argv[:1] == ["check"] and (len(argv) == 1 or argv[1] in ("--list", "--base")):
        return subprocess.call([sys.executable, "-B", os.path.join(REPO_DIR, "tools", "check_changes.py")] + argv[1:])
    parser = argument_parser()
    args = parser.parse_args(argv)
    if args.command == "session":
        return mktd1_session.main(args.file)
    if args.command == "run":
        return cmd_run_obt(args.target)
    if args.command == "termination":
        return cmd_termination(args.target, args.json)
    if args.command == "signatures":
        with open(args.target, encoding="utf-8") as f:
            print(theory_files.signatures(f.read()), end="")
        return 0
    if args.command == "obt":
        return cmd_obt(args.source, args.output)
    if args.command == "check":
        return cmd_compile(args.target, as_json=args.json, strict=args.strict, fresh=args.fresh)
    if args.command == "extract" and args.target.endswith(".obt"):
        return cmd_extract_obt(args.target, args.entry, args.output)
    if args.command in ("inspect", "interpret", "extract"):
        if args.entry is None:
            parser.error("an ODL entry name is required")
        return cmd_odl_entry(args.target, args.entry, args.command, getattr(args, "arguments", ()), getattr(args, "output", None))
    if args.entry is not None and args.named_entry is not None:
        parser.error("supply the entry name only once, either as ENTRY or with --entry")
    entry = args.entry if args.entry is not None else args.named_entry
    # `check FILE.odl` and --json report the declarations; `compile` generates code.
    if args.target.endswith(".odl") and not args.json:
        if args.strict:
            parser.error("--strict does not apply to ODL")
        if args.fresh:
            parser.error("--fresh applies to .obt sources")
        return cmd_odl_compile(args.target, entry, args.language, args.output)
    if args.target.endswith(".obt") and args.output is not None:
        if entry is not None or args.strict or args.json:
            parser.error("a theory file is compiled with -o only; its entry is main")
        return cmd_compile_obt(args.target, args.output, args.language, args.fresh)
    if args.target.endswith(".obt") and args.language != "sml":
        parser.error("--target needs -o for a theory file")
    if entry is not None or args.output is not None:
        parser.error("an entry name applies only to ODL sources, and -o to ODL and .obt sources")
    return cmd_compile(args.target, as_json=args.json, strict=args.strict, fresh=args.fresh)


if __name__ == "__main__":
    sys.exit(main())
