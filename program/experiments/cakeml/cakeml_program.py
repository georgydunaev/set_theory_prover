#!/usr/bin/env python3
"""Experiment #8523: a theory file as a program for CakeML or for Poly/ML, from the same runtime source.
`./obelisk compile FILE.obt -o PROGRAM --target cakeml` uses it after it has checked the file.

  python3 program/experiments/cakeml/cakeml_program.py FILE.obt -o PROGRAM [--universal] [--target cakeml|sml] [--source-only]

Writes the function main of a theory file as an executable: with SML types if it can (obt_extract_typed.ML), otherwise or with
--universal on one type V (obt_extract.ML). It does not check the file: ./obelisk compile FILE.obt does. --source-only: PROGRAM is the
text for the compiler."""
import argparse
import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
REPO_DIR = os.path.dirname(os.path.dirname(os.path.dirname(HERE)))
sys.path.insert(0, REPO_DIR)
from tools import theory_files  # noqa: E402
from tools.file_commands import linker_version, native_program  # noqa: E402
from tools.polyml import PROGRAM_DIR, run_polyml  # noqa: E402
from tools.sml_utils import sml_string  # noqa: E402

CAKEML = os.environ.get("CAKEML_DIR") or "/botworkspace/installed/cakeml/v3757/cake-x64"
LOADED = ["obt/obt_type_checker.ML", "obt/obt_files.ML", "obt/obt_runtime.ML", "obt/obt_extract.ML", "obt/obt_extract_typed.ML"]


def is_typed(text):
    return "open ObtTypedRuntime\n" in text


def main_text(typed):
    runtime = "ObtTypedRuntime" if typed else "ObtConsole"
    return (f"\nfun main () = {runtime}.run Extracted.s_main\n"
            '  handle ObtStuck.Stuck m => ObtPlatform.failed ("the computation is stuck: " ^ m ^ "\\n");\n')


def extracted(source, universal=False):
    """The structure Extracted with what main of a theory file needs, by the extractor in Poly/ML."""
    files = theory_files.Files()
    texts = ", ".join(sml_string(files.texts[p]) for p in files.closure(os.path.abspath(source)))
    one_type = 'ObtExtract.programOf ["main"] "Extracted" blocks []'
    extract = one_type if universal else f"""case ObtExtractTyped.written "Extracted" blocks of
                  ObtExtractTyped.Program p => p | ObtExtractTyped.NoTypes _ => {one_type}"""
    with tempfile.TemporaryDirectory() as work:
        load = "\n".join(f"PolyML.use {sml_string(os.path.join(PROGRAM_DIR, name))};" for name in LOADED)
        written = os.path.join(work, "extracted.sml")
        rc, out, err = run_polyml(f"""
        PolyML.print_depth 0;
        {load}
        val _ =
          let val blocks = List.concat (ObtFiles.readAll [{texts}])
              val code = {extract}
              val out = TextIO.openOut {sml_string(written)}
          in TextIO.output (out, code); TextIO.closeOut out end
          handle ObtExtract.ExtractError why => print ("REFUSED=" ^ why ^ "\\n");
        """)
        if rc != 0 or not os.path.exists(written):
            raise RuntimeError(out + err)
        with open(written, encoding="utf-8") as f:
            return f.read()


def declared_for_cakeml(text):
    """[WHY] CakeML has no `of` in the declaration of a constructor. The extractor writes SML, so this one word is taken out here: in the
    datatype declaration, which stands before the first function and holds no other `of`, because each name in it begins with C_ or t_."""
    head, first, functions = text.partition("\n  fun ")
    return head.replace(" of (", " (") + first + functions


def with_runtime(text, target="cakeml"):
    """The whole program: the runtime, the structure Extracted and the call of main."""
    typed = is_typed(text)
    parts = [os.path.join(HERE, "obt_platform_cakeml.cml" if target == "cakeml" else "obt_platform_sml.ML"),
             os.path.join(PROGRAM_DIR, "obt", "obt_typed_runtime.ML") if typed else os.path.join(HERE, "obt_runtime_shared.ML")]
    runtime = ""
    for part in parts:
        with open(part, encoding="utf-8") as f:
            runtime += f.read()
    if typed and target == "cakeml":
        text = declared_for_cakeml(text)
    # Poly/ML calls main when the program starts (polyc); a CakeML program is its declarations.
    return runtime + text + ";\n" + main_text(typed) + ("val _ = main ();\n" if target == "cakeml" else "")


def program_text(source, target="cakeml", universal=False):
    return with_runtime(extracted(source, universal), target)


def find_compiler():
    if not os.access(os.path.join(CAKEML, "cake"), os.X_OK):
        raise FileNotFoundError(f"no CakeML compiler in {CAKEML}: bash tools/install_cakeml.sh installs it (another place: CAKEML_DIR)")


def compiler():
    """What decides an executable of `compile_cakeml` besides its text: this file has the options."""
    return [theory_files.content(path) for path in (os.path.join(CAKEML, "cake"), os.path.join(CAKEML, "basis_ffi.c"), __file__)] + [linker_version("gcc")]


def compile_cakeml(text, destination, options=()):
    """CakeML writes assembler text; gcc assembles it and links it with the C code of the basis library.
    [WHY] --call=false leaves out one optimization of CakeML, which takes very long for functions inside functions, as the extractor writes them
    for nested conditions: BASE's checker compiles in 10 seconds without it and in over 4 minutes with it."""
    with tempfile.TemporaryDirectory(dir=os.path.dirname(destination)) as work:
        assembler, program = os.path.join(work, "program.S"), os.path.join(work, "program")
        with open(assembler, "w", encoding="utf-8") as out:
            done = subprocess.run([os.path.join(CAKEML, "cake"), "--call=false", *options], input=text, stdout=out, stderr=subprocess.PIPE, text=True,
                                  env={"CML_HEAP_SIZE": "2000", "CML_STACK_SIZE": "500", **os.environ})
        if done.returncode or done.stderr or not os.path.getsize(assembler):
            raise RuntimeError(f"cake, exit code {done.returncode}: {done.stderr[:3000]}")
        subprocess.run(["gcc", "-O2", assembler, os.path.join(CAKEML, "basis_ffi.c"), "-o", program, "-lm"], check=True)
        os.replace(program, destination)


def compile_sml(text, destination):
    with tempfile.TemporaryDirectory(dir=os.path.dirname(destination)) as work:
        with open(os.path.join(work, "program.sml"), "w", encoding="utf-8") as f:
            f.write(text)
        os.replace(native_program(work, "program.sml"), destination)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("file")
    parser.add_argument("-o", dest="output", required=True)
    parser.add_argument("--universal", action="store_true")
    parser.add_argument("--target", choices=["cakeml", "sml"], default="cakeml")
    parser.add_argument("--source-only", action="store_true")
    given = parser.parse_args()
    destination = os.path.abspath(given.output)
    try:
        text = program_text(given.file, given.target, given.universal)
        if given.source_only:
            with open(destination, "w", encoding="utf-8") as f:
                f.write(text)
        else:
            (compile_cakeml if given.target == "cakeml" else compile_sml)(text, destination)
    except RuntimeError as error:
        sys.exit(f"cakeml_program: {error}")
