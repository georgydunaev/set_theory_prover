#!/usr/bin/env python3
"""The experiment of obt_extract_typed.ML from the command line; ./obelisk does not use it.

  python3 program/experiments/obt_extract_typed.py FILE.obt -o PROGRAM [--universal] [--rules-one-by-one] [--selectors-called]

Writes the function main of a theory file as an executable, as `./obelisk compile FILE.obt -o PROGRAM` does, and
prints which definitions have no SML type and why. It does not check the file: ./obelisk compile FILE.obt does.
--universal: on the one type of values ObtRuntime.V, as ./obelisk compile does (obt_extract_universal.ML).
--rules-one-by-one: the rules of a function are tried one after the other, not one tree of cases.
--selectors-called: selectors such as ite are called and not written in place.
With all three the program is that of ./obelisk compile."""
import argparse
import os
import sys
import tempfile

REPO_DIR = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, REPO_DIR)
from tools import theory_files  # noqa: E402
from tools.file_commands import native_program  # noqa: E402
from tools.polyml import PROGRAM_DIR, run_polyml  # noqa: E402
from tools.sml_utils import sml_string  # noqa: E402

RUNTIME = ["obt/obt_runtime.ML", "experiments/obt_typed_runtime.ML"]
EXTRACTOR = ["obt/obt_type_checker.ML", "obt/obt_files.ML", "obt/obt_runtime.ML", "obt/obt_extract.ML", "experiments/obt_extract_typed.ML",
             "experiments/obt_extract_universal.ML"]
UNIVERSAL_RUNTIME = ["obt/obt_runtime.ML", "obt/obt_console.ML"]
UNIVERSAL_MAIN = """
fun main () = ObtConsole.run Extracted.s_main
  handle ObtRuntime.Stuck m => (TextIO.output (TextIO.stdErr, "the computation is stuck: " ^ m ^ "\\n"); OS.Process.exit OS.Process.failure);
"""
MAIN = """
fun main () = ObtTypedRuntime.run Extracted.s_main
  handle ObtTypedRuntime.Stuck m => (TextIO.output (TextIO.stdErr, "the computation is stuck: " ^ m ^ "\\n"); OS.Process.exit OS.Process.failure)
       | ObtRuntime.Stuck m => (TextIO.output (TextIO.stdErr, "the computation is stuck: " ^ m ^ "\\n"); OS.Process.exit OS.Process.failure);
"""


def load(files):
    return "\n".join(f"PolyML.use {sml_string(os.path.join(PROGRAM_DIR, f))};" for f in files)


def options(tree=True, inline=True):
    """The value of ObtExtractTyped.Options."""
    return f"{{ inline = {str(inline).lower()}, tree = {str(tree).lower()} }}"


def write_program(source, target, types=True, tree=True, inline=True):
    """The report of the extraction; the executable is `target`."""
    path, files = os.path.abspath(source), theory_files.Files()
    texts = ", ".join(sml_string(files.texts[p]) for p in files.closure(path))
    destination = os.path.abspath(target)
    blocks = f"(List.concat (ObtFiles.readAll [{texts}]))"
    if types:
        extracted, runtime, main = f'ObtExtractTyped.program {options(tree, inline)} ["main"] "Extracted" {blocks} []', RUNTIME, MAIN
    else:
        extracted = f'(ObtExtractUniversal.programOf {options(tree, inline)} ["main"] "Extracted" {blocks} [], {{ typed = 0, universal = [] }})'
        runtime, main = UNIVERSAL_RUNTIME, UNIVERSAL_MAIN
    with tempfile.TemporaryDirectory(dir=os.path.dirname(destination)) as work:
        written = os.path.join(work, "extracted.sml")
        rc, out, err = run_polyml(f"""
        PolyML.print_depth 0;
        {load(EXTRACTOR)}
        val _ =
          let val (code, {{ typed, universal }}) = {extracted}
              val out = TextIO.openOut {sml_string(written)}
          in TextIO.output (out, code); TextIO.closeOut out;
             print ("REPORT=typed: " ^ Int.toString typed ^ ", without an SML type: " ^ Int.toString (length universal) ^ "\\n");
             List.app (fn (f, why) => print ("REPORT=  " ^ f ^ ": " ^ why ^ "\\n")) universal end
          handle ObtExtractTyped.Untyped why => print ("REFUSED=" ^ why ^ "\\n")
               | ObtExtract.ExtractError why => print ("REFUSED=" ^ why ^ "\\n");
        """)
        refused = [line for line in out.splitlines() if line.startswith("REFUSED=")]
        if rc != 0 or refused or not os.path.exists(written):
            raise RuntimeError("\n".join(refused) or out + err)
        with open(os.path.join(work, "program.sml"), "w", encoding="utf-8") as whole:
            for part in [os.path.join(PROGRAM_DIR, f) for f in runtime] + [written]:
                with open(part, encoding="utf-8") as f:
                    whole.write(f.read() + ";\n")
            whole.write(main)
        os.replace(native_program(work, "program.sml"), destination)
    return "\n".join(line.split("=", 1)[1] for line in out.splitlines() if line.startswith("REPORT="))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("file")
    parser.add_argument("-o", dest="output", required=True)
    parser.add_argument("--universal", action="store_true")
    parser.add_argument("--rules-one-by-one", action="store_true")
    parser.add_argument("--selectors-called", action="store_true")
    given = parser.parse_args()
    try:
        print(write_program(given.file, given.output, types=not given.universal, tree=not given.rules_one_by_one, inline=not given.selectors_called))
    except RuntimeError as error:
        sys.exit(f"obt_extract_typed: {error}")
