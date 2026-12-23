#!/usr/bin/env python3
"""The experiment of obt_extract_typed.ML from the command line; ./obelisk does not use it.

  python3 program/experiments/obt_extract_typed.py FILE.obt -o PROGRAM [--types-only]

Writes the function main of a theory file as an executable, as `./obelisk compile FILE.obt -o PROGRAM` does, and
prints which definitions have no SML type and why. It does not check the file: ./obelisk compile FILE.obt does.
--types-only: selectors such as ite are called and not written in place."""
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
EXTRACTOR = ["obt/obt_type_checker.ML", "obt/obt_files.ML", "obt/obt_runtime.ML", "obt/obt_extract.ML", "experiments/obt_extract_typed.ML"]
MAIN = """
fun main () = ObtTypedRuntime.run Extracted.s_main
  handle ObtTypedRuntime.Stuck m => (TextIO.output (TextIO.stdErr, "the computation is stuck: " ^ m ^ "\\n"); OS.Process.exit OS.Process.failure)
       | ObtRuntime.Stuck m => (TextIO.output (TextIO.stdErr, "the computation is stuck: " ^ m ^ "\\n"); OS.Process.exit OS.Process.failure);
"""


def load(files):
    return "\n".join(f"PolyML.use {sml_string(os.path.join(PROGRAM_DIR, f))};" for f in files)


def write_program(source, target, inline=True):
    """The report of the extraction; the executable is `target`."""
    path, files = os.path.abspath(source), theory_files.Files()
    texts = ", ".join(sml_string(files.texts[p]) for p in files.closure(path))
    destination = os.path.abspath(target)
    with tempfile.TemporaryDirectory(dir=os.path.dirname(destination)) as work:
        written = os.path.join(work, "extracted.sml")
        rc, out, err = run_polyml(f"""
        PolyML.print_depth 0;
        {load(EXTRACTOR)}
        val _ =
          let val (code, {{ typed, universal }}) = ObtExtractTyped.program {{ inline = {str(inline).lower()} }}
                ["main"] "Extracted" (List.concat (ObtFiles.readAll [{texts}])) []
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
            for part in [os.path.join(PROGRAM_DIR, f) for f in RUNTIME] + [written]:
                with open(part, encoding="utf-8") as f:
                    whole.write(f.read() + ";\n")
            whole.write(MAIN)
        os.replace(native_program(work, "program.sml"), destination)
    return "\n".join(line.split("=", 1)[1] for line in out.splitlines() if line.startswith("REPORT="))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("file")
    parser.add_argument("-o", dest="output", required=True)
    parser.add_argument("--types-only", action="store_true")
    given = parser.parse_args()
    try:
        print(write_program(given.file, given.output, inline=not given.types_only))
    except RuntimeError as error:
        sys.exit(f"obt_extract_typed: {error}")
