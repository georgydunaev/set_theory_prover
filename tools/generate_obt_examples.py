#!/usr/bin/env python3
"""Write examples/obt/NAME.obt from the .mktd3 example files: the same theorems, with their rules.

  python3 tools/generate_obt_examples.py           # write the files
  python3 tools/generate_obt_examples.py --check   # exit 1 if a file differs from what would be written

The files say that they are generated. To change one, change its .mktd3 file or the generator
(program/mktd3/theories/mktd3_to_obt.ML) and run this script.
"""
import os
import subprocess
import sys
import tempfile

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TARGET = os.path.join(REPO, "examples", "obt")
SOURCES = (
    "examples/cognitive_synthesis_theorems.mktd3",
    "examples/nbg_advanced_theorems.mktd3",
    "examples/nbg_verified_programs.mktd3",
    "examples/true_and_false_mk_guide.mktd3",
    "examples/tutorial/mktd3_first_steps.mktd3",
    "program/mktd3/examples/verified_proofs_of.mktd3",
)


def read(path):
    try:
        with open(path, encoding="ascii") as f:
            return f.read()
    except FileNotFoundError:
        return None


def main():
    os.makedirs(TARGET, exist_ok=True)
    status = 0
    with tempfile.TemporaryDirectory() as work:
        for source in SOURCES:
            name = os.path.splitext(os.path.basename(source))[0] + ".obt"
            made, kept = os.path.join(work, name), os.path.join(TARGET, name)
            # obelisk obt also checks the file it writes
            run = subprocess.run([sys.executable, "tools/file_commands.py", "obt", source, "-o", made],
                                 cwd=REPO, text=True, capture_output=True)
            if run.returncode:
                print(run.stdout + run.stderr)
                status = 1
            elif "--check" in sys.argv[1:]:
                if read(made) != read(kept):
                    print(f"examples/obt/{name}: differs from its generator; run python3 tools/generate_obt_examples.py")
                    status = 1
            else:
                with open(kept, "w", encoding="ascii") as f:
                    f.write(read(made))
                print(run.stdout.splitlines()[0].replace(made, f"examples/obt/{name}"))
    return status


if __name__ == "__main__":
    sys.exit(main())
