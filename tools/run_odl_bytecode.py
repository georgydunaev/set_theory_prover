#!/usr/bin/env python3
"""Run a JSON list of opcodes with the VM implemented in ODL.

This is untrusted input plumbing. The ODL module and success assertion are
checked before a stack is emitted; the Python code implements no VM opcodes.
"""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def run(path):
    with path.open(encoding="utf-8") as source:
        instructions = json.load(source)
    if not isinstance(instructions, list) or any(type(n) is not int or n < 0 for n in instructions):
        raise ValueError("Bytecode must be a JSON list of nonnegative integer opcodes")
    code = "".join(f"(cons Nat {n} " for n in instructions) + "(nil Nat)" + ")" * len(instructions)
    module = (ROOT / "examples/bootstrap/instruction_compiler.odl").read_text()
    module += f"\nval decodedCode : Code = {code};\n"
    module += "val decodedState : State = runCode decodedCode;\n"
    # The source checker computes the ODL VM's status. An invalid opcode or
    # underflow makes this equality fail; the caller cannot supply a success bit.
    module += "val decodedSuccess : Id Nat (fst decodedState) 1 = refl 1;\n"
    module += "val decodedStack : Stack = snd decodedState;\n"
    with tempfile.TemporaryDirectory(prefix="odl-bytecode-") as temporary:
        source = Path(temporary) / "program.odl"
        source.write_text(module)
        result = subprocess.run(["bash", str(ROOT / "tools/run_odl.sh"), "--emit-nats",
                                 str(source), "decodedStack"], check=False)
    return result.returncode


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bytecode", type=Path)
    args = parser.parse_args()
    try:
        return run(args.bytecode)
    except (OSError, ValueError) as error:
        print(f"Bytecode: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
