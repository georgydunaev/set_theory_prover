#!/usr/bin/env python3
"""Experiment #8523: a theory file as a program for CakeML or for Poly/ML, from the same runtime source; ./obelisk does not use it.

  python3 program/experiments/cakeml/cakeml_program.py FILE.obt -o PROGRAM [--typed | --types-only] [--target cakeml|sml] [--source-only]

Writes the function main of a theory file as an executable: universal (one type V, obt_extract.ML) or typed
(obt_extract_typed.ML). It does not check the file: ./obelisk compile FILE.obt does. --types-only: typed, selectors
such as ite are called and not written in place. --source-only: PROGRAM is the text for the compiler.
The changes that the two extractors need are CHANGES below: they are made in copies, the files stay as they are."""
import argparse
import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
REPO_DIR = os.path.dirname(os.path.dirname(os.path.dirname(HERE)))
sys.path.insert(0, REPO_DIR)
from tools import theory_files  # noqa: E402
from tools.file_commands import native_program  # noqa: E402
from tools.polyml import PROGRAM_DIR, run_polyml  # noqa: E402
from tools.sml_utils import sml_string  # noqa: E402

CAKEML = os.environ.get("CAKEML_DIR") or "/botworkspace/installed/cakeml/v3757/cake-x64"
UNIVERSAL, TYPED = "obt/obt_extract.ML", "experiments/obt_extract_typed.ML"
LOADED = ["obt/obt_type_checker.ML", "obt/obt_files.ML", "obt/obt_runtime.ML", UNIVERSAL, TYPED]

# File, text, new text. [WHY] No function or fn with several clauses, no Match, and constructors with a capital letter:
# Poly/ML accepts the new text as well, so these are one source for both.
BOTH = [
    (UNIVERSAL, '''", fn " ^ list (binderNames xs) ^ " => "''', '''", fn xs => case xs of " ^ list (binderNames xs) ^ " => "'''),
    (UNIVERSAL, '''symbolName s ^ " " ^ list (List.map (metaName o #name) ps) ^ " : V = " ^ expr uses body''',
     '''symbolName s ^ " (args : Th list) : V = case args of " ^ list (List.map (metaName o #name) ps) ^ " => " ^ expr uses body'''),
    (UNIVERSAL, '''"  | " ^ symbolName s ^ " _ = raise Stuck "''', '''"  | _ => raise Stuck "'''),
    (TYPED, '''", fn [" ^ commas xs ^ "] => "''', '''", fn xs => case xs of [" ^ commas xs ^ "] => "'''),
    (TYPED, '''otherwise' "raise Match"''', '''otherwise' "raise Stuck \\"no rule for a number\\""'''),
    (TYPED, '''else "c_" ^ ObtExtract.mangle c''', '''else "C_" ^ ObtExtract.mangle c'''),
    (TYPED, '''[] => "none_" ^''', '''[] => "None_" ^'''),
]
# [WHY] obt_extract.ML writes all functions as one `fun ... and`. The back end of CakeML did not finish such a group of
# hundreds of functions; in groups that call one another, each after those it calls, it does. The function `groups` is that
# of the typed extractor.
GROUPED = [
    (UNIVERSAL, '''"  fun " ^ String.concatWith "\\n  and " (List.map function defs) ^ "\\n"''',
     '''
              let fun mentioned (Rules rs) = List.concat (List.map (fn { other = SOME u, ... } : Rule => symbols u | _ => []) rs)
                    | mentioned (Body (_, t)) = symbols t
                  val calls = List.map (fn (f, d) => (f, List.filter (isSome o uses) (mentioned d))) defs
                  fun text f = function (f, valOf (find f defs))
              in String.concat (List.map (fn g => "  fun " ^ String.concatWith "\\n  and " (List.map text g) ^ "\\n") (groups calls)) end'''),
]
# These differ between the compilers. [WHY] In CakeML the pattern `true` is a new name and applies to every value.
CAKEML_ONLY = [
    (TYPED, '''("true", "true"), ("false", "false"), ("b0"''', '''("true", "True"), ("false", "False"), ("b0"'''),
    (TYPED, '''" of " ^ String.concatWith " * " ts''', '''" (" ^ String.concatWith " * " ts ^ ")"'''),
]


def between(text, start, end):
    """The text from `start` up to `end`; each must be there."""
    first = text.index(start)
    return text[first:text.index(end, first)]


def with_groups(text):
    """obt_extract.ML with the functions `symbols`, `find`, `member` and `groups` before `written`, which uses them."""
    with open(os.path.join(PROGRAM_DIR, TYPED), encoding="utf-8") as f:
        typed = f.read()
    symbols = between(text, "  fun symbols (t : Tm)", "  (* the definitions that the symbols `entries` need")
    helpers = between(typed, "  fun find x l", "  val commas") + between(typed, "  fun groups (calls", "  fun dataText")
    place = "  (* The SML program of definitions: a structure `name`"
    text = text.replace(symbols, "")
    return text.replace(place, symbols + helpers + place)


def changed(name, target):
    with open(os.path.join(PROGRAM_DIR, name), encoding="utf-8") as f:
        text = f.read()
    if name == UNIVERSAL:
        text = with_groups(text)
    for file, old, new in BOTH + GROUPED + (CAKEML_ONLY if target == "cakeml" else []):
        if file == name:
            if text.count(old) != 1:
                raise RuntimeError(f"{name} has changed: {old!r} occurs {text.count(old)} times")
            text = text.replace(old, new)
    return text


def main_text(typed):
    runtime = "ObtTypedRuntime" if typed else "ObtConsole"
    return (f"\nfun main () = {runtime}.run Extracted.s_main\n"
            '  handle ObtStuck.Stuck m => ObtPlatform.failed ("the computation is stuck: " ^ m ^ "\\n");\n')


def program_text(source, target="cakeml", typed=False, inline=True):
    """The whole program, runtime included."""
    files = theory_files.Files()
    texts = ", ".join(sml_string(files.texts[p]) for p in files.closure(os.path.abspath(source)))
    if typed:
        extract = (f'#1 (ObtExtractTyped.program {{ inline = {str(inline).lower()}, tree = true }} ["main"] "Extracted" blocks [])')
    else:
        extract = 'ObtExtract.programOf ["main"] "Extracted" blocks []'
    with tempfile.TemporaryDirectory() as work:
        load = ""
        for i, name in enumerate(LOADED):
            path = os.path.join(work, f"part{i}.ML")
            with open(path, "w", encoding="utf-8") as f:
                f.write(changed(name, target))
            load += f"PolyML.use {sml_string(path)};\n"
        written = os.path.join(work, "extracted.sml")
        rc, out, err = run_polyml(f"""
        PolyML.print_depth 0;
        {load}
        val _ =
          let val blocks = List.concat (ObtFiles.readAll [{texts}])
              val code = {extract}
              val out = TextIO.openOut {sml_string(written)}
          in TextIO.output (out, code); TextIO.closeOut out end
          handle ObtExtractTyped.Untyped why => print ("REFUSED=" ^ why ^ "\\n")
               | ObtExtract.ExtractError why => print ("REFUSED=" ^ why ^ "\\n");
        """)
        if rc != 0 or not os.path.exists(written):
            raise RuntimeError(out + err)
        with open(written, encoding="utf-8") as f:
            extracted = f.read()
    parts = ["obt_platform_cakeml.cml" if target == "cakeml" else "obt_platform_sml.ML", "obt_runtime_shared.ML"]
    text = ""
    for part in parts + (["obt_typed_runtime_shared.ML"] if typed else []):
        with open(os.path.join(HERE, part), encoding="utf-8") as f:
            text += f.read()
    # Poly/ML calls main when the program starts (polyc); a CakeML program is its declarations.
    return text + extracted + ";\n" + main_text(typed) + ("val _ = main ();\n" if target == "cakeml" else "")


def compile_cakeml(text, destination, options=()):
    """CakeML writes assembler text; gcc assembles it and links it with the C code of the basis library."""
    with tempfile.TemporaryDirectory(dir=os.path.dirname(destination)) as work:
        assembler, program = os.path.join(work, "program.S"), os.path.join(work, "program")
        with open(assembler, "w", encoding="utf-8") as out:
            done = subprocess.run([os.path.join(CAKEML, "cake"), *options], input=text, stdout=out, stderr=subprocess.PIPE, text=True,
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
    parser.add_argument("--typed", action="store_true")
    parser.add_argument("--types-only", action="store_true")
    parser.add_argument("--target", choices=["cakeml", "sml"], default="cakeml")
    parser.add_argument("--source-only", action="store_true")
    given = parser.parse_args()
    destination = os.path.abspath(given.output)
    try:
        text = program_text(given.file, given.target, given.typed or given.types_only, not given.types_only)
        if given.source_only:
            with open(destination, "w", encoding="utf-8") as f:
                f.write(text)
        else:
            (compile_cakeml if given.target == "cakeml" else compile_sml)(text, destination)
    except RuntimeError as error:
        sys.exit(f"cakeml_program: {error}")
