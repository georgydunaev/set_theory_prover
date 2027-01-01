#!/usr/bin/env python3
"""Check all theorems of MKTDS, those of the library of selector proofs too, with the proof checker that is written as a theory file.

    python3 tools/check_mktds_library_in_obt.py [--upto FILE EXPRESSION] [--only NAME ...] [--size STEPS] [--jobs N] [--keep DIR]

--upto: only the library file FILE (such as mktds/mktds_selector_proofs.ML) with all that it uses, and of it the theorems of the SML
EXPRESSION, a list of pairs of a name and a theorem. --only: of the theorems only these, with all that their proofs use, such as the theorems
that are new since a complete run. --size: how many steps of the pedestal a part has.

The proofs do not fit into memory at once, so they are checked in parts (program/mktds/mktds_proof_parts.ML). A part takes theorems of parts
before it as axioms. This tool accepts them only if the checker has printed the same line as a theorem in a part before.
What is trusted, how long it takes: program/obt/checkers/mktds_checker.obt.dev.md."""
import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import obt_checkers  # noqa: E402

LOAD = """val _ = PolyML.use "shared/libs/000_use_all_libs.ML";
val use = Libraries.load;
val _ = use "mktds/mktds_pedestal.ML";
val _ = PolyML.use "mktds/mktds_recorder.ML";
val _ = PolyML.use "obt/checkers/proof_words.ML";
val _ = PolyML.use "mktds/mktds_proof_words.ML";
val _ = PolyML.use "mktds/mktds_proof_parts.ML";
"""
LIBRARY = "mktds/mktds_theorems.ML"
THEOREMS = """(List.map (fn s : MKTDSTheorems.scheme => (#name s, #theorem s)) MKTDSTheorems.schemes
      @ List.map (fn e : MKTDSTheorems.entry => (#name e, #theorem e)) MKTDSTheorems.entries)"""


def poly(code, on_line=lambda line: None):
    """Run the SML code and give each line that it prints to on_line."""
    # [WHY] A limit for the memory, because the loaded library takes what it may have (it needs no more than this), and the checkers run beside it.
    with subprocess.Popen(["poly", "-q", "--error-exit", "--minheap", "2000", "--maxheap", "5500"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          cwd=os.path.join(obt_checkers.ROOT, "program"), text=True) as process:
        process.stdin.write(code)
        process.stdin.close()
        last = []
        try:
            for line in process.stdout:
                last = (last + [line])[-20:]
                on_line(line)
        except BaseException:
            process.kill()
            raise
    if process.returncode != 0:
        raise RuntimeError("".join(last)[-2000:])


class Parts:
    """What the parts before have proved."""
    def __init__(self):
        self.axioms = {}      # the axioms of MKTDS and the definitions, a line for each
        self.proved = {}      # the theorems, for those that later parts take as axioms
        self.printed = 0
        self.taken = 0

    def accept(self, number, printed, expected):
        """Compare the lines that the checker prints for the part with those that the pedestal wants, and with the parts before."""
        def fail(why, line):
            raise obt_checkers.Rejected("part %d: %s: %s" % (number, why, line[:500]))
        lines = printed.splitlines()
        if not lines or lines[-1] != "end":
            fail("the checker stops", lines[-1] if lines else "it prints nothing")
        theirs = expected.splitlines()
        given = {line for line in theirs if line.startswith(("define ", "axiom "))}
        for line in lines[:-1]:
            word, name = line.split(" ", 2)[:2]
            if word in ("define", "axiom") and not name.startswith("step_"):
                if line not in given or self.axioms.setdefault((word, name), line) != line:
                    fail("another definition or axiom", line)
            elif word == "axiom":
                self.taken += 1
                if self.proved.get(name) != line.split(" ", 1)[1]:
                    fail("no part before proves", line)
        given_here = {(line.split(" ", 2)[0], line.split(" ", 2)[1]) for line in lines[:-1]}
        for key in self.axioms:
            if key not in given_here:
                fail("a definition or an axiom is missing", " ".join(key))
        # only now: a part must not take its own theorems as axioms
        for line in lines[:-1]:
            word, name = line.split(" ", 2)[:2]
            if word in ("theorem", "scheme"):
                self.proved[name] = line.split(" ", 1)[1]
        mine = [line for line in lines[:-1] if line.startswith(("theorem ", "scheme ")) and not line.split(" ", 2)[1].startswith("step_")]
        wanted = [line for line in theirs if line.startswith(("theorem ", "scheme "))]
        obt_checkers.compare("\n".join(mine), "\n".join(wanted))
        self.printed += len(mine)


def main(arguments=None):
    parser = argparse.ArgumentParser()
    parser.add_argument("--upto", nargs=2, metavar=("FILE", "EXPRESSION"), default=(LIBRARY, THEOREMS))
    parser.add_argument("--only", nargs="+", metavar="NAME", default=[])
    parser.add_argument("--size", type=int, default=1000000)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--keep", metavar="DIR")
    parser.add_argument("--planned", action="store_true", help="DIR has plan.bin and entries.txt of the same library from an earlier run")
    parser.add_argument("--checker", metavar="PROGRAM", help="a compiled checker")
    options = parser.parse_args(arguments)
    folder = os.path.abspath(options.keep or tempfile.mkdtemp(prefix="mktds_library_"))
    os.makedirs(folder, exist_ok=True)
    started = time.time()

    def say(text):
        print("%5d s  %s" % (time.time() - started, text), flush=True)
    library, theorems = options.upto            # mktds_theory_files.ML is loaded first, because FILE may be a .mktds file
    if options.only:
        names = ", ".join('"%s"' % name for name in options.only)
        theorems = "(List.filter (fn (n, _) => List.exists (fn m => m = n) [%s]) %s)" % (names, theorems)
    parts = Parts()
    try:
        program = options.checker or obt_checkers.compile_checker("mktds_checker", folder)
        if not options.planned:
            poly(LOAD + 'val finish = MKTDSProofParts.plan "%s";\nval _ = use "mktds/mktds_theory_files.ML";\nval _ = use "%s";\nval _ = finish %s %d;\n' % (folder, library, theorems, options.size),
                 lambda line: say(line.strip()) if line.startswith("steps ") else None)
        with open(os.path.join(folder, "plan.bin"), "rb") as f:
            count = len(re.findall(rb"[\x04-\x07]", f.read()))
        with open(os.path.join(folder, "entries.txt")) as f:
            missing = set(options.only) - {line.split()[1] for line in f}
        if missing:
            raise obt_checkers.Rejected("no theorem has the name " + ", ".join(sorted(missing)))
        say("%d parts" % count)
        for i in range(1, count + 1):
            os.makedirs(os.path.join(folder, str(i)), exist_ok=True)

        def run(number):
            here = os.path.join(folder, str(number))
            begin = time.time()
            # [WHY] 1 GB is enough, but Poly/ML takes what it may have, and several checkers run at once beside the export. One thread for the
            # garbage collection each, because the processors have the other parts to do.
            heap = ["--minheap", "500", "--maxheap", "1300", "--gcthreads", "1"]
            with open(os.path.join(here, "proofs.txt")) as f, open(os.path.join(here, "printed.txt"), "w") as out:
                r = subprocess.run([program, *heap], stdin=f, stdout=out, stderr=subprocess.PIPE, text=True)
                if r.returncode != 0:
                    out.write("error: " + r.stderr[-1000:] + "\n")
            size = os.path.getsize(os.path.join(here, "proofs.txt"))
            return size, time.time() - begin
        with ThreadPoolExecutor(options.jobs) as pool:
            running = []
            accepted = 0

            def accept(wait):
                """Go through the parts that the checker has read, in their order."""
                nonlocal accepted
                while accepted < len(running) and (wait or running[accepted].done()):
                    size, seconds = running[accepted].result()
                    accepted += 1
                    texts = []
                    for name in ("printed.txt", "theorems.txt"):
                        with open(os.path.join(folder, str(accepted), name)) as f:
                            texts.append(f.read())
                    parts.accept(accepted, *texts)
                    if not options.keep:
                        shutil.rmtree(os.path.join(folder, str(accepted)))
                    say("part %d of %d accepted: %.1f MB of proofs, %.1f s" % (accepted, count, size / 1e6, seconds))

            def on_line(line):
                if line.startswith("part "):
                    running.append(pool.submit(run, int(line.split()[1])))
                    accept(wait=False)
            poly(LOAD + 'val finish = MKTDSProofParts.write_parts "%s";\nval _ = use "mktds/mktds_theory_files.ML";\nval _ = use "%s";\nval _ = finish ();\n' % (folder, library), on_line)
            if len(running) != count:
                raise RuntimeError("%d parts were written, not %d" % (len(running), count))
            accept(wait=True)
        with open(os.path.join(folder, "entries.txt")) as f:
            wanted = len(f.readlines())
        if parts.printed != wanted:
            raise obt_checkers.Rejected("%d theorems are proved, not %d" % (parts.printed, wanted))
        say("accepted, %d theorems; %d times a part took a theorem of a part before" % (parts.printed, parts.taken))
        return 0
    except obt_checkers.Rejected as fault:
        print("%s\nREJECTED" % fault)
        return 1
    finally:
        if not options.keep:
            shutil.rmtree(folder)


if __name__ == "__main__":
    sys.exit(main())
