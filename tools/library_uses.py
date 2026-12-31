#!/usr/bin/env python3
"""Show what each library of a system really takes from the others, and what is named in vain.

    python3 tools/library_uses.py SYSTEM            fails when a library names something of another one that it does not use, not even
                                                    through others; prints each `use` that gives nothing
    python3 tools/library_uses.py SYSTEM --graph F  also writes the graph of the top declarations to F (JSON), to plan how to split a library

All libraries are loaded once (MKTD1A: three minutes, MKTDS: about as long as its complete check). Poly/ML looks up each
global name through a name space; here that name space writes down which declaration of which file a name was found in, and
finds only what the library uses. (A name that is hidden from it is no fault by itself: Poly/ML also looks up each variable of a pattern.)
Theorems and definitions are also cited by strings: a name entered in the tables of the pedestal while a file was loaded
belongs to that file, and each other file whose text holds the name takes it from there.

[WHY] Only names are seen. A library that changes a table which another one reads, such as EqSubst.register_abbreviation,
is needed without a name: write such a `use` with the comment (* effect *), and it is not reported.
"""
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

REPO = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO))
from tools.libraries import System, TEXTS                     # noqa: E402
from tools.sml_utils import sml_string                 # noqa: E402

TOP = re.compile(r"(?:val|fun|structure|signature|functor|local|open|datatype|type|exception|infixr?|nonfix|use|abstype)\b")
TOKEN = re.compile(r'\(\*|\*\)|"(?:[^"\\]|\\(?:\s+\\|.))*"|[A-Za-z][\w\']*|\n|.', re.S)

NAMES = {"mktd1": "ThmWithPrf.named_theorems () @ PedestalDefinitions.list_registered_names ()", "mktds": "List.map #name (!Libraries.given)"}

RECORDER = r"""
structure Recorder =
struct
  val out = TextIO.openOut REPORT
  fun line parts = TextIO.output (out, String.concatWith "\t" parts ^ "\n")
  val here = ref ""                          (* file:line of the declaration that is being compiled *)
  val reached : string list ref = ref []     (* the files that the present one may see: itself and all that it uses *)
  val seen : string list ref = ref []
  val G = PolyML.globalNameSpace
  fun file_of place = #1 (Substring.splitr (fn c => c <> #":") (Substring.full place))
  fun visible (place, _) = let val f = Substring.string (Substring.trimr 1 (file_of place)) in List.exists (fn r => r = f) (!reached) end
  (* The names of one kind. What a library declares is found only by those that use it; what was there before, by all. *)
  fun kind letter find put =
    let val homes = HashArray.hash 5000
        fun of_name n = getOpt (HashArray.sub (homes, n), [])
        fun look n =
          case of_name n of
            [] => find n
          | places =>
              (if n = "it" orelse List.exists (fn x => x = letter ^ n) (!seen) then ()
               else (seen := letter ^ n :: !seen; if #1 (hd places) = !here then () else line ["uses", !here, #1 (hd places), letter ^ n]);
               case List.find visible places of
                 SOME (_, v) => v
               | NONE => (line ["hidden", !here, #1 (hd places), letter ^ n]; NONE))
        fun enter (n, v) =
          let val old = case of_name n of [] => (case find n of NONE => [] | before_all => [("", before_all)]) | places => places
          in HashArray.update (homes, n, (!here, SOME v) :: old); line ["gives", !here, letter ^ n]; put (n, v) end
    in (look, enter) end
  val (value, enter_value) = kind "v " (#lookupVal G) (#enterVal G)
  val (typ, enter_type) = kind "t " (#lookupType G) (#enterType G)
  val (fix, enter_fix) = kind "x " (#lookupFix G) (#enterFix G)
  val (struc, enter_struct) = kind "s " (#lookupStruct G) (#enterStruct G)
  val (sign, enter_sig) = kind "g " (#lookupSig G) (#enterSig G)
  val (funct, enter_funct) = kind "f " (#lookupFunct G) (#enterFunct G)
  val space : PolyML.NameSpace.nameSpace =
    {lookupVal = value, lookupType = typ, lookupFix = fix, lookupStruct = struc, lookupSig = sign, lookupFunct = funct,
     enterVal = enter_value, enterType = enter_type, enterFix = enter_fix, enterStruct = enter_struct, enterSig = enter_sig, enterFunct = enter_funct,
     allVal = #allVal G, allType = #allType G, allFix = #allFix G, allStruct = #allStruct G, allSig = #allSig G, allFunct = #allFunct G}
  val known : bool HashArray.hash = HashArray.hash 20000
  fun names () = NAMES
  fun news tell = List.app (fn n => case HashArray.sub (known, n) of SOME _ => () | NONE => (HashArray.update (known, n, true); tell n)) (names ())
  val () = news ignore
  fun chunk (file, number, text) =
    let val at = ref 0 and lines = ref number
        fun next () = if !at >= size text then NONE
                      else let val c = String.sub (text, !at) in at := !at + 1; if c = #"\n" then lines := !lines + 1 else (); SOME c end
        fun go () = if !at >= size text then ()
                    else (PolyML.compiler (next, [PolyML.Compiler.CPNameSpace space, PolyML.Compiler.CPLineNo (fn () => !lines),
                                                  PolyML.Compiler.CPFileName file]) (); go ())
        val start = Time.now ()
    in here := file ^ ":" ^ Int.toString number; seen := []; go (); line ["seconds", !here, Time.fmt 2 (Time.- (Time.now (), start))];
       news (fn n => line ["names", !here, n]) end
  fun load file uses chunks =
    (reached := "" :: file :: uses; Libraries.open_now := [file];
     (case chunks of [] => (here := file ^ ":1"; !Libraries.read file; news (fn n => line ["names", !here, n]))
                   | _ => List.app (fn (n, t) => chunk (file, n, t)) chunks);
     Libraries.open_now := []; Libraries.loaded := file :: !Libraries.loaded; TextIO.flushOut out)
end;
"""


def declarations(text):
    """The top declarations: [(first line, text)]. A comment belongs to the declaration after it."""
    starts, depth, comment, line, bol, pos, last_end = [], 0, 0, 1, True, 0, (0, 1)
    pieces = []
    for m in TOKEN.finditer(text):
        t = m.group()
        if t == "(*":
            comment += 1
        elif t == "*)":
            comment -= 1
        elif not comment and t[0].isalpha():
            if bol and depth == 0 and TOP.match(t):
                starts.append((m.start(), line))
            depth += {"let": 1, "local": 1, "struct": 1, "sig": 1, "abstype": 1, "end": -1}.get(t, 0)
        line += t.count("\n")
        bol = t.endswith("\n")
    for i, (at, number) in enumerate(starts):
        end = starts[i + 1][0] if i + 1 < len(starts) else len(text)
        pieces.append((number, text[at:end]))
    return pieces


def record(system):
    s, settings = system, system.settings
    with tempfile.TemporaryDirectory() as folder:
        report, script = Path(folder) / "report", Path(folder) / "script.ML"
        loads = []
        for f in s.order:
            chunks = declarations((s.program / f).read_text(encoding="utf-8")) if f.endswith(".ML") else []
            loads.append(f"val () = Recorder.load {sml_string(f)} [{', '.join(map(sml_string, s.closure([f])))}] [{', '.join(f'({n}, {sml_string(t)})' for n, t in chunks)}];")
        script.write_text(f"val () = PolyML.print_depth 0;\nval () = PolyML.use {sml_string(s.before)};\nval use = Libraries.load;\n"
                          + settings.get("then", "") + "\n"
                          + RECORDER.replace("REPORT", sml_string(str(report)), 1).replace("NAMES", NAMES[s.name], 1) + "\n"
                          + "\n".join(loads) + "\nval () = TextIO.closeOut Recorder.out;\nval () = OS.Process.exit OS.Process.success;\n", encoding="utf-8")
        env = {k: v for k, v in os.environ.items() if not k.startswith("OBELISK_")} | settings.get("environment", {})
        done = subprocess.run(["poly", "-q", "--error-exit", "--maxheap", "3300", "--use", str(script)], cwd=s.program, env=env,
                              stdin=subprocess.DEVNULL, capture_output=True, text=True, errors="replace")
        if done.returncode:
            print((done.stdout + done.stderr)[-3000:])
            raise SystemExit("FAILED: the libraries do not load")
        return [line.split("\t") for line in report.read_text(encoding="utf-8").splitlines()]


def graph(system, lines):
    """{"file:line": {"gives": [...], "names": [...], "uses": {"file:line": name}, "seconds": s}}"""
    g, home = {}, {}
    for kind, here, *rest in lines:
        node = g.setdefault(here, {"gives": [], "names": [], "uses": {}})
        if kind == "uses":
            node["uses"].setdefault(rest[0], rest[1])
        elif kind == "seconds":
            node[kind] = float(rest[0])
        elif kind == "hidden":
            node["hidden"] = node.get("hidden", []) + [(rest[0], rest[1])]
        else:
            node[kind].append(rest[0])
            if kind == "names":
                home[rest[0]] = here
    for f in system.order:
        text = (system.program / f).read_text(encoding="utf-8")
        chunks = declarations(text) if f.endswith(".ML") else [(1, system.code(f))]
        for number, t in chunks:
            here = f"{f}:{number}"
            words = re.findall(r"[A-Za-z][\w']*", t) if f.endswith(TEXTS) else re.findall(r'"([\w\']+)"', t)
            for w in set(words) & set(home):
                if home[w] != here:
                    g.setdefault(here, {"gives": [], "names": [], "uses": {}})["uses"].setdefault(home[w], w)
    return g


def main(arguments):
    if not arguments:
        print(__doc__, file=sys.stderr)
        return 2
    system = System(arguments[0])
    g = graph(system, record(system))
    if "--graph" in arguments:
        Path(arguments[arguments.index("--graph") + 1]).write_text(json.dumps(g, indent=0))
    needed = {f: {} for f in system.order}
    for here, node in g.items():
        f = here.rpartition(":")[0]
        for there, name in node["uses"].items():
            u = there.rpartition(":")[0]
            if u != f and system.order.index(u) < system.order.index(f) and (there, name) not in node.get("hidden", []):
                needed[f].setdefault(u, name)
    missing = 0
    for f in system.order:
        reached = system.closure([f])
        lucky = {u: n for u, n in needed[f].items() if u not in reached}
        effect = set(re.findall(r'^use "([^"]+)";\s*\(\* effect', (system.program / f).read_text(encoding="utf-8"), re.M))
        vain = [u for u in system.uses[f] if u not in effect and u != system.settings.get("reader") and not any(n in system.closure([u]) for n in needed[f])]
        missing += len(lucky)
        for u, n in lucky.items():
            print(f"{f} names {n} of {u} and does not use it")
        for u in vain:
            print(f"{f} uses {u} in vain")
    return 1 if missing else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
