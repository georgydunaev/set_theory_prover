#!/usr/bin/env python3
"""Arguments that the proofs of a theory file (.obt) leave out, because the others or the statement show them.

  python3 tools/theory_arguments.py complete FILE.obt          prints the file with complete proofs, as the type checker reads them
  python3 tools/theory_arguments.py shorten FILE.obt ... [--write]   leaves out what can be found again; without --write only counts

program/obt/obt_fill.ML finds them. `shorten` changes proofs only, never a statement or a definition, and only by leaving arguments out;
the type checker accepts each shorter proof before the file is written. What a proof states, its formulas, types and
elements, stays as it is, for the reader: only what its reasons repeat goes.
"""
import argparse
import os
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from tools import theory_files, theory_notation  # noqa: E402
from tools.polyml import PROGRAM_DIR, find_poly_binary  # noqa: E402
from tools.sml_utils import sml_string  # noqa: E402

PROVED = {"Schema", "Thm", "abbrevPrf"} | theory_notation.EXAMPLES
DRIVER = r"""
structure Arguments = struct
  open ObtTypeChecker
  fun inputOf path = let val file = TextIO.openIn path in TextIO.inputAll file before TextIO.closeIn file end
  fun say words = print ("ARGUMENTS " ^ String.toString (String.concatWith "|" words) ^ "\n")
  val before' = ref ObtFiles.nothing
  val theories = ref ([] : (string * Theory) list)     (* the theory above each proof of the file *)

  fun proofOf (TheoremBlock (n, _, p)) = SOME (n, p)
    | proofOf (SchemaBlock (n, _, _, p)) = SOME (n, p)
    | proofOf (AbbrevBlock ("abbrevPrf", n, _, _, p)) = SOME (n, p)
    | proofOf _ = NONE

  fun problemOf verdicts = List.find (fn v : Verdict => isSome (#problem v)) verdicts

  (* Does a rule give proofs? Of a formula, or of a premise variable as (P y) in the elimination rules.
     [WHY] Only their arguments are taken out. A formula and an element look the same in a proof and in the statements. *)
  fun givesProofs theory ({ premises, ty, ... } : Rule) =
    case ty of
        Meta _ => true
      | Sym (f, _) =>
          f <> "prop" andalso f <> "type" andalso
          (steps := 0; memory := []; check theory (declarePremises theory premises) (rigid ty) (Sym ("prop", [])); true) handle ObtError _ => false
      | _ => false

  (* what each symbol of the theory may leave out: its number of arguments, and the places of those that must be written, in both ways *)
  fun forms (theory : Theory) =
    List.app (fn rule as { subject, ... } : Rule =>
      case (subject, ObtFill.argumentNames rule) of
          (Sym (f, _), SOME (names as _ :: _)) =>
            let
              val (first, second) = ObtFill.needed rule names
              fun places ns = String.concatWith " " (List.mapPartial (fn (i, n) => if List.exists (fn m => m = n) ns then SOME (Int.toString i) else NONE)
                                                       (ListPair.zip (List.tabulate (length names, fn i => i), names)))
            in if givesProofs theory rule then say ["FORM", f, Int.toString (length names), places first, places second] else () end
        | _ => ()) (#typings theory)

  fun start used own =
    let
      val _ = before' := List.foldl (fn (path, after) => ObtFiles.useFile (after, inputOf path)) ObtFiles.nothing used
      val _ = case #clash (!before') of SOME m => raise ObtError m | NONE => ()
      fun block (b, th) =
        (case proofOf b of SOME (n, _) => theories := (n, th) :: !theories | NONE => ();
         #1 (checkFrom th [ObtFiles.withoutProof b]))
    in forms (List.foldl block (#theory (!before')) (readAfter (#cited (!before')) (inputOf own))); say ["DONE"] end
    handle ObtError m => (say ["REFUSED", m]; say ["DONE"])

  (* the proofs with these names, completed and checked; tell: what to say of an accepted one *)
  fun each tell names path =
    (List.app (fn b =>
       case proofOf b of
           SOME (n, p) =>
             if not (List.exists (fn m => m = n) names) then ()
             else
               let val th = #2 (valOf (List.find (fn (m, _) => m = n) (!theories)))
               in
                 (let val b' = ObtFill.fill th b
                  in case problemOf (#2 (checkFrom th [b'])) of
                         SOME { problem, ... } => say ["NO", n, valOf problem]
                       | NONE => tell (n, th, p, #2 (valOf (proofOf b')))
                  end) handle ObtError m => say ["NO", n, m]
               end
         | NONE => ()) (readAfter (#cited (!before')) (inputOf path));
     say ["DONE"]) handle ObtError m => (say ["REFUSED", m]; say ["DONE"])

  val trial = each (fn (n, _, _, _) => say ["YES", n, ""])
  val completed = each (fn (n, th, p, p') => if ObtFill.leavesOut th p then say ["PROOF", n, ObtFill.written p'] else ())
end;
"""


class Refused(Exception):
    """The file or a used file cannot be read."""


class Prover:
    """A Poly process that has read the statements of the used files and answers questions about the proofs of one file."""

    def __init__(self, files, path, folder):
        self.folder, self.count = folder, 0
        order = files.closure(path)
        used = [self.written(files.seen_by_users(p)) for p in order[:-1]]
        self.process = subprocess.Popen([find_poly_binary(), "-q", "--error-exit", "--maxheap", "2500"], stdin=subprocess.PIPE,
                                        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        loads = "".join(f"PolyML.use {sml_string(os.path.join(PROGRAM_DIR, 'obt', name))};\n"
                        for name in ("obt_type_checker.ML", "obt_files.ML", "obt_fill.ML"))
        own = self.written(theory_files.without_proofs(files.texts[order[-1]]))
        self.forms = {}
        for word, *rest in self.ask(f"{loads}{DRIVER}Arguments.start [{', '.join(map(sml_string, used))}] {sml_string(own)};\n"):
            if word == "FORM":
                self.forms.setdefault(rest[0], (int(rest[1]), *(set(map(int, places.split())) for places in rest[2:4])))

    def written(self, text):
        self.count += 1
        path = os.path.join(self.folder, f"{self.count}.obt")
        with open(path, "w", encoding="utf-8") as f:
            f.write(text)
        return path

    def ask(self, code):
        self.process.stdin.write(code)
        self.process.stdin.flush()
        answers, other = [], []
        for line in self.process.stdout:
            if not line.startswith("ARGUMENTS "):
                other.append(line)
                continue
            # String.toString writes other bytes than ASCII as \ddd
            text = re.sub(rb'\\(\d{3}|["\\nt])', lambda m: bytes([int(m[1])]) if m[1].isdigit() else {b"n": b"\n", b"t": b"\t"}.get(m[1], m[1]),
                          line[len("ARGUMENTS "):-1].encode()).decode()
            answer = text.split("|", 4 if text.startswith("FORM|") else 2)
            if answer[0] == "DONE":
                return answers
            if answer[0] == "REFUSED":
                raise Refused(answer[1])
            answers.append(answer)
        raise Refused("Poly/ML stopped:\n" + "".join(other[-20:]))

    def about(self, question, names, text):
        """question: trial or completed"""
        return self.ask(f"Arguments.{question} [{', '.join(map(sml_string, names))}] {sml_string(self.written(text))};\n")

    def close(self):
        self.process.stdin.close()
        self.process.stdout.close()
        self.process.wait()


def with_proofs(text, proofs):
    """The text with new proofs for some of its declarations: name -> the proof."""
    kept, word, name, skipping = [], None, None, False
    for piece in theory_files.PIECE.findall(text):
        code = piece[0] not in "# \t\n\v\f\r"
        if piece == ";":
            word, name, skipping = None, None, False
        elif skipping:
            kept.append("\n" * piece.count("\n"))
            continue
        elif code and word is None:
            word = piece
        elif code and name is None:
            name = piece
        kept.append(piece)
        if piece == ":=" and word in PROVED and name in proofs:
            kept.append(f" {proofs[name]} ")
            skipping = True
    return "".join(kept)


def completed(files, own):
    """The text of the file `own` with complete proofs, as the type checker reads them, and (name, problem) of each proof that cannot be completed."""
    with tempfile.TemporaryDirectory() as folder:
        prover = Prover(files, own, folder)
        try:
            answers = prover.about("completed", names_of_proofs(files.texts[own]), files.texts[own])
        finally:
            prover.close()
    refused = [answer[1:] for answer in answers if answer[0] == "NO"]
    return with_proofs(files.texts[own], {name: proof for word, name, proof in answers if word == "PROOF"}), refused


def complete(path):
    files = theory_files.Files()
    own = files.closure(path)[-1]
    text, refused = completed(files, own)
    for name, problem in refused:
        print(f"{name}: {problem}", file=sys.stderr)
    # the lines of `use`, which the type checker does not read, stand where they stood
    lines = zip(files.read(own).split("\n"), text.split("\n"))
    print("\n".join(before if theory_files.USE.match(before) and not line else line for before, line in lines))
    return 1 if refused else 0


def names_of_proofs(text):
    return re.findall(r"^[ \t]*(?:Schema|Thm|abbrevPrf)\s+([^\s():;]+)", re.sub(r"#[^\n]*", "", text), re.M)


class Citations(theory_notation.Reader):
    """Reads a text with its local notation, and notes the applications of names in its proofs."""

    def __init__(self, text):
        super().__init__(text)
        self.noted = None       # the applications of the proof that is being read
        self.proofs = {}        # name of a theorem -> (name, start of the application, its end, the places of the arguments)
        self.words = 0          # the signs and names in the proofs

    def application(self):
        start, arguments = self.i, []
        found = [self.term()]
        while self.begins_term():
            at = self.i
            found.append(self.argument())
            arguments.append((at, self.i))
        if self.noted is not None and found[0][0] == "atom" and arguments and self.i:
            self.noted.append((found[0][1], start, self.i, arguments))
        return found[0] if len(found) == 1 else ("app", found)

    def read(self):
        while self.i < len(self.tokens):
            word = self.word()
            if word in PROVED:
                self.take()
                name = self.name()
                if word in theory_notation.EXAMPLES:
                    self.take("of")
                    self.name()
                self.parameters()
                self.take(":")
                self.expression()
                self.take(":=")
                self.noted, start = [], self.i
                self.expression()
                self.words += self.i - start
                self.proofs[name], self.noted = self.noted, None
                while self.take() != ";":
                    pass
            elif word in ("Type", "Const"):
                theory_notation.raw_end(self)
            else:
                while self.take() != ";":
                    pass
        return self


def shorten(path, write):
    """(the words in the proofs before, after, the proofs that are shorter, all proofs); a sign and a parenthesis count as words"""
    files = theory_files.Files()
    own = files.closure(path)[-1]
    source = files.read(own)
    # the lines of `use` become spaces, so each token stands where it stands in the file
    text = "\n".join(" " * len(line) if theory_files.USE.match(line) else line for line in source.split("\n"))
    known = {name: value for p in files.closure(own)[:-1] for name, value in files.notations[p].items()}
    symbols = frozenset().union(*(files.symbols[p] for p in files.closure(own)[:-1]))
    reader = Citations(text).read()
    with tempfile.TemporaryDirectory() as folder:
        prover = Prover(files, own, folder)
        try:
            return shortened(own, source, text, reader, prover, write,
                             lambda t: theory_notation.written_out(t, known, own, symbols)[0])
        finally:
            prover.close()


def shortened(path, source, text, reader, prover, write, written_out):
    forms, proofs = prover.forms, {}
    for name, cited in reader.proofs.items():
        # outer applications first: what they leave out needs no trial inside
        proofs[name] = sorted((c for c in cited if c[0] in forms and len(c[3]) == forms[c[0]][0] and any(len(k) < len(c[3]) for k in forms[c[0]][1:])),
                              key=lambda c: (c[1], -c[2]))

    def edits(name, levels):
        """The parts of the text to delete. levels: for each application 0, 1 or 2: how much it leaves out."""
        found = []
        for (f, start, end, arguments), level in zip(proofs[name], levels):
            keep = range(len(arguments)) if level == 0 else forms[f][level]
            for i, (a, b) in enumerate(arguments):
                if i not in keep:
                    found.append((reader.tokens[a - 1][4], reader.tokens[b - 1][4]))
            # (gcomm) stands without parentheses where nothing is applied to it
            if not keep and start and reader.tokens[start - 1][1] == "(" and end < len(reader.tokens) and reader.tokens[end][1] == ")" \
                    and not reader.tokens[start - 2][1] in ("(", ".") and (end + 1 == len(reader.tokens) or reader.tokens[end + 1][1] != "."):
                found += [(reader.tokens[start - 1][3], reader.tokens[start - 1][4]), (reader.tokens[end][3], reader.tokens[end][4])]
        return found

    def edited(choice):
        cuts, at, kept = sorted(c for name, levels in choice.items() for c in edits(name, levels)), 0, []
        for a, b in cuts:
            if b > at:
                kept.append(text[at:max(a, at)])
                at = b
        return "".join(kept) + text[at:]

    def trial(choice):
        """name -> whether its proof is accepted with these levels"""
        answers = prover.about("trial", list(choice), written_out(edited(choice)))
        return {answer[1]: answer for answer in answers}

    settled = {name: [0] * len(cited) for name, cited in proofs.items()}
    first = trial(settled)
    refused = [name for name, answer in first.items() if answer[0] != "YES"]
    if refused:
        raise Refused(f"{refused[0]} is not accepted as it is: {first[refused[0]][2]}")
    # [WHY] All at once first; if this fails, halves, down to one application, which then tries to leave out less.
    waiting = {name: [(range(len(levels)), 2)] for name, levels in settled.items() if levels}
    while waiting:
        choice = {}
        for name, parts in waiting.items():
            part, level = parts[0]
            choice[name] = [level if i in part else old for i, old in enumerate(settled[name])]
        answers = trial(choice)
        for name in list(waiting):
            part, level = waiting[name].pop(0)
            if answers[name][0] == "YES":
                settled[name] = choice[name]
            elif len(part) > 1:
                half = len(part) // 2
                waiting[name][:0] = [(part[:half], level), (part[half:], level)]
            elif level == 2:
                waiting[name].insert(0, (part, 1))
            if not waiting[name]:
                del waiting[name]
    refused = [name for name, answer in trial(settled).items() if answer[0] != "YES"]
    assert not refused, refused
    left_out = Citations("\n".join(" " * len(line) if theory_files.USE.match(line) else line for line in edited(settled).split("\n"))).read().words
    if write and any(any(levels) for levels in settled.values()):
        lines = zip(source.split("\n"), edited(settled).split("\n"))
        with open(path, "w", encoding="utf-8") as f:
            f.write("\n".join(before if theory_files.USE.match(before) else line for before, line in lines))
    return reader.words, left_out, sum(any(levels) for levels in settled.values()), len(settled)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("complete").add_argument("file")
    short = commands.add_parser("shorten")
    short.add_argument("files", nargs="+")
    short.add_argument("--write", action="store_true")
    options = parser.parse_args()
    try:
        if options.command == "complete":
            return complete(options.file)
        for path in options.files:
            before, after, changed, proofs = shorten(path, options.write)
            print(f"{path}: {changed} of {proofs} proofs are shorter; names and signs in the proofs: {before} before, {after} after")
    except (Refused, theory_files.UseError, theory_notation.NotationError) as error:
        print(error, file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
