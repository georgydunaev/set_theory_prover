"""./obelisk session: a person writes a proof in the language of MKTD1A step by step, and each step is checked at once.

This file talks with the person: it reads the steps, takes them back, saves them and words the answers. The proofs are read by
program/mktd1/theories/mktd1_session.ML in a Poly/ML process with the library loaded; its head describes the requests and
answers. Refusals are explained by tools/error_messages.py, as for ./obelisk check FILE.mktd1.
"""
import os
import re
import subprocess
import sys
from typing import NamedTuple, Optional

REPO_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, REPO_DIR)
from tools import error_messages  # noqa: E402
from tools.polyml import PROGRAM_DIR, find_poly_binary  # noqa: E402
from tools.sml_utils import sml_string, sml_text  # noqa: E402

HELP = """\
Write a declaration, then its steps; each ends with a semicolon. The signs may be those of the website or their ASCII forms.
  lemma NAME : FORMULA;           what is to be proved;  the proof begins at once
  take x;  assume h : FORMULA;    fix a variable;  assume a premise
  have k : FORMULA by REASON;     a fact on the way;  "have k : FORMULA proof;" opens a proof of its own
  show FORMULA by REASON;  qed;   the last step, and the end
  note k = REASON;                asks what a fact or a theorem of the library says: the answer shows its formula
Without a semicolon, on a line of their own:
  undo    take the last step back            state   what is known and what is left to show
  text    the declaration as it stands       save [FILE.mktd1]   write everything to a file
  drop    give the open proof up             help, quit
All reasons are in docs/explain/tutorials/mktd1_proofs_tutorial.pdf, section 7; the theorems of the library are at
https://obeliskproofassistant.github.io/MKTD1A/entries.html"""


class Answer(NamedTuple):
    lines: list                 # (keyword, fields)

    def get(self, key: str) -> Optional[list]:
        return next((fields for k, fields in self.lines if k == key), None)

    def facts(self) -> tuple:
        return tuple((fields[0], in_signs(fields[1])) for k, fields in self.lines if k == "FACT")


class WorkerStopped(Exception):
    pass


class Worker:
    """The Poly/ML process that reads the proofs."""

    def __init__(self, state: str):
        start = (f"val () = PolyML.SaveState.loadState {sml_string(state)};",
                 f"val () = PolyML.use {sml_string(os.path.join(PROGRAM_DIR, 'mktd1/theories/mktd1_session.ML'))};",
                 'val () = (print "\\nREADY\\n"; Mktd1Session.run (); OS.Process.exit OS.Process.success);')
        # [WHY] A session of its own, so that Ctrl-C reaches only this program, which then stops the process itself.
        # [WHY] No lock as in tools/mktd1_check.sh: a session can stay open for hours, and needs about 1 GB, not 3.
        self.process = subprocess.Popen([find_poly_binary(), "-q", "--maxheap", "1500", *(a for s in start for a in ("--eval", s))],
                                        cwd=PROGRAM_DIR, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                        encoding="utf-8", errors="replace", start_new_session=True)
        self.read_until("READY")

    def read_until(self, end: str) -> list:
        lines = []
        while True:
            line = self.process.stdout.readline()
            if not line:
                raise WorkerStopped("\n".join(lines[-15:]))
            line = line.rstrip("\n")
            if line == end:
                return lines
            lines.append(line)

    def ask(self, text: str) -> Answer:
        try:
            self.process.stdin.write(sml_string(text)[1:-1] + "\n")
            self.process.stdin.flush()
        except OSError:
            raise WorkerStopped("")
        answers = [line.partition(" ") for line in self.read_until("END")]
        return Answer([(key, sml_text(text).split("\t")) for key, _, text in answers if key.isupper()])

    def stop(self):
        self.process.kill()
        self.process.communicate()


def in_ascii(text: str) -> str:
    """The signs of the website as a .mktd1 file writes them."""
    for sign, word in error_messages.ASCII_OF_SIGN.items():
        text = text.replace(sign, f" {word} ")
    return " ".join(text.split()).replace("( ", "(").replace(" )", ")")


SIGN_OF_ASCII = {word: sign for sign, word in reversed(error_messages.ASCII_OF_SIGN.items()) if word != "0"}
SIGN_OF_ASCII["EmptySet"] = "∅"         # the word of the printer; a person may write 0 or EmptySet


def in_signs(formula: str) -> str:
    """A formula of the session with the signs of the website, for the reader. in_ascii gives the formula back."""
    words = "|".join(re.escape(w) for w in sorted(SIGN_OF_ASCII, key=len, reverse=True) if not w.isalpha())
    text = re.sub(rf"{words}|(?<![\w'\\])(?:in|forall|exists|Bot|EmptySet)(?![\w'!])", lambda m: SIGN_OF_ASCII[m.group()], formula)
    return re.sub(r"([∀∃¬]) ", r"\1", text).replace("( CIF ", "(CIF ").replace(" FI )", " FI)")


def split_pieces(text: str) -> tuple:
    """(the pieces that end with a semicolon, the rest), without comments; as Mktd1Reader.stripComments and pieces do it."""
    pieces, current, quoted, comment = [], "", False, False
    for c in text:
        if comment:
            comment = c != "\n"
        if comment:
            continue
        if c == '"':
            quoted = not quoted
        if c == "#" and not quoted:
            comment = True
        elif c == ";" and not quoted:
            pieces.append(re.sub(r"\s+", " ", current).strip())
            current = ""
        else:
            current += c
    return [p for p in pieces if p], current


def opens_block(piece: str) -> bool:
    return bool(re.search(r"\sproof(\s|$)", " " + piece)) or bool(re.fullmatch(r"part|case\s+\S+", piece))


def written(pieces: list) -> str:
    """A declaration as a file writes it, one step on a line, indented by its blocks."""
    depth, lines = 0, []

    def line(text):
        lines.append("  " * depth + text)
    for i, piece in enumerate(pieces):
        if re.match(r"qed\b", piece):
            depth -= 1
        if i == 0 and piece.startswith("lemma"):
            head, _, first = re.sub(r"\sproof$", " proof ", piece).partition(" proof ")
            line(head)
            line("proof")       # [WHY] the session accepts a lemma without this word, a file does not
            depth += 1
            if not first:
                continue
            piece = first
        opened = re.match(r"(.*?\sproof)\s+(.*)$", piece)
        if opened:
            line(opened.group(1))
            depth += 1
            piece = opened.group(2)
        line(piece + ("" if piece.endswith(" proof") else ";"))
        if opens_block(piece):
            depth += 1
    return "\n".join(lines) + "\n"


class Session:
    def __init__(self, state: str, out=sys.stdout):
        self.state, self.out = state, out
        self.worker = Worker(state)
        self.finished = []          # the declarations that are complete, each as its pieces
        self.open = []              # the pieces of the declaration in work
        self.last = Answer([])      # the answer to self.open
        self.refusals = 0

    def say(self, text: str = ""):
        print(text, file=self.out, flush=True)

    @staticmethod
    def source(pieces: list) -> str:
        return "; ".join(pieces)

    def ask(self, pieces: list) -> Answer:
        """The answer to a declaration; after Ctrl-C, or if the process has ended, with a new process and nothing lost."""
        try:
            return self.worker.ask(self.source(pieces))
        except (KeyboardInterrupt, WorkerStopped) as stopped:
            self.worker.stop()
            self.say("stopped; the session starts again with all accepted steps ...")
            self.worker = Worker(self.state)
            for declaration in self.finished:
                self.worker.ask(self.source(declaration))
            why = "the check was stopped" if isinstance(stopped, KeyboardInterrupt) else "the checker ended without an answer"
            return Answer([("REFUSED", [f"session: {why}"])])

    def step(self, piece: str, quiet: bool = False) -> bool:
        """One more piece; False if it is refused, and then it is not kept."""
        piece = in_ascii(piece)
        pieces = self.open + [piece]
        if not self.open and re.match(r"(take|assume|have|note|obtain|cases|case|parts?|show|proof|qed)\b", piece):
            self.refusals += 1
            self.say("  No proof is open. Begin with `lemma NAME : FORMULA;`.")
            return False
        if re.match(r"proof\b", piece) and len(self.open) == 1 and not re.search(r"\sproof\b", self.open[0]):
            pieces = [f"{self.open[0]} {piece}"]      # "lemma t : A;" and then "proof", as in a file
        answer = self.ask(pieces)
        refused = answer.get("REFUSED")
        if refused:
            self.refusals += 1
            # [WHY] The session has no lines to name; the step that is refused is the one just written.
            refusal = error_messages.explain_mktd1(refused[0], "session", written(pieces))._replace(line=None, inside="")
            formulas = tuple((label, formula if label == "write" else in_signs(formula)) for label, formula in refusal.formulas)
            text = error_messages.shown("", refusal._replace(formulas=formulas, known=(), to_show="")).split("\n", 1)[1]
            self.say(f"  refused: `{piece}`\n{text}")
            if self.open and self.refusals == 1:
                self.say("  The step is not kept; write another one. `state` shows what is known.")
            return False
        before, self.last = self.last, answer
        if answer.get("OPEN") or answer.get("WAIT") is not None:
            self.open = pieces
            if not quiet:
                self.report(answer, before)
            return True
        self.finished.append(pieces)
        self.open, self.last = [], Answer([])
        checked = answer.get("CHECKED")
        if checked and not quiet:
            self.say(f"  checked: {checked[0]} : {in_signs(checked[1])}\n  The pedestal of MKTD1A accepts the proof; `{checked[0]}` can be used from now on.")
        elif not quiet:
            self.say("  accepted")
        return True

    def report(self, answer: Answer, before: Answer):
        """What the step has changed."""
        if answer.get("WAIT") is not None:
            self.say("  (the steps of a rule are checked when its qed is there)")
            return
        old = dict(before.facts())
        for name, formula in answer.facts():
            if old.get(name) != formula:
                self.say(f"  {name} : {formula}")
        self.goal(answer)

    def goal(self, answer: Answer):
        branch, to_show = answer.get("BRANCH"), answer.get("TOSHOW")
        shown = answer.get("SHOWN")
        if shown and len(shown) == 2:
            self.say(f"  shown: {in_signs(shown[0])}\n  but the statement asks here for: {in_signs(shown[1])}\n  `undo` takes the `show` back.")
        elif shown is not None:
            self.say("  shown; `qed;` closes " + ("the block" if ", " in answer.get("OPEN")[0] else "the proof"))
        elif branch and to_show:
            word = "case h;" if branch[0] == "case" else "part;"
            self.say(f"  next branch, `{word}`: {in_signs(to_show[0])}")
        elif to_show:
            self.say(f"  to show: {in_signs(to_show[0])}")

    def show_state(self):
        if not self.open:
            self.say("  no proof is open" + (f"; {len(self.finished)} declarations are finished" if self.finished else ""))
            return
        for line in error_messages.situation(self.last.facts(), ""):
            self.say(line)
        self.goal(self.last)

    def undo(self):
        if not self.open:
            self.say("  no proof is open; finished declarations stay")
            return
        dropped = self.open.pop()
        self.last = self.ask(self.open) if self.open else Answer([])
        self.say(f"  taken back: `{dropped}`")
        if self.open:
            self.goal(self.last)

    def text(self) -> str:
        theory = [] if any(d[0].startswith("theory") for d in self.finished) else [["theory MKTD1A"]]
        return "\n".join(written(d) for d in theory + self.finished + ([self.open] if self.open else []))

    def save(self, path: str) -> bool:
        if not path.endswith(".mktd1"):
            self.say("  the name of the file must end with .mktd1")
            return False
        try:
            with open(path, "w", encoding="utf-8") as f:
                f.write(self.text())
        except OSError as error:
            self.say(f"  not saved: {error}")
            return False
        self.say(f"  saved to {path}" + (", with an open proof: go on with it later" if self.open else f"; `./obelisk check {path}` checks it again"))
        return True

    def read_file(self, path: str) -> bool:
        """The declarations of a file, as if they were typed; an open proof at its end stays open."""
        with open(path, encoding="utf-8") as f:
            pieces, rest = split_pieces(f.read())
        for piece in pieces:
            if not self.step(piece, quiet=True):
                self.say(f"  The rest of {path} is not read.")
                return False
        lemmas = len([d for d in self.finished if d[0].startswith("lemma")])
        self.say(f"  {path}: {lemmas} lemma{'' if lemmas == 1 else 's'} checked" + ("; one proof is open:" if self.open else ""))
        if rest.strip():
            self.say(f"  not read, because it has no semicolon: {' '.join(rest.split())}")
        if self.open:
            self.show_state()
        return True


def main(path: Optional[str] = None) -> int:
    if path and not path.endswith(".mktd1"):
        print("obelisk session: the file must end with .mktd1; the other languages have no session", file=sys.stderr)
        return 2
    state = subprocess.run(["bash", os.path.join(REPO_DIR, "tools", "mktd1_check.sh"), "--state"], stdout=subprocess.PIPE, text=True)
    if state.returncode:
        return 1
    try:
        session = Session(state.stdout.strip())
    except WorkerStopped as stopped:
        print(f"obelisk session: the session did not start:\n{stopped}", file=sys.stderr)
        return 1
    typed = sys.stdin.isatty()
    if typed:
        try:
            import readline  # noqa: F401  (the arrow keys and the earlier lines)
        except ImportError:
            pass
        session.say("MKTD1A, sets and classes. Write a lemma; `help` says how, `quit` ends.")
    # [WHY] A file that was not read to its end must not be replaced by the part that was read.
    whole, saved = True, session.text()
    if path and os.path.exists(path):
        whole, saved = session.read_file(path), session.text()
    unfinished = ""
    try:
        while True:
            try:
                block = (session.last.get("OPEN") or [""])[0].replace("session: ", "")
                line = input(("... " if unfinished.strip() else f"{block}> ") if typed else "")
            except EOFError:
                break
            except KeyboardInterrupt:
                unfinished = ""
                session.say()
                continue
            word, _, argument = line.strip().partition(" ")
            argument = argument.strip()
            if not unfinished.strip() and not line.rstrip().endswith(";"):
                if word in ("quit", "exit"):
                    if typed and session.text() != saved and not argument:
                        session.say("  not saved yet: `save FILE.mktd1`, or `quit now`")
                        continue
                    break
                if word == "save":
                    target = argument or path
                    if not target:
                        session.say("  save FILE.mktd1")
                    elif not whole and path and os.path.abspath(target) == os.path.abspath(path):
                        session.say(f"  {path} was not read to its end; save to another file")
                    elif not argument or target == path or not os.path.exists(target):
                        if session.save(target):
                            path, whole, saved = target, True, session.text()
                    else:
                        session.say(f"  {target} exists already; choose another name")
                    continue
                if word in ("help", "undo", "state", "text", "drop") and not argument:
                    if word == "help":
                        session.say(HELP)
                    elif word == "undo":
                        session.undo()
                    elif word == "state":
                        session.show_state()
                    elif word == "text":
                        session.say(written(session.open).rstrip() if session.open else session.text().rstrip())
                    elif session.open:
                        session.open, session.last = [], Answer([])
                        session.say("  the open proof is dropped")
                    continue
            pieces, unfinished = split_pieces(unfinished + line + "\n")
            for i, piece in enumerate(pieces):
                if not session.step(piece):
                    if pieces[i + 1:]:
                        session.say("  not read any more: " + "; ".join(pieces[i + 1:]) + ";")
                    unfinished = ""
                    break
    finally:
        session.worker.stop()
    if unfinished.strip():
        session.say(f"  not read, because it has no semicolon: {' '.join(unfinished.split())}")
    return 0 if typed or not session.refusals else 1
